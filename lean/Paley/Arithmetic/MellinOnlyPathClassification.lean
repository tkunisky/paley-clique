/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row5FromMellinOnlyOpenWord
public import Paley.Arithmetic.Toolkit.MellinMultiStep
public import Paley.Arithmetic.MellinDegreeFourAndOpen
public import Paley.Arithmetic.MellinAndOpenWordSealing
public import Paley.Arithmetic.MellinSealing
public import Paley.Arithmetic.Toolkit.AdmissiblePaths
public import Paley.FreeProb.Row5DetRuleAndCenterComplete
import all Paley.Arithmetic.MellinDegreeFourAndOpen
import all Paley.Arithmetic.MellinAndOpenWordSealing
import Mathlib.Tactic

/-!
# Classification of the Mellin-only open paths

`Row5FromMellinOnlyOpenWord.paleyCliqueConst_lt_c68634297_of_mellinOnly_openWord` reduces Row 5
(`c_* < 0.68634297`) to `thm:open` on the admissible Mellin-only paths
(`MellinOnlyOpenWordCancellationStmt`). This module sorts those paths into three buckets and
reduces Row 5 to `lem:marginal` (`Mellin.MellinMarginalStmt`) and `thm:open` on the third bucket.
Every bound here holds over every finite field with `q ≡ 1 (mod 4)`; nothing uses primality.

* Section 1 (`Diagonal`). 's identity: if `M(xt, yt) = σ_b(t) M(x, y)` then
 `M(1, 1) = (q - 1)⁻¹ ∑ₓ σ_b(x) M(x, x) = Tr(M σ_b) / (q - 1)`
 (`scales_entry_one_one_eq_sum`, `scales_entry_one_one_eq_trace`). For a path `u` of dilation
 letters, `M_u(1, 1)` is the normalized trace of `u d₀^{parity u}` (`evalOpenPath_one_one_eq`).
* Section 2 (`TwoD1`). equal-parity remainder `2 |M(1, 1) N(1, 1)|` in
 `abs_openPathNormTrace_two_d1` becomes `2 |τ(u d₀^ε)| |τ(v d₀^ε)|`
 (`abs_openPathNormTrace_two_d1_traces`), so an `A / √q` bound on either closed segment gives
 `(2^L + 2 A 2^{L(other)}) / √q` for the whole word (`abs_openPathNormTrace_two_d1_of_left`,
 `_of_right`), with no further hypothesis.
* Section 3 (`Marginal`). Mellin inversion at `1` writes `(q - 1)` times the marginal trace
 `M_{a,b}(j) = sumTrace (marginalTerms a b j) 1` as the sum over the admissible characters
 `η⁴ ≠ 1` of `U_a(h₀(η)/2) U_b(h₁(η)/2) J(η)^j` plus at most four exceptional coefficients
 (`card_mul_sumTrace_marginal_eq`), so `MellinMarginalStmt` bounds `‖M_{a,b}(j)‖` by
 `(C (a+1)(b+1)(1 + |j| + a(a+2) + b(b+2)) + 4 (a+1)(b+1)) / √q`
 (`exists_norm_sumTrace_marginal_le`). For a normal form with trivial permutation and labels
 in `{0, 2}` the trace is exact: `Tr(E_{a,b} T_w m) = Re M_{a,b}(|w|) · Tr(m_res)`
 (`trace_mellin_nfMat_eq_marginal`), and with `m_res = 1` the normalized trace is exactly
 `Re M_{a,b}(|w|)` (`trace_mellin_nfMat_div_card_eq_marginal`). On the open path itself the
 identity holds up to the punctures: the error is at most `(a+1)(b+1) · 22 n² / (q - 1)` for a
 gap of length `n` (`abs_openPathNormTrace_sub_marginal_le`).
* Section 4 (`Families`). `Bounded64 C P`: every path of `P` has `|τ| ≤ C · 64^L / √q`.
 Such bounds pass to unions, cyclic rotations (`RotClosure`) and `OpenWordCancellationOn`.
* Section 5 (`Single`). The single-Mellin words `g₁ E_{a,b} g₂` classified by the normal form of
 the cyclic gap `g₂ g₁` (`SingleGapShape`). With no hypothesis: `ClosedGap` (`Covered` with labels in `{0, 2}`, odd run and odd tail), at `54 · 4^L / √q`
 (`bounded_singleClosed`); for stabilizer gaps this includes every `0 < a + b ≤ 2` with any
 phase (`bounded_stabSingleMellin_through_two`) and the pure cubics at zero phase
 (`bounded_stabSingleMellin_pure_cubic`). From `lem:marginal`: every gap with labels in
 `{0, 2}`, of any degree, phase, mask and permutation (`bounded_singleEven_of_marginal`), in
 particular every stabilizer gap (`openWordCancellationOn_stabSingleMellin_of_marginal`), for
 example `[E_{4,0}]`.
* Section 6 (`Shapes`). The multi-letter shapes already closed with no hypothesis, with uniform
 constants: one `d₁` among dilation letters (`OneD1Shape`), two `d₁` with opposite parities
 (`TwoD1OppShape`), a final nonidentity permutation (`DilationPermShape`, with or without a
 mask before it), two Mellin letters across a mask-permutation gap (`MaskPermMellinShape`) or
 one `d₁`-type mask (`D1MellinShape`), and Target 2's equal-parity two-`d₁` words whose closed
 segment lies in a bounded family (`TwoD1EqShape`, `bounded_twoD1Eq`).
* Section 7 (`Classification`). Bucket 1, `IsClosedMellinOnlyPath`: some cyclic rotation has a
 closed shape (`ClosedShape`); `thm:open` holds on it with no hypothesis
 (`openWordCancellationOn_closed`). Bucket 2, `IsMarginalMellinOnlyPath` (outside bucket 1):
 some rotation has a single-Mellin shape with labels in `{0, 2}`, or an equal-parity two-`d₁`
 shape with such a segment (`MarginalShape`); `thm:open` holds on it given `lem:marginal`
 (`openWordCancellationOn_marginal`). Bucket 3, `IsResidualMellinOnlyPath`: the admissible
 Mellin-only paths in neither. Then `mellinOnlyOpenWordCancellationStmt_of_marginal_and_residual`,
 **Row 5 from `lem:marginal` and `thm:open` on the residual paths**
 (`paleyCliqueConst_lt_c68634297_of_marginal_and_residual`), and Row 6 with the model edge
 (`paleyCliqueConst_lt_68030_of_marginal_residual_and_modelEdge`). The classifier
 `classifyMellinOnlyPath` is the corresponding three-way case split.
* Section 8 (`Examples`). `[E_{1,0}, d₁, U]`, `[E_{1,0}, d₁, U, E_{1,0}]`, `[E_{2,0}]`,
 `[E_{3,0}]`, `[E_{1,0}, R_r, E_{1,0}]` and `[E_{2,0}, d₁, E_{2,0}, d₁]` (the last closed only
 by Target 2) are in bucket 1. `[E_{4,0}]` is in bucket 2 and provably not in bucket 1
 (`not_isClosed_E40`), so the buckets are not a catch-all.

What this module does not do.
* The classifier is noncomputable. The buckets are existential over rotations and splittings,
 and only the examples are decided, by hand.
* The residual family is not shown to be nonempty, and it is defined as a complement, so it
 shrinks as soon as a new shape is added to `ClosedShape`. By inspection (not proved here) the
 shapes above do not reach: single-Mellin words whose cyclic gap has labels `1, 3` in two or
 more separated runs, or together with a nontrivial permutation, unless some rotation has a
 literal shape of Section 6; Mellin words with three or more masks `d₁` and no other
 non-dilation letter; gaps with a conference step together with a permutation or a mask other
 than `d₀`, outside the literal shapes; equal-parity two-`d₁` words neither of whose closed
 segments is a single-Mellin word of a bounded kind.
* Target 2's identity does not by itself iterate to `r ≥ 3` masks `d₁`. Heuristically, with
 dilation-covariant segments `M₁, …, M_r` the trace is a sum over `t₁, …, t_{r-1}` of products
 of entries `M_i(t_{i-1}, t_i)` against an `r`-point Legendre correlation in `x`; off the
 pairings of the `t_i` that correlation needs a Weil bound for `r` quadratic factors, and on a
 non-crossing pairing the contribution is a product of `(1, 1)` entries of glued
 dilation-covariant segments, which `scales_entry_one_one_eq_trace` turns into normalized
 traces of shorter words. This is not formalized here.
* The single-Mellin path identity is exact only at the level of normal forms; on the open path
 it carries the puncture error `O(n² / q)`, as all the single-Mellin estimates do.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.MellinOnlyPathClassification

open AppendixAAdmissible AppendixAMellinStep MellinMultConv MellinOpenWord LegendreSymPower
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics Paley.FreeProb.Row5DetRuleAndCenterComplete
open NonRetainedDetSheafPush AppendixAL2 Polynomial Chebyshev
open scoped Matrix

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "q" => Fintype.card K

/-! ## Section 1: the diagonal entry of a dilation-covariant matrix -/

section Diagonal

/-- `M` changes under simultaneous dilation of both indices by the character `σ_b`,
`σ_false = 1` and `σ_true = χ`. -/
def Scales (M : Matrix Kˣ Kˣ ℝ) (b : Bool) : Prop :=
  ∀ t x y : Kˣ, M (x * t) (y * t) = maskVal K b false t * M x y

/-- Every path of dilation letters (Mellin insertions, `U` and `d₀`) is dilation covariant,
with the sign `dilationParity`. -/
theorem scales_evalOpenPath (hq : q % 4 = 1) (w : OpenPath) (hw : ∀ s ∈ w, dilationLetter s) :
    Scales (evalOpenPath K hq w) (dilationParity w) :=
  scales_path hq w hw

theorem maskVal_false_mul_self (b : Bool) (t : Kˣ) :
    maskVal K b false t * maskVal K b false t = 1 := by
  cases b
  · simp [maskVal]
  simp only [maskVal, ↓reduceIte, Bool.false_eq_true, mul_one, ← sq]
  exact_mod_cast quadraticChar_sq_one t.ne_zero

/-- **The `(1, 1)` entry of a dilation-covariant matrix is an average of its diagonal.**
`M(x, x) = M(1 · x, 1 · x) = σ_b(x) M(1, 1)` and `σ_b(x)² = 1`, so
`M(1, 1) = (q - 1)⁻¹ ∑ₓ σ_b(x) M(x, x)`. -/
theorem scales_entry_one_one_eq_sum {M : Matrix Kˣ Kˣ ℝ} {b : Bool} (hM : Scales M b) :
    M 1 1 = (Fintype.card Kˣ : ℝ)⁻¹ * ∑ x : Kˣ, maskVal K b false x * M x x := by
  have h (x : Kˣ) : maskVal K b false x * M x x = M 1 1 := by
    have hx := hM x 1 1
    rw [one_mul] at hx
    rw [hx, ← mul_assoc, maskVal_false_mul_self, one_mul]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ card_units_real_pos.ne', one_mul]

/-- **'s identity.** For a dilation-covariant `M` with sign `b`,
`M(1, 1) = Tr(M · σ_b) / (q - 1)`, a normalized trace. -/
theorem scales_entry_one_one_eq_trace {M : Matrix Kˣ Kˣ ℝ} {b : Bool} (hM : Scales M b) :
    M 1 1 = (M * maskMat K b false).trace / (Fintype.card Kˣ : ℝ) := by
  rw [scales_entry_one_one_eq_sum hM, div_eq_inv_mul, Matrix.trace, maskMat]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, mul_comm]

/-- For a path of dilation letters, the `(1, 1)` entry is the normalized trace of the path
closed by the mask `d₀^{dilationParity u}`. -/
theorem evalOpenPath_one_one_eq (hq : q % 4 = 1) (u : OpenPath)
    (hu : ∀ s ∈ u, dilationLetter s) :
    evalOpenPath K hq u 1 1 =
      openPathNormTrace K hq (u ++ [.det (.mask (dilationParity u) false)]) := by
  rw [scales_entry_one_one_eq_trace (scales_evalOpenPath hq u hu), openPathNormTrace,
    evalOpenPath_append]
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]

end Diagonal

/-! ## Section 2: two masks `d₁` with matching parities -/

section TwoD1

/-- `|M(1, 1)|` of any open path is at most `2 ^ L`. -/
theorem abs_evalOpenPath_one_one_le (hq : q % 4 = 1) (u : OpenPath) :
    |evalOpenPath K hq u 1 1| ≤ 2 ^ wordComplexity u :=
  (diag_bound (matOpNormLe_evalOpenPath_uncond hq u)).trans
    (openPathNormBound_le_two_pow_complexity u)

/-- **two-`d₁` estimate with the diagonal remainder written as traces.** The
equal-parity remainder `2 |M(1, 1) N(1, 1)|` is `2 |τ(u σ_u)| |τ(v σ_v)|`, the product of the
normalized traces of the two segments closed by `d₀^{parity}`. -/
theorem abs_openPathNormTrace_two_d1_traces (hq : q % 4 = 1) (u v : OpenPath)
    (hu : ∀ s ∈ u, dilationLetter s) (hv : ∀ s ∈ v, dilationLetter s) :
    let w := u ++ [.det (.mask false true)] ++ v ++ [.det (.mask false true)]
    |openPathNormTrace K hq w| ≤ 2 ^ wordComplexity w / Real.sqrt q +
      if dilationParity u = dilationParity v then
        2 * |openPathNormTrace K hq (u ++ [.det (.mask (dilationParity u) false)])| *
          |openPathNormTrace K hq (v ++ [.det (.mask (dilationParity v) false)])| else 0 := by
  have h := abs_openPathNormTrace_two_d1 hq u v hu hv
  rw [evalOpenPath_one_one_eq hq u hu, evalOpenPath_one_one_eq hq v hv, abs_mul,
    ← mul_assoc] at h
  exact h

/-- **Equal-parity two-`d₁` words with one bounded segment.** If the closed segment
`u d₀^{parity}` has normalized trace at most `A / √q`, then so does the whole word, up to the
factor `2 · 2 ^ L(v)` and the error. -/
theorem abs_openPathNormTrace_two_d1_of_left (hq : q % 4 = 1) (u v : OpenPath)
    (hu : ∀ s ∈ u, dilationLetter s) (hv : ∀ s ∈ v, dilationLetter s) {A : ℝ}
    (hA : |openPathNormTrace K hq (u ++ [.det (.mask (dilationParity u) false)])| ≤
      A / Real.sqrt q) :
    let w := u ++ [.det (.mask false true)] ++ v ++ [.det (.mask false true)]
    |openPathNormTrace K hq w| ≤
      (2 ^ wordComplexity w + 2 * A * 2 ^ wordComplexity v) / Real.sqrt q := by
  intro w
  have h := abs_openPathNormTrace_two_d1_traces hq u v hu hv
  have hv' : |openPathNormTrace K hq (v ++ [.det (.mask (dilationParity v) false)])| ≤
      2 ^ wordComplexity v := by
    rw [← evalOpenPath_one_one_eq hq v hv]
    exact abs_evalOpenPath_one_one_le hq v
  have hA0 : 0 ≤ A / Real.sqrt q := (abs_nonneg _).trans hA
  have hp : 0 ≤ (2 : ℝ) ^ wordComplexity v := by positivity
  have hR : 0 ≤ 2 * A * 2 ^ wordComplexity v / Real.sqrt q := by
    rw [show 2 * A * 2 ^ wordComplexity v / Real.sqrt q =
      2 * (A / Real.sqrt q) * 2 ^ wordComplexity v by ring]
    exact mul_nonneg (mul_nonneg (by norm_num) hA0) hp
  refine h.trans ?_
  rw [add_div]
  refine add_le_add le_rfl ?_
  split
  · calc _ ≤ 2 * (A / Real.sqrt q) * 2 ^ wordComplexity v :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hv' (abs_nonneg _)
            (mul_nonneg (by norm_num) hA0)
      _ = _ := by ring
  · exact hR

/-- The same with the bound on the right segment. -/
theorem abs_openPathNormTrace_two_d1_of_right (hq : q % 4 = 1) (u v : OpenPath)
    (hu : ∀ s ∈ u, dilationLetter s) (hv : ∀ s ∈ v, dilationLetter s) {A : ℝ}
    (hA : |openPathNormTrace K hq (v ++ [.det (.mask (dilationParity v) false)])| ≤
      A / Real.sqrt q) :
    let w := u ++ [.det (.mask false true)] ++ v ++ [.det (.mask false true)]
    |openPathNormTrace K hq w| ≤
      (2 ^ wordComplexity w + 2 * A * 2 ^ wordComplexity u) / Real.sqrt q := by
  intro w
  have h := abs_openPathNormTrace_two_d1_traces hq u v hu hv
  have hu' : |openPathNormTrace K hq (u ++ [.det (.mask (dilationParity u) false)])| ≤
      2 ^ wordComplexity u := by
    rw [← evalOpenPath_one_one_eq hq u hu]
    exact abs_evalOpenPath_one_one_le hq u
  have hA0 : 0 ≤ A / Real.sqrt q := (abs_nonneg _).trans hA
  have hp : 0 ≤ (2 : ℝ) ^ wordComplexity u := by positivity
  have hR : 0 ≤ 2 * A * 2 ^ wordComplexity u / Real.sqrt q := by
    rw [show 2 * A * 2 ^ wordComplexity u / Real.sqrt q =
      2 * (A / Real.sqrt q) * 2 ^ wordComplexity u by ring]
    exact mul_nonneg (mul_nonneg (by norm_num) hA0) hp
  refine h.trans ?_
  rw [add_div]
  refine add_le_add le_rfl ?_
  split
  · calc _ ≤ 2 * 2 ^ wordComplexity u * (A / Real.sqrt q) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu' (by norm_num)) hA (abs_nonneg _)
            (mul_nonneg (by norm_num) hp)
      _ = _ := by ring
  · exact hR

end TwoD1

/-! ## Section 3: the stabilizer single-Mellin words and the Mellin marginal -/

section Marginal

local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)

section Inversion

variable [Fact (ringChar K ≠ 2)] (ι : PadicAlgCl 2 →+* ℂ)

/-- **Mellin inversion of the marginal at `1`.** `(q - 1)` times the marginal trace is the sum
over the admissible characters `η⁴ ≠ 1` of `U_m(h₀(η)/2) U_n(h₁(η)/2) J(η)^j`, the summand of
`lem:marginal`, plus the at most four exceptional Mellin coefficients. -/
theorem card_mul_sumTrace_marginal_eq [Fintype (MulChar K ℂ)] [DecidableEq (MulChar K ℂ)]
    (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    (Fintype.card (MulChar K ℂ) : ℂ) * sumTrace ι (marginalTerms K ι m n j) 1 =
      (∑ η ∈ Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1),
        (U ℂ m).eval (mellinSignedSum K hq η / 2) *
          (U ℂ n).eval (mellinSignedSum K hq (η * χ) / 2) * jacobiPhase K hq η ^ j) +
      ∑ η ∈ Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 = 1),
        mellinTransform (sumTrace ι (marginalTerms K ι m n j)) η := by
  rw [← sum_mellinTransform, add_comm,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun η : MulChar K ℂ ↦ η ^ 4 = 1)]
  congr 1
  refine Finset.sum_congr rfl fun η hη => ?_
  rw [mellinTransform_marginalTerms,
    mellinTransform_phasePower_of_admissible ι η hq j (Finset.mem_filter.mp hη).2,
    mellinSignedSum_eq_traceFunction ι, mellinSignedSum_eq_traceFunction ι]
  rfl

/-- **The exact normal-form identity.** For a normal form with trivial permutation and
conference labels in `{0, 2}` (in particular every pair-stabilizer gap with `π = 1`),
`Tr(E_{a,b} T_w m) = Re M_{a,b}(|w|) · Tr(m_res)`, where `M_{a,b}(j)` is the Mellin marginal
`sumTrace (marginalTerms a b j)` at `1` and `m_res` the residual mask. -/
theorem trace_mellin_nfMat_eq_marginal (hq : q % 4 = 1) (a b : ℕ) (nf : DetNormalForm)
    (hr : ReducedWord nf.confWord) (hw : ∀ d ∈ nf.confWord, d = 0 ∨ d = 2)
    (hp : nf.perm = 1) :
    (mellinOp K hq a b * nfMat K nf).trace =
      (sumTrace ι (marginalTerms K ι a b nf.confWord.length) 1).re *
        (maskOf K (residualMask nf.confWord nf.mask)).trace := by
  rw [nfMat, hp, AppendixAS3.permTorusMat_one_eq, Matrix.mul_one, ← Matrix.mul_assoc]
  exact trace_mellin_conf_mask ι hq a b _ hr hw nf.mask

/-- With a trivial residual mask the normalized normal-form trace is exactly the real part of
the Mellin marginal. -/
theorem trace_mellin_nfMat_div_card_eq_marginal (hq : q % 4 = 1) (a b : ℕ)
    (nf : DetNormalForm) (hr : ReducedWord nf.confWord) (hw : ∀ d ∈ nf.confWord, d = 0 ∨ d = 2)
    (hp : nf.perm = 1) (hm : residualMask nf.confWord nf.mask = 0) :
    (mellinOp K hq a b * nfMat K nf).trace / (Fintype.card Kˣ : ℝ) =
      (sumTrace ι (marginalTerms K ι a b nf.confWord.length) 1).re := by
  rw [trace_mellin_nfMat_eq_marginal ι hq a b nf hr hw hp, hm, maskOf_zero, Matrix.trace_one,
    mul_div_assoc, div_self card_units_real_pos.ne', mul_one]

/-- **The path identity, up to the punctures.** For a single-Mellin word whose cyclic gap has
trivial permutation, labels in `{0, 2}` and trivial residual mask, the normalized trace differs
from `Re M_{a,b}(|w|)` by at most `(a + 1)(b + 1) · 22 n² / (q - 1)`, `n` the gap length. -/
theorem abs_openPathNormTrace_sub_marginal_le (hq : q % 4 = 1) (g₁ g₂ : List DetLetter)
    (a b : ℕ) (hw : ∀ d ∈ (detNormalForm (g₂ ++ g₁)).confWord, d = 0 ∨ d = 2)
    (hp : (detNormalForm (g₂ ++ g₁)).perm = 1)
    (hm : residualMask (detNormalForm (g₂ ++ g₁)).confWord (detNormalForm (g₂ ++ g₁)).mask = 0) :
    |openPathNormTrace K hq (g₁.map OpenLetter.det ++ [.mellin a b] ++ g₂.map OpenLetter.det) -
      (sumTrace ι (marginalTerms K ι a b (detNormalForm (g₂ ++ g₁)).confWord.length) 1).re| ≤
      ((a : ℝ) + 1) * ((b : ℝ) + 1) * (22 * ((g₂ ++ g₁).length : ℝ) ^ 2) /
        (Fintype.card Kˣ : ℝ) := by
  have hr := abs_trace_sub_le_of_near ((near_evalDetPath_nfMat hq (g₂ ++ g₁)).mul_left
    (op_bound hq a b))
  rw [openPathNormTrace, AppendixAMellinMulti.trace_evalOpenPath_rotate,
    ← trace_mellin_nfMat_div_card_eq_marginal ι hq a b _ (detNormalForm_reduced _) hw hp hm,
    ← sub_div, abs_div, abs_of_pos card_units_real_pos]
  simp only [evalOpenLetter]
  exact div_le_div_of_nonneg_right hr card_units_real_pos.le

/-- **`lem:marginal` bounds the full marginal at `1`.** `MellinMarginalStmt` averages over the
admissible characters only; Mellin inversion (`card_mul_sumTrace_marginal_eq`) adds back the at
most four exceptional characters, each of size at most `(m + 1)(n + 1)`, at the cost
`4 (m + 1)(n + 1) / (q - 1) ≤ 4 (m + 1)(n + 1) / √q`. When no character is admissible the
exceptional bound alone applies. -/
theorem exists_norm_sumTrace_marginal_le (hmarg : Mellin.MellinMarginalStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (_ : Fintype.card F % 4 = 1) [Fact (ringChar F ≠ 2)] (ι : PadicAlgCl 2 →+* ℂ)
      (m n : ℕ) (j : ℤ), (m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0) →
      ‖sumTrace ι (marginalTerms F ι m n j) 1‖ ≤
        (C * ((m + 1 : ℝ) * (n + 1 : ℝ) *
            (1 + (|j| : ℝ) + (m : ℝ) * (m + 2) + (n : ℝ) * (n + 2))) +
          4 * ((m + 1 : ℝ) * (n + 1 : ℝ))) / Real.sqrt (Fintype.card F : ℝ) := by
  obtain ⟨C, hC, h⟩ := hmarg
  refine ⟨C, hC, fun F _ _ _ hq _ ι m n j hne => ?_⟩
  let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite _
  let _ : DecidableEq (MulChar F ℂ) := Classical.decEq _
  set N := Fintype.card (MulChar F ℂ)
  set D : ℝ := (m + 1 : ℝ) * (n + 1 : ℝ) with hD
  set P : ℝ := D * (1 + (|j| : ℝ) + (m : ℝ) * (m + 2) + (n : ℝ) * (n + 2)) with hP
  set f := sumTrace ι (marginalTerms F ι m n j)
  set adm := Finset.univ.filter (fun η : MulChar F ℂ ↦ η ^ 4 ≠ 1)
  set bad := Finset.univ.filter (fun η : MulChar F ℂ ↦ η ^ 4 = 1)
  have hN : N = Fintype.card F - 1 :=
    (Fintype.card_congr (MulChar.mulEquiv_units F ℂ).some.toEquiv).trans (Fintype.card_units F)
  have hq5 := five_le_card hq
  have hNr : (N : ℝ) = Fintype.card F - 1 := by
    rw [hN, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ Fintype.card F by positivity)
  have hs0 : 0 < Real.sqrt (Fintype.card F : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsN : Real.sqrt (Fintype.card F : ℝ) ≤ N := by
    rw [hNr]
    nlinarith
  have hD0 : 0 ≤ D := by positivity
  have hP0 : 0 ≤ P := by positivity
  have hid := card_mul_sumTrace_marginal_eq ι hq m n j
  have hcyc : IsCyclic (MulChar F ℂ) :=
    (MulChar.mulEquiv_units F ℂ).some.isCyclic.mpr inferInstance
  have hb : bad.card ≤ 4 := IsCyclic.card_pow_eq_one_le (by decide)
  have hbad : ‖∑ η ∈ bad, mellinTransform f η‖ ≤ 4 * D := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun η _ =>
      norm_mellinTransform_marginalTerms_le ι hq m n j η).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hD0
  have hadm : ‖∑ η ∈ adm, (U ℂ m).eval (mellinSignedSum F hq η / 2) *
      (U ℂ n).eval (mellinSignedSum F hq (η * (quadraticChar F).ringHomComp
        (Int.castRingHom ℂ)) / 2) * jacobiPhase F hq η ^ j‖ ≤
      N * (C * P / Real.sqrt (Fintype.card F : ℝ)) := by
    by_cases hne' : adm.Nonempty
    · have h1 : ‖(adm.card : ℂ)⁻¹ * ∑ η ∈ adm, (U ℂ m).eval (mellinSignedSum F hq η / 2) *
          (U ℂ n).eval (mellinSignedSum F hq (η * (quadraticChar F).ringHomComp
            (Int.castRingHom ℂ)) / 2) * jacobiPhase F hq η ^ j‖ ≤
          C * P / Real.sqrt (Fintype.card F : ℝ) := by
        refine (h F hq hne' m n j hne).trans (le_of_eq ?_)
        rw [hP, hD]
      have hc : (adm.card : ℂ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr hne').ne'
      have hcN : (adm.card : ℝ) ≤ N := by
        exact_mod_cast Finset.card_le_univ adm
      rw [← mul_inv_cancel_left₀ hc (∑ η ∈ adm, _), norm_mul, Complex.norm_natCast]
      exact mul_le_mul hcN h1 (norm_nonneg _) (Nat.cast_nonneg _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne', Finset.sum_empty, norm_zero]
      positivity
  have hmain : (N : ℝ) * ‖f 1‖ ≤ N * (C * P / Real.sqrt (Fintype.card F : ℝ)) + 4 * D := by
    have he : (N : ℝ) * ‖f 1‖ = ‖(N : ℂ) * f 1‖ := by rw [norm_mul, Complex.norm_natCast]
    rw [he, hid]
    exact (norm_add_le _ _).trans (add_le_add hadm hbad)
  have hNpos : (0 : ℝ) < N := hs0.trans_le hsN
  have h4 : 4 * D / N ≤ 4 * D / Real.sqrt (Fintype.card F : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hs0 hsN
  have hf : ‖f 1‖ ≤ C * P / Real.sqrt (Fintype.card F : ℝ) + 4 * D / N := by
    have he : ‖f 1‖ = (N * ‖f 1‖) / N := by field_simp
    rw [he, div_le_iff₀ hNpos, add_mul, div_mul_cancel₀ _ hNpos.ne']
    linarith [hmain]
  refine hf.trans ?_
  rw [add_div]
  exact add_le_add le_rfl h4

end Inversion

section Growth

private lemma succ_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ 2 ^ k := by
  exact_mod_cast Nat.lt_pow_self (n := k) (show 1 < 2 by decide)

/-- `a + b` is at most the complexity of `E_{a,b}`. -/
theorem add_le_complexity_mellin (a b : ℕ) : a + b ≤ (OpenLetter.mellin a b).complexity := by
  simp only [OpenLetter.complexity]
  split_ifs <;> omega

/-- The polynomial factors of the Mellin estimates are at most `64 ^ L`, where
`L = n + L(E_{a,b})` is the complexity of a single-Mellin word with a gap of length `n`. -/
theorem growth_sixtyFour (a b n : ℕ) {j : ℝ} (hj : j ≤ n) :
    ((a : ℝ) + 1) * ((b : ℝ) + 1) * (1 + j + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) ≤
        64 ^ (n + (OpenLetter.mellin a b).complexity) ∧
      ((a : ℝ) + 1) * ((b : ℝ) + 1) * (n : ℝ) ^ 2 ≤
        64 ^ (n + (OpenLetter.mellin a b).complexity) ∧
      ((a : ℝ) + 1) * ((b : ℝ) + 1) ≤ 64 ^ (n + (OpenLetter.mellin a b).complexity) := by
  set c := (OpenLetter.mellin a b).complexity
  have hc := add_le_complexity_mellin a b
  have ha := succ_le_two_pow a
  have hb := succ_le_two_pow b
  have hn := succ_le_two_pow n
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h64 : (2 : ℝ) ^ (n + 3 * a + 3 * b) ≤ 64 ^ (n + c) := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hbig : ((n : ℝ) + 1) * (((a : ℝ) + 1) ^ 3 * ((b : ℝ) + 1) ^ 3) ≤
      2 ^ (n + 3 * a + 3 * b) := by
    calc _ ≤ (2 : ℝ) ^ n * (((2 : ℝ) ^ a) ^ 3 * ((2 : ℝ) ^ b) ^ 3) := by gcongr
      _ = 2 ^ (n + 3 * a + 3 * b) := by ring
  have hx : (1 : ℝ) ≤ ((a : ℝ) + 1) ^ 2 := by nlinarith
  have hy : (1 : ℝ) ≤ ((b : ℝ) + 1) ^ 2 := by nlinarith
  have hpoly : 1 + j + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2) ≤
      ((n : ℝ) + 1) * (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      mul_nonneg hn0 (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hx hy))]
  have hab1 : (1 : ℝ) ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ (hbig.trans h64)
    calc ((a : ℝ) + 1) * ((b : ℝ) + 1) * (1 + j + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2))
        ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) *
          (((n : ℝ) + 1) * (((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2)) := by gcongr
      _ = ((n : ℝ) + 1) * (((a : ℝ) + 1) ^ 3 * ((b : ℝ) + 1) ^ 3) := by ring
  · have h2 : (2 : ℝ) ^ (2 * n + a + b) ≤ 64 ^ (n + c) := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hn' : (n : ℝ) ≤ 2 ^ n := by linarith
    refine le_trans ?_ h2
    calc ((a : ℝ) + 1) * ((b : ℝ) + 1) * (n : ℝ) ^ 2
        ≤ (2 : ℝ) ^ a * 2 ^ b * ((2 : ℝ) ^ n) ^ 2 := by gcongr
      _ = 2 ^ (2 * n + a + b) := by ring
  · have h2 : (2 : ℝ) ^ (a + b) ≤ 64 ^ (n + c) := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    refine le_trans ?_ h2
    calc ((a : ℝ) + 1) * ((b : ℝ) + 1) ≤ (2 : ℝ) ^ a * 2 ^ b := by gcongr
      _ = 2 ^ (a + b) := by ring

end Growth

end Marginal

/-! ## Section 4: uniform bounds on families of open paths -/

section Families

open Paley.FreeProb.Row5FromMellinOnlyOpenWord

/-- Every path satisfying `P` has normalized trace at most `C · 64^L / √q`, over every finite
field with `q ≡ 1 (mod 4)`, where `L` is the complexity. -/
def Bounded64 (C : ℝ) (P : OpenPath → Prop) : Prop :=
  ∀ w, P w → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1),
    |openPathNormTrace F hq w| ≤ C * 64 ^ wordComplexity w / Real.sqrt (Fintype.card F : ℝ)

theorem Bounded64.mono {C C' : ℝ} {P Q : OpenPath → Prop} (h : Bounded64 C P) (hC : C ≤ C')
    (hQP : ∀ w, Q w → P w) : Bounded64 C' Q := fun w hw F _ _ _ hq =>
  (h w (hQP w hw) F hq).trans
    (div_le_div_of_nonneg_right (by gcongr) (Real.sqrt_nonneg _))

theorem Bounded64.or {C C' : ℝ} {P Q : OpenPath → Prop} (hP : Bounded64 C P)
    (hQ : Bounded64 C' Q) (hC : 0 ≤ C) (hC' : 0 ≤ C') :
    Bounded64 (C + C') fun w => P w ∨ Q w := by
  rintro w (hw | hw) F _ _ _ hq
  · exact (hP.mono (le_add_of_nonneg_right hC') fun _ h => h) w hw F hq
  · exact (hQ.mono (le_add_of_nonneg_left hC) fun _ h => h) w hw F hq

/-- A uniform bound gives `thm:open` on the family, with `C_Q = 64`. -/
theorem Bounded64.openWordCancellationOn {C : ℝ} {P : OpenPath → Prop} (h : Bounded64 C P)
    (hC : 0 < C) : OpenWordCancellationOn P :=
  ⟨C, 64, hC, by norm_num, fun w hw F _ _ _ hq _ => h w hw F hq⟩

/-- `thm:open` on two families gives it on their union. -/
theorem openWordCancellationOn_or {P Q : OpenPath → Prop} (hP : OpenWordCancellationOn P)
    (hQ : OpenWordCancellationOn Q) : OpenWordCancellationOn fun w => P w ∨ Q w := by
  obtain ⟨C, Cq, hC, hCq, hall⟩ := hP
  obtain ⟨C', Cq', hC', hCq', hall'⟩ := hQ
  refine ⟨C + C', max Cq Cq', by positivity, hCq.trans (le_max_left _ _),
    fun w hw F _ _ _ hq hchar => ?_⟩
  have hs : 0 ≤ Real.sqrt (Fintype.card F : ℝ) := Real.sqrt_nonneg _
  have h₁ : Cq ^ wordComplexity w ≤ max Cq Cq' ^ wordComplexity w :=
    pow_le_pow_left₀ (by linarith) (le_max_left _ _) _
  have h₂ : Cq' ^ wordComplexity w ≤ max Cq Cq' ^ wordComplexity w :=
    pow_le_pow_left₀ (by linarith) (le_max_right _ _) _
  have h₀ : (0 : ℝ) ≤ max Cq Cq' ^ wordComplexity w :=
    pow_nonneg ((zero_le_one.trans hCq).trans (le_max_left _ _)) _
  rcases hw with hw | hw
  · refine (hall w hw F hq hchar).trans (div_le_div_of_nonneg_right ?_ hs)
    nlinarith [mul_le_mul_of_nonneg_left h₁ hC.le]
  · refine (hall' w hw F hq hchar).trans (div_le_div_of_nonneg_right ?_ hs)
    nlinarith [mul_le_mul_of_nonneg_left h₂ hC'.le]

/-- The cyclic rotations `y x` of a path `x y` satisfying `P`. -/
def RotClosure (P : OpenPath → Prop) (w : OpenPath) : Prop :=
  ∃ x y : OpenPath, w = x ++ y ∧ P (y ++ x)

theorem RotClosure.self {P : OpenPath → Prop} {w : OpenPath} (h : P w) : RotClosure P w :=
  ⟨[], w, by simp, by simpa using h⟩

theorem RotClosure.mono {P Q : OpenPath → Prop} (hPQ : ∀ w, P w → Q w) {w : OpenPath}
    (h : RotClosure P w) : RotClosure Q w := by
  obtain ⟨x, y, rfl, h⟩ := h
  exact ⟨x, y, rfl, hPQ _ h⟩

theorem openPathNormTrace_append_comm (hq : q % 4 = 1) (x y : OpenPath) :
    openPathNormTrace K hq (x ++ y) = openPathNormTrace K hq (y ++ x) := by
  rw [openPathNormTrace, openPathNormTrace, evalOpenPath_append, evalOpenPath_append,
    Matrix.trace_mul_comm]

theorem wordComplexity_append_comm (x y : OpenPath) :
    wordComplexity (x ++ y) = wordComplexity (y ++ x) := by
  rw [wordComplexity_append, wordComplexity_append, add_comm]

/-- Bounds pass to cyclic rotations. -/
theorem Bounded64.rot {C : ℝ} {P : OpenPath → Prop} (h : Bounded64 C P) :
    Bounded64 C (RotClosure P) := by
  rintro w ⟨x, y, rfl, hw⟩ F _ _ _ hq
  rw [openPathNormTrace_append_comm, wordComplexity_append_comm]
  exact h _ hw F hq

theorem sqrt_card_le_card_units (hq : q % 4 = 1) :
    Real.sqrt (q : ℝ) ≤ (Fintype.card Kˣ : ℝ) := by
  have hq5 := five_le_card hq
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ q by positivity)
  rw [card_units_real hq]
  nlinarith [Real.sqrt_nonneg (q : ℝ)]

theorem pow_le_sixtyFour_pow {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 64) (n : ℕ) :
    r ^ n ≤ (64 : ℝ) ^ n :=
  pow_le_pow_left₀ hr0 hr n

/-- A bound `A · r^L / √q` with `r ≤ 64` is a `Bounded64` bound. -/
theorem div_sqrt_le_of_le {A B C : ℝ} {F : Type} [Fintype F] (h : A ≤ B) (hBC : B ≤ C) :
    A / Real.sqrt (Fintype.card F : ℝ) ≤ C / Real.sqrt (Fintype.card F : ℝ) :=
  div_le_div_of_nonneg_right (h.trans hBC) (Real.sqrt_nonneg _)

theorem wordComplexity_map_det (g : List DetLetter) :
    wordComplexity (g.map OpenLetter.det) = g.length := by
  induction g with
  | nil => rfl
  | cons d g ih => rw [List.map_cons, wordComplexity_cons, ih, List.length_cons, add_comm]; rfl

theorem wordComplexity_single (g₁ g₂ : List DetLetter) (a b : ℕ) :
    wordComplexity (g₁.map OpenLetter.det ++ [.mellin a b] ++ g₂.map OpenLetter.det) =
      (g₂ ++ g₁).length + (OpenLetter.mellin a b).complexity := by
  simp only [wordComplexity_append, wordComplexity_map_det, wordComplexity_cons,
    wordComplexity_nil, List.length_append]
  omega

end Families

/-! ## Section 5: single-Mellin words -/

section Single

open Paley.FreeProb.Row5FromMellinOnlyOpenWord

/-- The single-Mellin words `g₁ E_{a,b} g₂`, `a + b > 0`, whose cyclic gap `g₂ g₁` has a normal
form satisfying `G a b`. -/
def SingleGapShape (G : ℕ → ℕ → DetNormalForm → Prop) (w : OpenPath) : Prop :=
  ∃ (g₁ g₂ : List DetLetter) (a b : ℕ), 0 < a + b ∧ G a b (detNormalForm (g₂ ++ g₁)) ∧
    w = g₁.map OpenLetter.det ++ [.mellin a b] ++ g₂.map OpenLetter.det

theorem SingleGapShape.mono {G G' : ℕ → ℕ → DetNormalForm → Prop}
    (h : ∀ a b nf, 0 < a + b → G a b nf → G' a b nf) {w : OpenPath}
    (hw : SingleGapShape G w) : SingleGapShape G' w := by
  obtain ⟨g₁, g₂, a, b, hab, hG, rfl⟩ := hw
  exact ⟨g₁, g₂, a, b, hab, h _ _ _ hab hG, rfl⟩

/-- All conference labels of the normal form are `0` or `2` (`U` and `d₀ U d₀`). -/
def EvenLabels (nf : DetNormalForm) : Prop := ∀ d ∈ nf.confWord, d = 0 ∨ d = 2

/-- single odd run: trivial permutation, mask `1` or `d₀`, and the labels `1, 3`
form one nonempty block. -/
def OddRunGap (nf : DetNormalForm) : Prop :=
  nf.perm = 1 ∧ (nf.mask = 0 ∨ nf.mask = 2) ∧
    ∃ p w r : List (Fin 4), nf.confWord = p ++ w.map (xorFin4 1) ++ r ∧
      (∀ d ∈ p ++ w ++ r, d = 0 ∨ d = 2) ∧ ReducedWord w ∧ w ≠ []

/-- odd tail: trivial permutation, mask `d₁` or `d₀ d₁`, and a final block of
labels conjugated by the mask. -/
def OddTailGap (nf : DetNormalForm) : Prop :=
  nf.perm = 1 ∧ (nf.mask = 1 ∨ nf.mask = 3) ∧
    ∃ p w : List (Fin 4), nf.confWord = p ++ w.map (xorFin4 nf.mask) ∧
      ∀ d ∈ p ++ w, d = 0 ∨ d = 2

/-- The single-Mellin gaps closed with no hypothesis: `Covered` , the odd run and the
odd tail . -/
def ClosedGap (a b : ℕ) (nf : DetNormalForm) : Prop :=
  (EvenLabels nf ∧ Covered a b nf) ∨ OddRunGap nf ∨ OddTailGap nf

theorem bounded_singleClosed : Bounded64 54 (SingleGapShape ClosedGap) := by
  rintro w ⟨g₁, g₂, a, b, -, hG, rfl⟩ F _ _ _ hq
  have h : |openPathNormTrace F hq
      (g₁.map OpenLetter.det ++ [.mellin a b] ++ g₂.map OpenLetter.det)| ≤
      54 * 4 ^ wordComplexity
        (g₁.map OpenLetter.det ++ [.mellin a b] ++ g₂.map OpenLetter.det) /
        Real.sqrt (Fintype.card F : ℝ) := by
    rcases hG with ⟨hw, hc⟩ | ⟨hp, hm, p, v, r, hl, he, hr, hne⟩ | ⟨hp, hm, p, v, hl, he⟩
    · exact abs_openPathNormTrace_single_mellin hq g₁ g₂ a b hw hc
    · exact abs_openPathNormTrace_single_mellin_odd_run hq g₁ g₂ a b p v r hp hm hl he hr hne
    · exact abs_openPathNormTrace_single_mellin_odd_tail hq g₁ g₂ a b p v hp hm hl he
  exact h.trans (div_sqrt_le_of_le le_rfl (by gcongr; norm_num))

section Conditional

variable (hq : q % 4 = 1)

/-- **Every single-Mellin word with conference labels in `{0, 2}`, from `lem:marginal`.**
This includes every pair-stabilizer gap (`InStab`), any degrees `(a, b)`, any number of
conference steps `j` and any mask. A nontrivial permutation is estimate; with trivial
permutation the trace is the Mellin marginal (`trace_mellin_nfMat_eq_marginal`) up to the
punctures, bounded by `exists_norm_sumTrace_marginal_le`. -/
theorem bounded_singleEven_of_marginal (hmarg : Mellin.MellinMarginalStmt) :
    ∃ C : ℝ, 0 < C ∧ Bounded64 C (SingleGapShape fun _ _ nf => EvenLabels nf) := by
  obtain ⟨Cm, hCm, hM⟩ := exists_norm_sumTrace_marginal_le hmarg
  refine ⟨2 * Cm + 84, by positivity, ?_⟩
  rintro w ⟨g₁, g₂, a, b, hab, hw, rfl⟩ F _ _ _ hq
  rw [wordComplexity_single]
  set n := (g₂ ++ g₁).length
  set c := (OpenLetter.mellin a b).complexity
  have h64 : (0 : ℝ) ≤ 64 ^ (n + c) := by positivity
  by_cases hp : (detNormalForm (g₂ ++ g₁)).perm = 1
  swap
  · have h : |openPathNormTrace F hq
        (g₁.map OpenLetter.det ++ [.mellin a b] ++ g₂.map OpenLetter.det)| ≤
        54 * 4 ^ (n + c) / Real.sqrt (Fintype.card F : ℝ) := by
      have h := abs_openPathNormTrace_single_mellin hq g₁ g₂ a b hw (Or.inl hp)
      simp only [wordComplexity_single] at h
      exact h
    refine h.trans (div_sqrt_le_of_le (B := 54 * 64 ^ (n + c)) ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (pow_le_sixtyFour_pow (by norm_num) (by norm_num) _)
        (by norm_num)
    · nlinarith
  have : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  set nf := detNormalForm (g₂ ++ g₁)
  set L := nf.confWord.length
  set D : ℝ := ((a : ℝ) + 1) * ((b : ℝ) + 1)
  set X : ℝ := Cm * (D * (1 + (L : ℝ) + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2))) + 4 * D
  have hL : (L : ℝ) ≤ n := by exact_mod_cast length_detNormalForm_confWord_le (g₂ ++ g₁)
  obtain ⟨g1, g2, g3⟩ := growth_sixtyFour a b n hL
  have hD0 : 0 ≤ D := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hs0 : 0 < Real.sqrt (Fintype.card F : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hf : ‖sumTrace ι (marginalTerms F ι a b L) 1‖ ≤ X / Real.sqrt (Fintype.card F : ℝ) := by
    have h := hM F hq ι a b L (by omega)
    simpa only [Int.cast_natCast, Nat.abs_cast] using h
  have hmask : |(maskOf F (residualMask nf.confWord nf.mask)).trace| ≤
      Real.sqrt (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ) := by
    rw [maskOf, maskMat, Matrix.trace_diagonal, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      fun x _ ↦ abs_maskVal_le_one _ _ x).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_units]
    exact_mod_cast Nat.sub_le _ _
  have ht : |(mellinOp F hq a b * nfMat F nf).trace| ≤ X * Real.sqrt (Fintype.card F : ℝ) := by
    rw [trace_mellin_nfMat_eq_marginal ι hq a b nf (detNormalForm_reduced _) hw hp, abs_mul]
    calc _ ≤ X / Real.sqrt (Fintype.card F : ℝ) *
          (Real.sqrt (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ)) :=
          mul_le_mul ((Complex.abs_re_le_norm _).trans hf) hmask (abs_nonneg _)
            (div_nonneg hX0 hs0.le)
      _ = X * Real.sqrt (Fintype.card F : ℝ) := by field_simp
  have hr := abs_trace_sub_le_of_near ((near_evalDetPath_nfMat hq (g₂ ++ g₁)).mul_left
    (op_bound hq a b))
  have htot : |(mellinOp F hq a b * evalOpenPath F hq ((g₂ ++ g₁).map OpenLetter.det)).trace| ≤
      X * Real.sqrt (Fintype.card F : ℝ) + D * (22 * (n : ℝ) ^ 2) := by
    have := abs_sub_abs_le_abs_sub
      (mellinOp F hq a b * evalOpenPath F hq ((g₂ ++ g₁).map OpenLetter.det)).trace
      (mellinOp F hq a b * nfMat F nf).trace
    linarith
  have hn := normalize_trace hq hX0 (by positivity) htot
  rw [openPathNormTrace, AppendixAMellinMulti.trace_evalOpenPath_rotate]
  simp only [evalOpenLetter]
  refine hn.trans (div_sqrt_le_of_le le_rfl ?_)
  have hCm0 := hCm.le
  nlinarith [mul_le_mul_of_nonneg_left g1 hCm0]

end Conditional

/-- The single-Mellin words whose cyclic gap lies in the pair stabilizer `⟨U, d₀, R_j⟩`. -/
def IsStabSingleMellinPath (w : OpenPath) : Prop := SingleGapShape (fun _ _ nf => InStab nf) w

theorem evenLabels_of_inStab {nf : DetNormalForm} (h : InStab nf) : EvenLabels nf := h.2.2

/-- **Target 1, conditional part: `lem:marginal` gives `thm:open` on every stabilizer
single-Mellin word**, of any degree, phase and stabilizer gap. -/
theorem openWordCancellationOn_stabSingleMellin_of_marginal
    (hmarg : Mellin.MellinMarginalStmt) : OpenWordCancellationOn IsStabSingleMellinPath := by
  obtain ⟨C, hC, h⟩ := bounded_singleEven_of_marginal hmarg
  exact (h.mono le_rfl fun w (hw : IsStabSingleMellinPath w) =>
    SingleGapShape.mono (fun _ _ _ _ h => evenLabels_of_inStab h) hw).openWordCancellationOn hC

/-- **Target 1, unconditional part: stabilizer single-Mellin words of total degree at most two,
with any phase.** -/
theorem bounded_stabSingleMellin_through_two :
    Bounded64 54 (SingleGapShape fun a b nf => InStab nf ∧ a + b ≤ 2) :=
  bounded_singleClosed.mono le_rfl fun _ hw => SingleGapShape.mono (fun _ _ _ hab ⟨hs, h2⟩ =>
    .inl ⟨evenLabels_of_inStab hs, .inr (.inr ⟨hab, .inl h2⟩)⟩) hw

/-- **Target 1, unconditional part: the pure cubic stabilizer words at zero phase.** -/
theorem bounded_stabSingleMellin_pure_cubic :
    Bounded64 54 (SingleGapShape fun a b nf =>
      InStab nf ∧ a + b = 3 ∧ min a b = 0 ∧ nf.confWord = []) :=
  bounded_singleClosed.mono le_rfl fun _ hw => SingleGapShape.mono
    (fun _ _ _ hab ⟨hs, h3, hm, he⟩ =>
      .inl ⟨evenLabels_of_inStab hs, .inr (.inr ⟨hab, .inr ⟨h3, hm, he⟩⟩)⟩) hw

end Single

/-! ## Section 6: the closed multi-letter shapes -/

section Shapes

open AppendixAMellinMulti

/-- `(a + 1)(b + 1) ≤ 64 ^ L(E_{a,b})`. -/
theorem mellin_factor_le_sixtyFour (a b : ℕ) :
    ((a : ℝ) + 1) * ((b : ℝ) + 1) ≤ 64 ^ (OpenLetter.mellin a b).complexity := by
  simpa using (growth_sixtyFour a b 0 (j := 0) (by simp)).2.2

/-- One mask `d₁` or `d₀ d₁` among dilation letters . -/
def OneD1Shape (w : OpenPath) : Prop :=
  ∃ (u v : OpenPath) (b : Bool), (∀ s ∈ u, dilationLetter s) ∧ (∀ s ∈ v, dilationLetter s) ∧
    w = u ++ [.det (.mask b true)] ++ v

theorem bounded_oneD1 : Bounded64 1 OneD1Shape := by
  rintro w ⟨u, v, b, hu, hv, rfl⟩ F _ _ _ hq
  have h : |openPathNormTrace F hq (u ++ [.det (.mask b true)] ++ v)| ≤
      2 ^ wordComplexity (u ++ [.det (.mask b true)] ++ v) / (Fintype.card Fˣ : ℝ) :=
    abs_openPathNormTrace_one_d1 hq u v b hu hv
  have hs0 : 0 < Real.sqrt (Fintype.card F : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  refine h.trans ((div_le_div_of_nonneg_left (by positivity) hs0
    (sqrt_card_le_card_units hq)).trans ?_)
  rw [one_mul]
  exact div_le_div_of_nonneg_right (pow_le_sixtyFour_pow (by norm_num) (by norm_num) _)
    (Real.sqrt_nonneg _)

/-- Two masks `d₁` separated by dilation segments of opposite parity . -/
def TwoD1OppShape (w : OpenPath) : Prop :=
  ∃ u v : OpenPath, (∀ s ∈ u, dilationLetter s) ∧ (∀ s ∈ v, dilationLetter s) ∧
    dilationParity u ≠ dilationParity v ∧
    w = u ++ [.det (.mask false true)] ++ v ++ [.det (.mask false true)]

theorem bounded_twoD1Opp : Bounded64 1 TwoD1OppShape := by
  rintro w ⟨u, v, hu, hv, hpar, rfl⟩ F _ _ _ hq
  have h : |openPathNormTrace F hq
      (u ++ [.det (.mask false true)] ++ v ++ [.det (.mask false true)])| ≤
      2 ^ wordComplexity (u ++ [.det (.mask false true)] ++ v ++ [.det (.mask false true)]) /
        Real.sqrt (Fintype.card F : ℝ) +
      if dilationParity u = dilationParity v then
        2 * |evalOpenPath F hq u 1 1 * evalOpenPath F hq v 1 1| else 0 :=
    abs_openPathNormTrace_two_d1 hq u v hu hv
  simp only [hpar, ↓reduceIte, add_zero] at h
  refine h.trans (div_sqrt_le_of_le le_rfl ?_)
  rw [one_mul]
  exact pow_le_sixtyFour_pow (by norm_num) (by norm_num) _

/-- **Target 2's family.** Two masks `d₁` separated by dilation segments of equal parity, one of
whose closed segments `u d₀^{parity}` lies in the family `Q`. -/
def TwoD1EqShape (Q : OpenPath → Prop) (w : OpenPath) : Prop :=
  ∃ u v : OpenPath, (∀ s ∈ u, dilationLetter s) ∧ (∀ s ∈ v, dilationLetter s) ∧
    dilationParity u = dilationParity v ∧
    w = u ++ [.det (.mask false true)] ++ v ++ [.det (.mask false true)] ∧
    (Q (u ++ [.det (.mask (dilationParity u) false)]) ∨
      Q (v ++ [.det (.mask (dilationParity v) false)]))

theorem TwoD1EqShape.mono {Q Q' : OpenPath → Prop} (h : ∀ w, Q w → Q' w) {w : OpenPath}
    (hw : TwoD1EqShape Q w) : TwoD1EqShape Q' w := by
  obtain ⟨u, v, hu, hv, hp, he, hq⟩ := hw
  exact ⟨u, v, hu, hv, hp, he, hq.imp (h _) (h _)⟩

private lemma two_d1_growth {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (Lu Lv : ℕ) :
    (2 : ℝ) ^ (Lu + Lv + 2) + 2 * (C₀ * 64 ^ (Lu + 1)) * 2 ^ Lv ≤
      (1 + 2 * C₀) * 64 ^ (Lu + Lv + 2) := by
  have h1 : (2 : ℝ) ^ (Lu + Lv + 2) ≤ 64 ^ (Lu + Lv + 2) :=
    pow_le_sixtyFour_pow (by norm_num) (by norm_num) _
  have h2 : (64 : ℝ) ^ (Lu + 1) * 2 ^ Lv ≤ 64 ^ (Lu + Lv + 2) := by
    calc (64 : ℝ) ^ (Lu + 1) * 2 ^ Lv ≤ 64 ^ (Lu + 1) * 64 ^ Lv := by
          gcongr
          · norm_num
      _ = 64 ^ (Lu + 1 + Lv) := by rw [← pow_add]
      _ ≤ 64 ^ (Lu + Lv + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith [mul_le_mul_of_nonneg_left h2 hC₀]

/-- **Target 2: equal-parity two-`d₁` words inherit the bound of either closed segment.** -/
theorem bounded_twoD1Eq {Q : OpenPath → Prop} {C₀ : ℝ} (hQ : Bounded64 C₀ Q) (hC₀ : 0 ≤ C₀) :
    Bounded64 (1 + 2 * C₀) (TwoD1EqShape Q) := by
  rintro w ⟨u, v, hu, hv, -, rfl, hQuv⟩ F _ _ _ hq
  have hLw : wordComplexity (u ++ [.det (.mask false true)] ++ v ++ [.det (.mask false true)]) =
      wordComplexity u + wordComplexity v + 2 := by
    simp only [wordComplexity_append, wordComplexity_cons, wordComplexity_nil,
      OpenLetter.complexity]
    omega
  have hLm (x : OpenPath) (e : Bool) :
      wordComplexity (x ++ [.det (.mask e false)]) = wordComplexity x + 1 := by
    simp [wordComplexity_append, wordComplexity_cons, wordComplexity_nil, OpenLetter.complexity]
  rw [hLw]
  rcases hQuv with hl | hr
  · have hA := hQ _ hl F hq
    rw [hLm] at hA
    have h := abs_openPathNormTrace_two_d1_of_left hq u v hu hv hA
    simp only [hLw] at h
    refine h.trans (div_sqrt_le_of_le le_rfl ?_)
    exact two_d1_growth hC₀ _ _
  · have hA := hQ _ hr F hq
    rw [hLm] at hA
    have h := abs_openPathNormTrace_two_d1_of_right hq u v hu hv hA
    simp only [hLw] at h
    refine h.trans (div_sqrt_le_of_le le_rfl ?_)
    rw [add_comm (wordComplexity u) (wordComplexity v)]
    exact two_d1_growth hC₀ _ _

/-- A nonidentity permutation at the end of a dilation segment, with or without a mask before
it . -/
def DilationPermShape (w : OpenPath) : Prop :=
  ∃ (u : OpenPath) (π : Equiv.Perm (Fin 3)), (∀ s ∈ u, dilationLetter s) ∧ π ≠ 1 ∧
    ((∃ b c : Bool, w = u ++ [.det (.mask b c), .det (.perm π)]) ∨ w = u ++ [.det (.perm π)])

theorem bounded_dilationPerm : Bounded64 4 DilationPermShape := by
  have key (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1)
      (u : OpenPath) (hu : ∀ s ∈ u, dilationLetter s) (π : Equiv.Perm (Fin 3)) (hπ : π ≠ 1)
      (b c : Bool) :
      |openPathNormTrace F hq (u ++ [.det (.mask b c), .det (.perm π)])| ≤
        4 * 2 ^ wordComplexity u / Real.sqrt (Fintype.card F : ℝ) := by
    have h : |openPathNormTrace F hq (u ++ [.det (.mask b c), .det (.perm π)])| ≤
        2 ^ wordComplexity (u ++ [.det (.mask b c), .det (.perm π)]) /
          Real.sqrt (Fintype.card F : ℝ) :=
      abs_openPathNormTrace_dilation_perm hq u hu b c π hπ
    refine h.trans (div_sqrt_le_of_le le_rfl (le_of_eq ?_))
    simp only [wordComplexity_append, wordComplexity_cons, wordComplexity_nil,
      OpenLetter.complexity, pow_add]
    ring
  rintro w ⟨u, π, hu, hπ, ⟨b, c, rfl⟩ | rfl⟩ F _ _ _ hq
  · refine (key F hq u hu π hπ b c).trans (div_sqrt_le_of_le le_rfl ?_)
    have : (2 : ℝ) ^ wordComplexity u ≤ 64 ^ wordComplexity
        (u ++ [.det (.mask b c), .det (.perm π)]) :=
      (pow_le_sixtyFour_pow (by norm_num) (by norm_num) _).trans
        (pow_le_pow_right₀ (by norm_num) (by simp [wordComplexity_append]))
    linarith
  · have he : openPathNormTrace F hq (u ++ [.det (.perm π)]) =
        openPathNormTrace F hq (u ++ [.det (.mask false false), .det (.perm π)]) := by
      simp only [openPathNormTrace, evalOpenPath_append, evalOpenPath, evalOpenLetter,
        evalDetLetter, Paley.FreeProb.Row5RuleAndCenterClosing.maskMat_false_false,
        Matrix.one_mul]
    rw [he]
    refine (key F hq u hu π hπ false false).trans (div_sqrt_le_of_le le_rfl ?_)
    have : (2 : ℝ) ^ wordComplexity u ≤ 64 ^ wordComplexity (u ++ [.det (.perm π)]) :=
      (pow_le_sixtyFour_pow (by norm_num) (by norm_num) _).trans
        (pow_le_pow_right₀ (by norm_num) (by simp [wordComplexity_append]))
    linarith

/-- Two Mellin letters across a mask-permutation gap with nontrivial total permutation
. -/
def MaskPermMellinShape (w : OpenPath) : Prop :=
  ∃ (a b c d : ℕ) (g : List DetLetter), IsMaskPermList g ∧ gapPerm g ≠ 1 ∧
    w = [.mellin a b] ++ g.map OpenLetter.det ++ [.mellin c d]

private lemma two_mellin_growth (a b c d : ℕ) (L : ℕ)
    (hL : (OpenLetter.mellin a b).complexity + (OpenLetter.mellin c d).complexity ≤ L) :
    (((c : ℝ) + 1) * ((d : ℝ) + 1)) * (((a : ℝ) + 1) * ((b : ℝ) + 1)) ≤ 64 ^ L := by
  calc (((c : ℝ) + 1) * ((d : ℝ) + 1)) * (((a : ℝ) + 1) * ((b : ℝ) + 1))
      ≤ 64 ^ (OpenLetter.mellin c d).complexity * 64 ^ (OpenLetter.mellin a b).complexity :=
        mul_le_mul (mellin_factor_le_sixtyFour c d) (mellin_factor_le_sixtyFour a b)
          (by positivity) (by positivity)
    _ = 64 ^ ((OpenLetter.mellin a b).complexity + (OpenLetter.mellin c d).complexity) := by
        rw [← pow_add, add_comm]
    _ ≤ 64 ^ L := pow_le_pow_right₀ (by norm_num) hL

theorem bounded_maskPermMellin : Bounded64 3 MaskPermMellinShape := by
  rintro w ⟨a, b, c, d, g, hg, hπ, rfl⟩ F _ _ _ hq
  refine (abs_openPathNormTrace_mellin_maskPerm_mellin_le_sqrt hq a b c d g hg hπ).trans
    (div_sqrt_le_of_le le_rfl ?_)
  refine mul_le_mul_of_nonneg_left (two_mellin_growth a b c d _ ?_) (by norm_num)
  simp only [wordComplexity_append, wordComplexity_cons, wordComplexity_nil]
  omega

/-- Two Mellin letters across one mask `d₁` or `d₀ d₁` . -/
def D1MellinShape (w : OpenPath) : Prop :=
  ∃ (a b c d : ℕ) (b₀ : Bool), w = [.mellin a b, .det (.mask b₀ true), .mellin c d]

theorem bounded_d1Mellin : Bounded64 1 D1MellinShape := by
  rintro w ⟨a, b, c, d, b₀, rfl⟩ F _ _ _ hq
  have h := abs_openPathNormTrace_mellin_d1_mellin_le hq a b c d b₀
  have hs0 : 0 < Real.sqrt (Fintype.card F : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hs : Real.sqrt (Fintype.card F : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
    have := sqrt_card_le_card_units hq
    rwa [card_units_real hq] at this
  refine h.trans ((div_le_div_of_nonneg_left (by positivity) hs0 hs).trans
    (div_sqrt_le_of_le le_rfl ?_))
  rw [one_mul]
  refine two_mellin_growth a b c d _ ?_
  simp only [wordComplexity_cons, wordComplexity_nil]
  omega

end Shapes

/-! ## Section 7: the classification and the sharpened Row 5 reduction -/

section Classification

open Paley.FreeProb.Row5FromMellinOnlyOpenWord

/-- The shapes closed with no hypothesis, before cyclic rotation. -/
def ClosedShape (w : OpenPath) : Prop :=
  SingleGapShape ClosedGap w ∨ OneD1Shape w ∨ TwoD1OppShape w ∨
    TwoD1EqShape (SingleGapShape ClosedGap) w ∨ DilationPermShape w ∨ MaskPermMellinShape w ∨
    D1MellinShape w

/-- The shapes closed from `lem:marginal`, before cyclic rotation: single-Mellin words whose
gap has conference labels in `{0, 2}` (every stabilizer gap among them), and equal-parity
two-`d₁` words with one such closed segment. -/
def MarginalShape (w : OpenPath) : Prop :=
  SingleGapShape (fun _ _ nf => EvenLabels nf) w ∨
    TwoD1EqShape (SingleGapShape fun _ _ nf => EvenLabels nf) w

/-- **Bucket 1:** a cyclic rotation has a shape closed with no hypothesis. -/
def IsClosedMellinOnlyPath (w : OpenPath) : Prop := RotClosure ClosedShape w

/-- **Bucket 2 (with `¬ IsClosedMellinOnlyPath`):** a cyclic rotation has a shape closed from
`lem:marginal`. -/
def IsMarginalMellinOnlyPath (w : OpenPath) : Prop := RotClosure MarginalShape w

/-- **Bucket 3, the residual family:** the admissible Mellin-only paths that escape both. -/
def IsResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsMellinOnlyPath w ∧ AdmissibleOpenPath w ∧ ¬ IsClosedMellinOnlyPath w ∧
    ¬ IsMarginalMellinOnlyPath w

theorem bounded_closedShape : ∃ C : ℝ, 0 < C ∧ Bounded64 C ClosedShape := by
  have h₆ := bounded_maskPermMellin.or bounded_d1Mellin (by norm_num) (by norm_num)
  have h₅ := bounded_dilationPerm.or h₆ (by norm_num) (by norm_num)
  have h₄ := (bounded_twoD1Eq bounded_singleClosed (by norm_num)).or h₅ (by norm_num)
    (by norm_num)
  have h₃ := bounded_twoD1Opp.or h₄ (by norm_num) (by norm_num)
  have h₂ := bounded_oneD1.or h₃ (by norm_num) (by norm_num)
  have h₁ := bounded_singleClosed.or h₂ (by norm_num) (by norm_num)
  exact ⟨_, by norm_num, h₁⟩

/-- **Every path of bucket 1 satisfies `thm:open`, with no hypothesis.** -/
theorem openWordCancellationOn_closed : OpenWordCancellationOn IsClosedMellinOnlyPath := by
  obtain ⟨C, hC, h⟩ := bounded_closedShape
  exact h.rot.openWordCancellationOn hC

theorem bounded_marginalShape (hmarg : Mellin.MellinMarginalStmt) :
    ∃ C : ℝ, 0 < C ∧ Bounded64 C MarginalShape := by
  obtain ⟨C, hC, h⟩ := bounded_singleEven_of_marginal hmarg
  exact ⟨_, by positivity, h.or (bounded_twoD1Eq h hC.le) hC.le (by positivity)⟩

/-- **Every path of bucket 2 satisfies `thm:open`, given `lem:marginal`.** -/
theorem openWordCancellationOn_marginal (hmarg : Mellin.MellinMarginalStmt) :
    OpenWordCancellationOn IsMarginalMellinOnlyPath := by
  obtain ⟨C, hC, h⟩ := bounded_marginalShape hmarg
  exact h.rot.openWordCancellationOn hC

/-- **The sharpened reduction: `lem:marginal` and `thm:open` on the residual family give
`thm:open` on every admissible Mellin-only path.** -/
theorem mellinOnlyOpenWordCancellationStmt_of_marginal_and_residual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsResidualMellinOnlyPath) :
    MellinOnlyOpenWordCancellationStmt := by
  have h := openWordCancellationOn_or (openWordCancellationOn_or openWordCancellationOn_closed
    (openWordCancellationOn_marginal hmarg)) hres
  refine (mellinOnlyOpenWordCancellationStmt_iff).mpr (h.mono fun w ⟨hm, ha⟩ => ?_)
  by_cases hc : IsClosedMellinOnlyPath w
  · exact .inl (.inl hc)
  by_cases hg : IsMarginalMellinOnlyPath w
  · exact .inl (.inr hg)
  exact .inr ⟨hm, ha, hc, hg⟩

/-- The single-Mellin part: `lem:marginal` and `thm:open` on the single-Mellin residual paths
give `SingleMellinCancellationStmt`. -/
theorem singleMellinCancellationStmt_of_marginal_and_residual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn fun w => IsResidualMellinOnlyPath w ∧ countMellin w = 1) :
    SingleMellinCancellationStmt := by
  have h := openWordCancellationOn_or (openWordCancellationOn_or openWordCancellationOn_closed
    (openWordCancellationOn_marginal hmarg)) hres
  refine h.mono fun w ⟨hm, ha, h1⟩ => ?_
  by_cases hc : IsClosedMellinOnlyPath w
  · exact .inl (.inl hc)
  by_cases hg : IsMarginalMellinOnlyPath w
  · exact .inl (.inr hg)
  exact .inr ⟨⟨hm, ha, hc, hg⟩, h1⟩

/-- **Row 5 (`c_* < 0.68634297`, beating Hanson–Petridis) from `lem:marginal` and `thm:open`
on the residual Mellin-only paths alone.** -/
theorem paleyCliqueConst_lt_c68634297_of_marginal_and_residual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsResidualMellinOnlyPath) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c68634297_of_mellinOnly_openWord
    (mellinOnlyOpenWordCancellationStmt_of_marginal_and_residual hmarg hres)

/-- **Row 6 (`c_* < 0.68030`)** from the same two inputs and the model edge. -/
theorem paleyCliqueConst_lt_68030_of_marginal_residual_and_modelEdge
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsResidualMellinOnlyPath)
    (hedge : Paley.FreeProb.Row6AmalgArithmeticBridge.Row6ModelEdgeStmt) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_68030_of_mellinOnly_openWord_and_modelEdge
    (mellinOnlyOpenWordCancellationStmt_of_marginal_and_residual hmarg hres) hedge

/-- The three buckets. -/
inductive MellinPathClass
  | closed
  | marginal
  | residual
  deriving DecidableEq

open Classical in
/-- The classifier. It is noncomputable: the buckets quantify over the cyclic rotations and the
splittings of a path, and no decision procedure is supplied. -/
def classifyMellinOnlyPath (w : OpenPath) : MellinPathClass :=
  if IsClosedMellinOnlyPath w then .closed
  else if IsMarginalMellinOnlyPath w then .marginal else .residual

theorem classify_eq_closed_iff (w : OpenPath) :
    classifyMellinOnlyPath w = .closed ↔ IsClosedMellinOnlyPath w := by
  unfold classifyMellinOnlyPath
  split_ifs <;> simp_all

theorem classify_eq_marginal_iff (w : OpenPath) :
    classifyMellinOnlyPath w = .marginal ↔
      ¬ IsClosedMellinOnlyPath w ∧ IsMarginalMellinOnlyPath w := by
  unfold classifyMellinOnlyPath
  split_ifs <;> simp_all

theorem classify_eq_residual_iff {w : OpenPath} (hm : IsMellinOnlyPath w)
    (ha : AdmissibleOpenPath w) :
    classifyMellinOnlyPath w = .residual ↔ IsResidualMellinOnlyPath w := by
  unfold classifyMellinOnlyPath IsResidualMellinOnlyPath
  split_ifs <;> simp_all

end Classification

/-! ## Section 8: examples -/

section Examples

open Paley.FreeProb.Row5FromMellinOnlyOpenWord Paley.FreeProb.Row5DetAndAltOpenPaths

/-- The rotations of a one-letter path are the path itself. -/
theorem rotClosure_singleton {P : OpenPath → Prop} {s : OpenLetter} :
    RotClosure P [s] ↔ P [s] := by
  refine ⟨?_, RotClosure.self⟩
  rintro ⟨x, y, h, hP⟩
  rcases List.append_eq_singleton_iff.mp h.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using hP

theorem detNormalForm_nil : detNormalForm [] = ⟨[], 0, 1⟩ := rfl

/-- `[E_{a,b}]` alone, with `a + b > 0`, has the empty gap. -/
theorem singleGapShape_singleton {G : ℕ → ℕ → DetNormalForm → Prop} {a b : ℕ}
    (hab : 0 < a + b) (h : G a b ⟨[], 0, 1⟩) : SingleGapShape G [.mellin a b] :=
  ⟨[], [], a, b, hab, h, rfl⟩

theorem mellinOnly_admissible_singleton {a b : ℕ} (hab : 0 < a + b) :
    IsMellinOnlyPath [.mellin a b] ∧ AdmissibleOpenPath [.mellin a b] :=
  mellinOnly_admissible_of_isSingleMellinPath
    ⟨[], [], a, b, hab, isDetPath_nil, isDetPath_nil, rfl⟩

private lemma dil_mellin (a b : ℕ) : dilationLetter (.mellin a b) := trivial
private lemma dil_conf : dilationLetter (.det .confStep) := trivial

/-- `[E_{1,0}, d₁, U]`: one `d₁` among dilation letters. -/
theorem example_E10_d1_U :
    IsClosedMellinOnlyPath [.mellin 1 0, .det (.mask false true), .det .confStep] :=
  .self (.inr (.inl ⟨[.mellin 1 0], [.det .confStep], false,
    by simp [dil_mellin], by simp [dil_conf], rfl⟩))

/-- `[E_{1,0}, d₁, U, E_{1,0}]`: one `d₁` among dilation letters, with two Mellin letters. -/
theorem example_E10_d1_U_E10 :
    IsClosedMellinOnlyPath [.mellin 1 0, .det (.mask false true), .det .confStep, .mellin 1 0] :=
  .self (.inr (.inl ⟨[.mellin 1 0], [.det .confStep, .mellin 1 0], false,
    by simp [dil_mellin], by simp [dil_conf, dil_mellin], rfl⟩))

/-- `[E_{2,0}]`: degree two. -/
theorem example_E20 : IsClosedMellinOnlyPath [.mellin 2 0] :=
  .self (.inl (singleGapShape_singleton (by norm_num)
    (.inl ⟨fun _ h => absurd h List.not_mem_nil, .inr (.inr ⟨by norm_num, .inl le_rfl⟩)⟩)))

/-- `[E_{3,0}]`: the pure cubic at zero phase. -/
theorem example_E30 : IsClosedMellinOnlyPath [.mellin 3 0] :=
  .self (.inl (singleGapShape_singleton (by norm_num)
    (.inl ⟨fun _ h => absurd h List.not_mem_nil,
      .inr (.inr ⟨by norm_num, .inr ⟨rfl, rfl, rfl⟩⟩)⟩)))

/-- `[E_{1,0}, R_r, E_{1,0}]`: a mask-permutation gap with nontrivial permutation. -/
theorem example_E10_Rr_E10 :
    IsClosedMellinOnlyPath [.mellin 1 0, .det (.perm permRr), .mellin 1 0] :=
  .self (.inr (.inr (.inr (.inr (.inr (.inl ⟨1, 0, 1, 0, [.perm permRr],
    fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact DetLetter.noConfusion,
    by decide, rfl⟩))))))

/-- `[E_{2,0}, d₁, E_{2,0}, d₁]`: equal parities, closed by Target 2 since the closed segment
`[E_{2,0}, 1]` is a degree-two single-Mellin word. left this case open. -/
theorem example_E20_d1_E20_d1 :
    IsClosedMellinOnlyPath
      [.mellin 2 0, .det (.mask false true), .mellin 2 0, .det (.mask false true)] :=
  .self (.inr (.inr (.inr (.inl ⟨[.mellin 2 0], [.mellin 2 0], by simp [dil_mellin],
    by simp [dil_mellin], rfl, rfl, .inl ⟨[], [.mask false false], 2, 0, by norm_num,
      .inl ⟨fun _ h => absurd h List.not_mem_nil, .inr (.inr ⟨by norm_num, .inl le_rfl⟩)⟩,
      rfl⟩⟩))))

private lemma closedGap_E40_false : ¬ ClosedGap 4 0 ⟨[], 0, 1⟩ := by
  rintro (⟨-, hc⟩ | ⟨-, -, p, w, r, hl, -, -, hne⟩ | ⟨-, hm, -⟩)
  · rcases hc with h | h | ⟨-, h | ⟨h, -⟩⟩
    · exact h rfl
    · exact h rfl
    · norm_num at h
    · norm_num at h
  · have := congrArg List.length hl
    simp only [List.length_nil, List.length_append, List.length_map] at this
    exact hne (List.eq_nil_of_length_eq_zero (by omega))
  · rcases hm with h | h <;> exact absurd h (by decide)

/-- **`[E_{4,0}]` is not closed unconditionally.** None of the closed shapes contains it: it has
no deterministic letter, one Mellin letter, and degree four with trivial gap. -/
theorem not_isClosed_E40 : ¬ IsClosedMellinOnlyPath [.mellin 4 0] := by
  rw [IsClosedMellinOnlyPath, rotClosure_singleton]
  have hdet (l : DetLetter) (x y : OpenPath) :
      [OpenLetter.mellin 4 0] ≠ x ++ [.det l] ++ y := by
    intro h
    have hm : OpenLetter.det l ∈ [OpenLetter.mellin 4 0] := by rw [h]; simp
    simp at hm
  rintro (⟨g₁, g₂, a, b, -, hG, he⟩ | ⟨u, v, b, -, -, he⟩ | ⟨u, v, -, -, -, he⟩ |
    ⟨u, v, -, -, -, he, -⟩ | ⟨u, π, -, -, ⟨b, c, he⟩ | he⟩ | ⟨a, b, c, d, g, -, -, he⟩ |
    ⟨a, b, c, d, b₀, he⟩)
  · have hl := congrArg List.length he
    simp only [List.length_append, List.length_map, List.length_singleton] at hl
    obtain rfl : g₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : g₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [List.map_nil, List.nil_append, List.append_nil, List.cons.injEq,
      OpenLetter.mellin.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    exact closedGap_E40_false hG
  · exact hdet _ u v he
  · exact hdet _ (u ++ [.det (.mask false true)] ++ v) [] (by simpa using he)
  · exact hdet _ (u ++ [.det (.mask false true)] ++ v) [] (by simpa using he)
  · exact hdet _ (u ++ [.det (.mask b c)]) [] (by simpa using he)
  · exact hdet _ u [] (by simpa using he)
  · have hl := congrArg List.length he
    simp at hl
  · simp at he

/-- **`[E_{4,0}]` lies in the stabilizer bucket**, closed from `lem:marginal`. -/
theorem example_E40 :
    IsStabSingleMellinPath [.mellin 4 0] ∧ IsMarginalMellinOnlyPath [.mellin 4 0] ∧
      ¬ IsClosedMellinOnlyPath [.mellin 4 0] ∧ classifyMellinOnlyPath [.mellin 4 0] = .marginal :=
  have hs : IsStabSingleMellinPath [.mellin 4 0] := singleGapShape_singleton (by norm_num)
    ⟨.inl rfl, .inl rfl, fun _ h => absurd h List.not_mem_nil⟩
  have hm : IsMarginalMellinOnlyPath [.mellin 4 0] :=
    .self (.inl (SingleGapShape.mono (fun _ _ _ _ h => evenLabels_of_inStab h) hs))
  ⟨hs, hm, not_isClosed_E40, (classify_eq_marginal_iff _).mpr ⟨not_isClosed_E40, hm⟩⟩

/-- The classifier on the examples. -/
theorem classify_examples :
    classifyMellinOnlyPath [.mellin 1 0, .det (.mask false true), .det .confStep] = .closed ∧
      classifyMellinOnlyPath
        [.mellin 1 0, .det (.mask false true), .det .confStep, .mellin 1 0] = .closed ∧
      classifyMellinOnlyPath [.mellin 2 0] = .closed ∧
      classifyMellinOnlyPath [.mellin 3 0] = .closed ∧
      classifyMellinOnlyPath [.mellin 1 0, .det (.perm permRr), .mellin 1 0] = .closed ∧
      classifyMellinOnlyPath
        [.mellin 2 0, .det (.mask false true), .mellin 2 0, .det (.mask false true)] = .closed ∧
      classifyMellinOnlyPath [.mellin 4 0] = .marginal :=
  ⟨(classify_eq_closed_iff _).mpr example_E10_d1_U,
    (classify_eq_closed_iff _).mpr example_E10_d1_U_E10,
    (classify_eq_closed_iff _).mpr example_E20, (classify_eq_closed_iff _).mpr example_E30,
    (classify_eq_closed_iff _).mpr example_E10_Rr_E10,
    (classify_eq_closed_iff _).mpr example_E20_d1_E20_d1, example_E40.2.2.2⟩

/-- The examples are admissible Mellin-only paths, so the classifier applies to them. -/
theorem examples_admissible :
    (IsMellinOnlyPath [.mellin 2 0] ∧ AdmissibleOpenPath [.mellin 2 0]) ∧
      (IsMellinOnlyPath [.mellin 4 0] ∧ AdmissibleOpenPath [.mellin 4 0]) ∧
      AdmissibleOpenPath [.mellin 1 0, .det (.perm permRr), .mellin 1 0] ∧
      AdmissibleOpenPath [.mellin 1 0, .det (.mask false true), .det .confStep] ∧
      AdmissibleOpenPath
        [.mellin 2 0, .det (.mask false true), .mellin 2 0, .det (.mask false true)] := by
  refine ⟨mellinOnly_admissible_singleton (by norm_num),
    mellinOnly_admissible_singleton (by norm_num),
    admissible_mellin_Rr_mellin (by norm_num) (by norm_num), ?_, ?_⟩
  · exact ⟨⟨.mellin 1 0, List.mem_cons_self, rfl⟩, by simp [AdmissibleFrom]⟩
  · exact ⟨⟨.mellin 2 0, List.mem_cons_self, rfl⟩,
      by simp [AdmissibleFrom, isOutsidePairStabGap_d1]⟩

/-- `[E_{1,0}, d₁, U, E_{1,0}]` is an admissible Mellin-only path: its Mellin-to-Mellin gap
`d₁ U` has normal form `(T₁, d₁, 1)`, outside the pair stabilizer. -/
theorem example_E10_d1_U_E10_admissible :
    IsMellinOnlyPath [.mellin 1 0, .det (.mask false true), .det .confStep, .mellin 1 0] ∧
      AdmissibleOpenPath [.mellin 1 0, .det (.mask false true), .det .confStep, .mellin 1 0] := by
  refine ⟨fun s hs d h => by subst h; simp at hs, ⟨.mellin 1 0, List.mem_cons_self, rfl⟩, ?_⟩
  simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append,
    List.cons_append]
  decide

end Examples

end Paley.Arithmetic.MellinOnlyPathClassification
