/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.QuartetFreeMoments
public import Paley.FreeProb.QuartetWordExpansion
public import Paley.FreeProb.QuartetUnconditionalMellin
public import Paley.FreeProb.Row5FromOpenWordOnly
public import Paley.FreeProb.Row5FromMellinOnlyOpenWord
public import Paley.Arithmetic.MellinOnlyPathClassification
public import Paley.Arithmetic.Toolkit.MellinMultiStep
import Mathlib.Tactic

/-!
# The exact frozen Row 5 conjunction, and mixed-permutation `1`-`U` Mellin words

This module answers code review #35, and Section 6.3. Everything is
unconditional except where a theorem names its hypothesis, and the arithmetic holds over every
finite field with `q ≡ 1 (mod 4)`; nothing uses that `q` is prime.

* Sections 1–3 . The Row 5 endpoints
 `Row5FromMellinOnlyOpenWord.paleyCliqueConst_lt_c68634297_of_mellinOnly_openWord` and
 `MellinOnlyPathClassification.paleyCliqueConst_lt_c68634297_of_marginal_and_residual` concluded
 only `c_* < 0.68634297`. The literal frozen statement
 (`Frozen/Theorems/Bound_c68634297_Quartet.lean`, not imported) is the conjunction
 `c_* ≤ √(4 · 0.35330 / 3) ∧ √(4 · 0.35330 / 3) < 0.68634297`. Starting from
 `QuartetFreeMoments.cliqueBound_c68634297_of_mellin_and_moment_conv`, which proves the
 conjunction, the eight wrappers between it and the Mellin-only endpoint are replayed with the
 conjunction as conclusion: `cleanSignOp` and word convergence, the uncompressed sine-corner
 centering transfer, the symmetric amalgamated model, the concrete `Row5AmalgAlg` elimination,
 the finite-field realization, the pure finite-field marginals and the Mellin-only lift
 (`cliqueBound_c68634297_of_mellinOnly_openWord`). The proofs are the original ones with the
 last step changed. `frozen_decimal_iff` converts to the decimal literals `0.35330`,
 `0.68634297`.
* Section 5. `Tr(C_h M) = ∑_t h(t) ∑_x M(t x, x)` (`trace_convMat_mul_eq`). So if every
 diagonal sum `∑_x M(t x, x)` of a gap `M` is at most `B`, then with `∑ |h| ≤ √(q-1) ‖C_h‖`
 the normalized trace of `E_{a,b} M` is at most `B (a+1)(b+1) / √(q-1)`
 (`abs_openPathNormTrace_mellin_cons_le`), and by cyclicity the same holds for
 `E_{a,b} M E_{c,d}` with `(a+1)(b+1)(c+1)(d+1)`, since `E_{c,d} E_{a,b}` is again a
 convolution (`abs_openPathNormTrace_mellin_gap_mellin_le`).
* Section 4 also has the character sums. `∑_{x ∈ K} χ((a x + b)(c x + d))` has absolute value at
 most `1` when `a ≠ 0` and `a d - b c ≠ 0` (`abs_sum_quadraticChar_linear_mul_le`, from
 `∑_u χ(u (u - r)) = -1`), so a torus sum equal to `ε χ((a x + b)(c x + d))` off `x = 1` and
 zero at `x = 1` is at most `3 |ε|` (`abs_sum_units_le_three`). No Weil bound is used.
* Sections 6–8 (Section 6.3). For the gaps `[m₁, U, m₂, R_π]` (`gapPath`), the
 diagonal entries are `M(t x, x) = q^{-1/2} m₁(t x) χ(t x - π x) m₂(π x)`. A Python survey of
 all `4 · 4 · 6 = 96` triples `(m₁, m₂, π)` over `p = 13, 29, 37, 53, 61` finds `26` with
 `max_t |∑_x …| ≤ 3` for every `p`, `8` more that are bounded except at one degenerate `t`, `2`
 (`(1, d₀, 1)` and `(d₀, 1, 1)`) whose diagonal sums vanish at `t = 1` and have raw magnitude
 `q - 1` for every `t ≠ 1`, and `60` whose maxima grow like `√q`. Of the `26`, the `10` with
 `π ≠ 1` and `m₁ ∈ {1, d₀}` are
 literal `DilationPermShape` words, and the `12` with `π = 1` are dilation words already in
 the buckets of `MellinOnlyPathClassification` (`OneD1Shape`, `OddRunGap`, or the stabilizer
 gaps `U` and `d₀ U d₀`, whose diagonal sums vanish identically); the `8` degenerate ones all
 have `m₁ ∈ {1, d₀}` as well. The four new ones,
 with `m₁ ∈ {d₁, d₀ d₁}` and `π ∈ {R_r, R_x}` (`R_x = R_j R_r R_j : x ↦ x / (x - 1)`), and the
 two `π = 1` gaps `[d₁, U, d₀ d₁]`, `[d₀ d₁, U, d₁]` (new in their two-Mellin form) are
 proved here to have every diagonal sum at most `3 / √q`:
 `[d₁, U, R_r]` and `[d₁, U, 1, R_r]` are two literal paths with the same operator, giving
 `χ((1 - t x)((t + 1) x - 1))`;
 `[d₀ d₁, U, d₁, R_r]` gives `χ(t)` times the same; `[d₁, U, d₀, R_x]` gives
 `χ((1 - t x)(t x - t - 1))`; `[d₀ d₁, U, d₁, R_x]` gives `χ(t)` times that (using
 `χ(-1) = 1`); and the two `π = 1` gaps give `χ(t - 1)` or `χ(t (t - 1))` times
 `χ((1 - t x)(1 - x))`, which also vanish at `t = 1`. These seven literal paths (six distinct
 templates) form `collapsingGaps`.
* Section 9. **'s estimate** `|τ(E_{a,b} d₁ U R_r)| ≤ 3 (a+1)(b+1) / √(q (q-1))`
 for all `a, b` (`abs_openPathNormTrace_mellin_d1_conf_swap01_le`), its two-Mellin form, and
 the same bounds for every collapsing gap (`abs_openPathNormTrace_mellin_collapsing_le`,
 `abs_openPathNormTrace_mellin_collapsing_mellin_le`).
* Section 10 . `CollapseShape`: `E_{a,b} g` or `E_{a,b} g E_{c,d}` with `g`
 collapsing, closed unconditionally under every rotation (`openWordCancellationOn_collapse`).
 The sharpened residual family `IsStrictResidualMellinOnlyPath` is the old residual family minus
 the collapse paths, split into `IsStrictResidualSingleMellinPath` (one insertion) and
 `IsStrictResidualMultiMellinPath` (two or more), and `thm:open` on it gives `thm:open` on the
 old residual family (`openWordCancellationOn_residual_of_strict`).
* Section 11. Witnesses, proved in Lean. `[E_{1,0}, d₁, U, R_r]` lies in the old residual family
 (`isResidual_witnessPath`: admissible, Mellin-only, and in no closed or marginal shape under
 any of its four rotations), so that family was nonempty; it is now closed
 (`not_isStrictResidual_witnessPath`). `[E_{1,0}, d₁, U, R_j]` is still strictly residual with
 one insertion (`isStrictResidualSingle_openSinglePath`), and `[E_{1,0}, d₁, U, R_j, E_{1,0}]`
 with two (`isStrictResidualMulti_openMultiPath`); the triple `(d₁, 1, R_j)` is among the `60`
 whose diagonal sums grow numerically.
* Section 12. The literal frozen conjunction from `lem:marginal` and `thm:open` on the old
 residual family (`cliqueBound_c68634297_of_marginal_and_residual`) and on the sharpened one
 (`cliqueBound_c68634297_of_marginal_and_strictResidual`), with decimal forms.

What this module does not do.
* It does not seal the frozen anchor: the endpoints still assume `lem:marginal` and `thm:open`
 on the (strict) residual family.
* Only the literal gaps in `collapsingGaps` are closed. Arbitrary mask lists `h₁ U h₂ R_π` were
 checked numerically (each `hᵢ` of length at most `2`, `p ≤ 53`: they collapse exactly when the
 Klein products do), but are not formalized: a product of masks equals the mask of the Klein
 product only off the punctures, so the identity is not exact on the torus.
* The `8` triples bounded except at one degenerate `t` are not formalized; their single-Mellin
 words are already `DilationPermShape`, and the degenerate `t` would need the entry bound
 `|h(t)| ≤ ‖C_h‖` in the two-Mellin form.
* The survey is numerical evidence, not a proof that the other `60` triples need Weil. The
 survey script and its output are kept outside the repository with the wave's scratch notes.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5ExactFrozen

open MeasureTheory Filter Set
open Paley.FreeProb Paley.FreeProb.QuartetWordExpansion

/-! ## Section 1: the frozen Row 5 conjunction through the moment and word wrappers -/

section MomentWord

/-- The radical inequality of the frozen Row 5 statement, by itself. -/
theorem sqrt_frozen_lt : Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The decimal literals of the review agree with the rational literals of the frozen anchor. -/
theorem frozen_decimal_iff :
    (paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297) ↔
    (paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ)) := by
  have h1 : (0.35330 : ℝ) = 35330 / 100000 := by norm_num
  have h2 : (0.68634297 : ℝ) = 68634297 / 100000000 := by norm_num
  rw [h1, h2]

/-- The frozen conjunction from `cleanSignOp` moment convergence (the conjunctive form of
`QuartetWordExpansion.paleyCliqueConst_lt_c68634297_of_cleanSignOp_conv`). -/
theorem cliqueBound_c68634297_of_mellin_and_cleanSignOp_conv
    (hmellin : Quartet.MellinUniformBound)
    (hconv : ∀ K' : ℝ, 0 < K' → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          |6 * (((cleanSignOp (ZMod p) (Quartet.qParamB : ℝ)) ^ j).trace /
              (Spectral.localSet (ZMod p)).card) - QuartetFreeMoments.quartetFreeMoment j| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  QuartetFreeMoments.cliqueBound_c68634297_of_mellin_and_moment_conv hmellin
    (signOp_conv_of_cleanSignOp_conv hmellin (Quartet.qParamB : ℝ) hconv)

/-- The frozen conjunction from word-level convergence, with `MellinUniformBound` discharged
(the conjunctive form of `QuartetUnconditionalMellin.paleyCliqueConst_lt_c68634297_of_word_conv`).
-/
theorem cliqueBound_c68634297_of_word_conv
    (W : ∀ j : ℕ, (Fin j → Bool) → ℝ)
    (hsum : ∀ j : ℕ, 1 ≤ j →
      ∑ w : Fin j → Bool, W j w = QuartetFreeMoments.quartetFreeMoment j)
    (hword : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          ∀ w : Fin j → Bool,
            |6 * ((wordProd (cleanQuartetA (ZMod p) (Quartet.qParamB : ℝ))
                (cleanQuartetB (ZMod p) (Quartet.qParamB : ℝ)) (List.ofFn w)).trace /
                (Spectral.localSet (ZMod p)).card) - W j w| ≤
              (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_mellin_and_cleanSignOp_conv
    Arithmetic.MellinBound.mellinUniformBound_unconditional
    (cleanSignOp_conv_of_word_conv (Quartet.qParamB : ℝ) W hsum hword)

end MomentWord

/-! ## Section 2: the frozen conjunction through the sine-corner centering transfer -/

section Centering

open Paley.FreeProb.AmalgamatedCentering Paley.FreeProb.Row5SineSpaceModel
open scoped Matrix RealInnerProductSpace Topology

local notation "B" => ContinuousMap Paley.FreeProb.Base ℝ
local notation "β₆" => (Quartet.qParamBeta : ℝ)

/-- Conjunctive form of
`Row5SineSpaceModel.paleyCliqueConst_lt_c68634297_of_uncompressed_scaled_centering`: the same
hypotheses give the literal frozen Row 5 conjunction. The proof is the original one, ending in
`cliqueBound_c68634297_of_word_conv`. -/
theorem cliqueBound_c68634297_of_uncompressed_scaled_centering
    (S : SymbolicAmalgSystem) (gA gP : S.Gen .det) (gY : S.Gen .mel)
    (cA cY : ℝ) (hcA : |cA| ≤ 1) (hcY : |cY| ≤ 1)
    {Amod : Type*} [Ring Amod] [Algebra ℝ Amod]
    (Rmod : Realization S Amod) (τmod : Amod →ₗ[ℝ] ℝ)
    (htrmod : ∀ x y, τmod (x * y) = τmod (y * x))
    (hmod_PP : Rmod.evalG .det gP * Rmod.evalG .det gP = Rmod.evalG .det gP)
    (hmod_PA : Rmod.evalG .det gP * Rmod.evalG .det gA = Rmod.evalG .det gA)
    (hmod_AP : Rmod.evalG .det gA * Rmod.evalG .det gP = Rmod.evalG .det gA)
    (hmod_single : ∀ (s : Side) (g : S.Gen s), τmod (evalCentered Rmod s g) = 0)
    (hmod_free : ∀ u : List (Sigma S.Gen), IsCyclicallyAlternating u →
      τmod (evalCenteredWord Rmod u) = 0)
    (hmod_moments : ∀ j : ℕ, 1 ≤ j →
      6 * τmod ((cA • Rmod.evalG .det gA +
          Rmod.evalG .det gP * (cY • Rmod.evalG .mel gY) * Rmod.evalG .det gP) ^ j) =
        QuartetFreeMoments.quartetFreeMoment j)
    (Rp : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      Realization S (PrimeSineCorner p hp))
    (hRp_A : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      cA • (Rp p hp hp13).evalG .det gA = primeSineCornerCleanA p hp (Quartet.qParamB : ℝ))
    (hRp_P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gP = primeSineCornerSignProj p hp)
    (hRp_PA : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gP * (Rp p hp hp13).evalG .det gA = (Rp p hp hp13).evalG .det gA)
    (hRp_AP : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gA * (Rp p hp hp13).evalG .det gP = (Rp p hp hp13).evalG .det gA)
    (hRp_Y : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      cY • (Rp p hp hp13).evalG .mel gY = primeSineCornerMellinY p hp (Quartet.qParamB : ℝ))
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Lmax := 2 * j + 1
          let Dmax := Lmax * max (S.degG .det gA) (max (S.degG .det gP) (S.degG .mel gY))
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : S.Base, S.degB b ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalB b) - τmod (Rmod.evalB b)| ≤ err) ∧
          (∀ (s : Side) (g : S.Gen s), S.degG s g ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalG s g) - τmod (Rmod.evalG s g)| ≤ err) ∧
          (∀ u : List (Sigma S.Gen),
            IsCyclicallyAlternating u → u.length ≤ Lmax → totalDeg S u ≤ Dmax →
            |sineCornerTrace p hp (evalCenteredWord (Rp p hp hp13) u)| ≤ err)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  let coeff : ∀ j : ℕ, (Fin j → Bool) → ℝ :=
    fun _ w => cA ^ countFalse (List.ofFn w) * cY ^ countTrue (List.ofFn w)
  let W : ∀ j : ℕ, (Fin j → Bool) → ℝ :=
    fun j w => 6 * (coeff j w *
      τmod (evalRaw Rmod (uncompressedQuartetWord gA gP gY (List.ofFn w))))
  have hsum : ∀ j : ℕ, 1 ≤ j →
      ∑ w : Fin j → Bool, W j w = QuartetFreeMoments.quartetFreeMoment j := by
    intro j hj
    rw [← hmod_moments j hj, QuartetWordExpansion.add_pow_eq_sum_words, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [W, coeff]
    rw [← evalRaw_uncompressedQuartetWord_scaled Rmod gA gP gY cA cY hmod_PP hmod_PA hmod_AP,
      map_smul, smul_eq_mul]
  refine cliqueBound_c68634297_of_word_conv W hsum ?_
  intro K' hK'
  obtain ⟨C₀, hC₀, A₀, _, N, hN⟩ := hmarg_alt K' hK'
  let A : ℝ := max A₀ 1
  let C : ℝ := C₀ + 9
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos (le_max_right A₀ 1)
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, hC_pos, A, hA_pos, max N 13, fun p _ hpN hp4 j hj hlog w => ?_⟩
  have hpN' : N ≤ p := le_trans (le_max_left N 13) hpN
  have hp13 : 13 ≤ p := le_trans (le_max_right N 13) hpN
  obtain ⟨hbase, hgen, halt⟩ := hN p hpN' hp4 hp13 j hj hlog
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  let u := uncompressedQuartetWord gA gP gY (List.ofFn w)
  have hlen_u : u.length ≤ 2 * j + 1 := by
    simpa only [List.length_ofFn] using uncompressedQuartetWord_length_le gA gP gY (List.ofFn w)
  have hdeg_u : totalDeg S u ≤
      (2 * j + 1) * max (S.degG .det gA) (max (S.degG .det gP) (S.degG .mel gY)) := by
    simpa only [List.length_ofFn] using uncompressedQuartetWord_totalDeg_le gA gP gY (List.ofFn w)
  have herr_nn : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀) := by
    positivity
  have hcmp := abs_trace_sub_model_le_of_marginal_and_alt
    (Rp p hp4 hp13) (sineCornerTrace p hp4) (sineCornerTrace_tracial p hp4)
    Rmod τmod htrmod hmod_single hmod_free u herr_nn herr_nn
    (fun b hb => hbase b (hb.trans hdeg_u))
    (fun s g hg => hgen s g (hg.trans hdeg_u))
    (fun v hv hlv hdv => halt v hv (hlv.trans hlen_u) (hdv.trans hdeg_u))
  have hRp_PP : (Rp p hp4 hp13).evalG .det gP * (Rp p hp4 hp13).evalG .det gP =
      (Rp p hp4 hp13).evalG .det gP := by
    rw [hRp_P p hp4 hp13]
    exact sineCornerSignProj_mul_self hq
  have hval_p : 6 * (coeff j w * sineCornerTrace p hp4 (evalRaw (Rp p hp4 hp13) u)) =
      finiteSignTrace p (QuartetWordExpansion.wordProd
        (QuartetWordExpansion.cleanQuartetA (ZMod p) (Quartet.qParamB : ℝ))
        (QuartetWordExpansion.cleanQuartetB (ZMod p) (Quartet.qParamB : ℝ)) (List.ofFn w)) := by
    dsimp only [u, coeff]
    rw [← smul_eq_mul (cA ^ countFalse (List.ofFn w) * cY ^ countTrue (List.ofFn w)),
      ← map_smul (sineCornerTrace p hp4),
      evalRaw_uncompressedQuartetWord_scaled (Rp p hp4 hp13) gA gP gY cA cY
        hRp_PP (hRp_PA p hp4 hp13) (hRp_AP p hp4 hp13),
      hRp_A p hp4 hp13, hRp_P p hp4 hp13, hRp_Y p hp4 hp13]
    exact six_mul_sineCornerTrace_wordProd p hp4 (Quartet.qParamB : ℝ) hj w
  have hcoeff_le : |coeff j w| ≤ 1 := by
    dsimp only [coeff]
    rw [abs_mul, abs_pow, abs_pow]
    calc |cA| ^ countFalse (List.ofFn w) * |cY| ^ countTrue (List.ofFn w)
        ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg cA) hcA)
          (pow_le_one₀ (abs_nonneg cY) hcY) (pow_nonneg (abs_nonneg cY) _) zero_le_one
      _ = 1 := mul_one 1
  have hscaled :
      |finiteSignTrace p (QuartetWordExpansion.wordProd
          (QuartetWordExpansion.cleanQuartetA (ZMod p) (Quartet.qParamB : ℝ))
          (QuartetWordExpansion.cleanQuartetB (ZMod p) (Quartet.qParamB : ℝ)) (List.ofFn w)) -
        W j w| ≤
        6 * (3 * (10 : ℝ) ^ u.length *
          (((p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)) +
            ((p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)))) := by
    rw [← hval_p]
    dsimp only [W]
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h1 := mul_le_mul hcoeff_le hcmp (abs_nonneg _) zero_le_one
    rw [one_mul] at h1
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  change |finiteSignTrace p (QuartetWordExpansion.wordProd
      (QuartetWordExpansion.cleanQuartetA (ZMod p) (Quartet.qParamB : ℝ))
      (QuartetWordExpansion.cleanQuartetB (ZMod p) (Quartet.qParamB : ℝ)) (List.ofFn w)) -
      W j w| ≤ _
  refine hscaled.trans ?_
  have hpow10 : (10 : ℝ) ^ u.length ≤ (10 : ℝ) ^ (2 * j + 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hlen_u
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h360 : (360 : ℝ) ≤ Real.exp 9 := by
    have h9 : (2 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) h2e 9
    have hexp9 : (Real.exp 1) ^ 9 = Real.exp 9 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [hexp9] at h9
    norm_num at h9
    linarith
  have h100 : (100 : ℝ) ≤ Real.exp 7 := by
    have h7 : (2 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h2e 7
    have hexp7 : (Real.exp 1) ^ 7 = Real.exp 7 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [hexp7] at h7
    norm_num at h7
    linarith
  have h100pow : (100 : ℝ) ^ j ≤ Real.exp (7 * (j : ℝ)) := by
    have h1 : (100 : ℝ) ^ j ≤ (Real.exp 7) ^ j := pow_le_pow_left₀ (by norm_num) h100 j
    have h2 : (Real.exp 7) ^ j = Real.exp (7 * (j : ℝ)) := by
      rw [← Real.exp_natCast_mul, mul_comm]
    exact h1.trans_eq h2
  have hcoef : 36 * (10 : ℝ) ^ u.length ≤ Real.exp (9 * (1 + (j : ℝ))) := by
    have h1 : 36 * (10 : ℝ) ^ u.length ≤ 360 * (100 : ℝ) ^ j := by
      calc 36 * (10 : ℝ) ^ u.length
          ≤ 36 * (10 : ℝ) ^ (2 * j + 1) := mul_le_mul_of_nonneg_left hpow10 (by norm_num)
        _ = 360 * (100 : ℝ) ^ j := by
            rw [pow_succ, pow_mul, show (10 : ℝ) ^ 2 = 100 by norm_num]
            ring
    calc 36 * (10 : ℝ) ^ u.length
        ≤ 360 * (100 : ℝ) ^ j := h1
      _ ≤ Real.exp 9 * Real.exp (7 * (j : ℝ)) :=
          mul_le_mul h360 h100pow (by positivity) (Real.exp_pos _).le
      _ = Real.exp (9 + 7 * (j : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (9 * (1 + (j : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          linarith [Nat.cast_nonneg (α := ℝ) j]
  have hj1_ge : (1 : ℝ) ≤ 1 + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpow_A0 : (1 + (j : ℝ)) ^ A₀ ≤ (1 + (j : ℝ)) ^ A :=
    Real.rpow_le_rpow_of_exponent_le hj1_ge (le_max_left A₀ 1)
  have hpow_1 : 1 + (j : ℝ) ≤ (1 + (j : ℝ)) ^ A := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hj1_ge (le_max_right A₀ 1)
  have hcomb : 6 * (3 * (10 : ℝ) ^ u.length *
        (((p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)) +
          ((p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)))) =
      (p : ℝ) ^ (-(1 / 2 : ℝ)) *
        (36 * (10 : ℝ) ^ u.length * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)) := by
    ring
  rw [hcomb]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  calc 36 * (10 : ℝ) ^ u.length * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
      ≤ Real.exp (9 * (1 + (j : ℝ))) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀) :=
        mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    _ = Real.exp (9 * (1 + (j : ℝ)) + C₀ * (1 + (j : ℝ)) ^ A₀) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (C * (1 + (j : ℝ)) ^ A) := by
        refine Real.exp_le_exp.mpr ?_
        dsimp only [C]
        nlinarith

/-- Conjunctive form of
`Row5SineSpaceModel.paleyCliqueConst_lt_c68634297_of_symAmalgModel_scaled_basis`. -/
theorem cliqueBound_c68634297_of_symAmalgModel_scaled_basis
    {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]
    (L : quartetSymModel.dom →ₐ[ℝ] M) (hL : Continuous L)
    (C : M →L[ℝ] quartetSymModel.dom) (Sfree : Subalgebra ℝ M)
    (Y : M) (hY : Y ∈ Sfree) (hSfree : IsClosed (Sfree : Set M))
    (hbase_free : ∀ b, L (baseEmbed quartetSymModel b) ∈ Sfree)
    (hfix : ∀ a, C (L a) = a)
    (hbimod : ∀ a z b, C (L a * z * L b) = a * C z * b)
    (hfree_red : ∀ z, Paley.FreeProb.ReducedWord L C quartetSymModel.E Sfree z → C z = 0)
    (hcenter : ∀ g : B,
      ‖g‖ < Quartet.semicircleCauchy β₆ (2 * β₆ + 1) →
      quartetSymModel.E (C (centeredResolvent
        (Y - L (baseEmbed quartetSymModel (baseRTransform (avgCumulant β₆) g)))
        (L (baseEmbed quartetSymModel g)))) = 0)
    (htrM : ∀ x y : M,
      quartetTau (quartetSymModel.E (C (x * y))) =
        quartetTau (quartetSymModel.E (C (y * x))))
    (S : SymbolicAmalgSystem) (gPT2P gP : S.Gen .det) (gPhi10 : S.Gen .mel)
    (Rmod : Realization S M)
    (hRmod_PT2P : Rmod.evalG .det gPT2P = L quartetSymPT2P)
    (hRmod_P : Rmod.evalG .det gP = L quartetSymModel.projection)
    (hRmod_Phi10 : row5ScaleY (Quartet.qParamB : ℝ) • Rmod.evalG .mel gPhi10 = Y)
    (hmod_single : ∀ (s : Side) (g : S.Gen s),
      quartetTau (quartetSymModel.E (C (evalCentered Rmod s g))) = 0)
    (hmod_free : ∀ u : List (Sigma S.Gen), IsCyclicallyAlternating u →
      quartetTau (quartetSymModel.E (C (evalCenteredWord Rmod u))) = 0)
    (Rp : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      Realization S (PrimeSineCorner p hp))
    (hRp_PT2P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gPT2P = primeSineCornerPT2P p hp)
    (hRp_P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gP = primeSineCornerSignProj p hp)
    (hRp_Phi10 : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .mel gPhi10 = primeSineCornerPhi10 p hp)
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Lmax := 2 * j + 1
          let Dmax :=
            Lmax * max (S.degG .det gPT2P) (max (S.degG .det gP) (S.degG .mel gPhi10))
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : S.Base, S.degB b ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalB b) -
              quartetTau (quartetSymModel.E (C (Rmod.evalB b)))| ≤ err) ∧
          (∀ (s : Side) (g : S.Gen s), S.degG s g ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalG s g) -
              quartetTau (quartetSymModel.E (C (Rmod.evalG s g)))| ≤ err) ∧
          (∀ u : List (Sigma S.Gen),
            IsCyclicallyAlternating u → u.length ≤ Lmax → totalDeg S u ≤ Dmax →
            |sineCornerTrace p hp (evalCenteredWord (Rp p hp hp13) u)| ≤ err)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  let τmod : M →ₗ[ℝ] ℝ := ((quartetTau.comp quartetSymModel.E).comp C).toLinearMap
  have hmod_PP : Rmod.evalG .det gP * Rmod.evalG .det gP = Rmod.evalG .det gP := by
    rw [hRmod_P, ← map_mul]
    exact congrArg L (Subtype.ext quartetSymModel.proj)
  have hmod_PA : Rmod.evalG .det gP * Rmod.evalG .det gPT2P = Rmod.evalG .det gPT2P := by
    rw [hRmod_P, hRmod_PT2P, ← map_mul]
    exact congrArg L quartetSymPT2P_left
  have hmod_AP : Rmod.evalG .det gPT2P * Rmod.evalG .det gP = Rmod.evalG .det gPT2P := by
    rw [hRmod_PT2P, hRmod_P, ← map_mul]
    exact congrArg L quartetSymPT2P_right
  refine cliqueBound_c68634297_of_uncompressed_scaled_centering S gPT2P gP gPhi10
    (row5ScaleA (Quartet.qParamB : ℝ)) (row5ScaleY (Quartet.qParamB : ℝ))
    abs_row5ScaleA_qParamB_le_one abs_row5ScaleY_qParamB_le_one
    Rmod τmod htrM hmod_PP hmod_PA hmod_AP hmod_single hmod_free (fun j hj => ?_)
    Rp
    (fun p _ hp hp13 => by
      rw [hRp_PT2P p hp hp13]
      exact row5ScaleA_smul_sineCornerPT2P (by simpa [ZMod.card] using hp) (Quartet.qParamB : ℝ))
    hRp_P
    (fun p _ hp hp13 => by
      rw [hRp_P p hp hp13, hRp_PT2P p hp hp13]
      exact sineCornerSignProj_mul_PT2P (by simpa [ZMod.card] using hp))
    (fun p _ hp hp13 => by
      rw [hRp_PT2P p hp hp13, hRp_P p hp hp13]
      exact sineCornerPT2P_mul_signProj (by simpa [ZMod.card] using hp))
    (fun p _ hp hp13 => by
      rw [hRp_Phi10 p hp hp13]
      exact row5ScaleY_smul_sineCornerPhi10 (by simpa [ZMod.card] using hp) (Quartet.qParamB : ℝ))
    hmarg_alt
  change 6 * quartetTau (quartetSymModel.E (C ((row5ScaleA (Quartet.qParamB : ℝ) •
      Rmod.evalG .det gPT2P +
      Rmod.evalG .det gP * (row5ScaleY (Quartet.qParamB : ℝ) • Rmod.evalG .mel gPhi10) *
        Rmod.evalG .det gP) ^ j))) = _
  have hL_smul : row5ScaleA (Quartet.qParamB : ℝ) • L quartetSymPT2P =
      L (row5ScaleA (Quartet.qParamB : ℝ) • quartetSymPT2P) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul L, L.commutes]
  rw [hRmod_PT2P, hL_smul, row5ScaleA_smul_quartetSymPT2P, hRmod_P, hRmod_Phi10]
  exact quartetFreeMoment_eq_symAmalgModel_trace L hL C Sfree Y hY hSfree hbase_free hfix hbimod
    hfree_red hcenter j hj

end Centering

/-! ## Section 3: the frozen conjunction through the realization and Mellin-only wrappers -/

section Realization

open Paley Paley.Arithmetic.AppendixAAdmissible
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics Paley.FreeProb.Row5DetRuleAndCenterComplete
open Paley.Tree Paley.Tree.Realization Paley.FreeProb.Row5SineSpaceModel
open Paley.FreeProb.AmalgamatedCentering Paley.FreeProb.Row5SineDiagonalization
open Paley.FreeProb.Row5FiniteFieldChart Paley.FreeProb.Row5TrueSymbolicBridge
open Paley.FreeProb.Row5DetAndAltOpenPaths Paley.FreeProb.Row5CenteringAndRule
open Paley.FreeProb.Row5AmalgFreeProduct Paley.FreeProb.Row5ModelRealization
open Paley.FreeProb.Row5FromOpenWordOnly Paley.FreeProb.Row5FromMellinOnlyOpenWord

set_option maxHeartbeats 1000000 in -- unifies the subalgebra instances on `Row5AmalgAlg`
/-- Conjunctive form of
`Row5AmalgFreeProduct.paleyCliqueConst_lt_c68634297_of_finite_sineCorner_scaled_centering`, on
the concrete tracial amalgamated free product `Row5AmalgAlg`. -/
theorem cliqueBound_c68634297_of_finite_sineCorner_scaled_centering
    (S : SymbolicAmalgSystem) (gPT2P gP : S.Gen .det) (gPhi10 : S.Gen .mel)
    (Rmod : Realization S Row5AmalgAlg)
    (hRmod_PT2P : Rmod.evalG .det gPT2P = row5AmalgL quartetSymPT2P)
    (hRmod_P : Rmod.evalG .det gP = row5AmalgL quartetSymModel.projection)
    (hRmod_Phi10 : Rmod.evalG .mel gPhi10 = row5AmalgPhi10)
    (hmod_single : ∀ (s : Side) (g : S.Gen s),
      quartetTau (quartetSymModel.E (row5AmalgC (evalCentered Rmod s g))) = 0)
    (hmod_free : ∀ u : List (Sigma S.Gen), IsCyclicallyAlternating u →
      quartetTau (quartetSymModel.E (row5AmalgC (evalCenteredWord Rmod u))) = 0)
    (Rp : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      Realization S (PrimeSineCorner p hp))
    (hRp_PT2P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gPT2P = primeSineCornerPT2P p hp)
    (hRp_P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det gP = primeSineCornerSignProj p hp)
    (hRp_Phi10 : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .mel gPhi10 = primeSineCornerPhi10 p hp)
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Lmax := 2 * j + 1
          let Dmax :=
            Lmax * max (S.degG .det gPT2P) (max (S.degG .det gP) (S.degG .mel gPhi10))
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : S.Base, S.degB b ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalB b) -
              quartetTau (quartetSymModel.E (row5AmalgC (Rmod.evalB b)))| ≤ err) ∧
          (∀ (s : Side) (g : S.Gen s), S.degG s g ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalG s g) -
              quartetTau (quartetSymModel.E (row5AmalgC (Rmod.evalG s g)))| ≤ err) ∧
          (∀ u : List (Sigma S.Gen),
            IsCyclicallyAlternating u → u.length ≤ Lmax → totalDeg S u ≤ Dmax →
            |sineCornerTrace p hp (evalCenteredWord (Rp p hp hp13) u)| ≤ err)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_symAmalgModel_scaled_basis
    row5AmalgL continuous_row5AmalgL row5AmalgC row5AmalgSfree row5AmalgY
    row5AmalgY_mem_Sfree row5AmalgSfree_closed row5AmalgL_baseEmbed_mem_Sfree
    row5AmalgC_L row5AmalgC_bimod row5AmalgC_reducedWord row5Amalg_center row5Amalg_tracial
    S gPT2P gP gPhi10 Rmod hRmod_PT2P hRmod_P
    (by rw [hRmod_Phi10]; exact row5ScaleY_smul_row5AmalgPhi10)
    hmod_single hmod_free Rp hRp_PT2P hRp_P hRp_Phi10 hmarg_alt

/-- Conjunctive form of
`Row5ModelRealization.paleyCliqueConst_lt_c68634297_of_finiteField_realization`. -/
theorem cliqueBound_c68634297_of_finiteField_realization
    (Rp : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      Realization row5TrueSymbolicSystem (PrimeSineCorner p hp))
    (hRp_PT2P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det detWordPT2P = primeSineCornerPT2P p hp)
    (hRp_P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det detWordP = primeSineCornerSignProj p hp)
    (hRp_Phi10 : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .mel melWordPhi10 = primeSineCornerPhi10 p hp)
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Lmax := 2 * j + 1
          let Dmax := Lmax * max (row5TrueSymbolicSystem.degG .det detWordPT2P)
            (max (row5TrueSymbolicSystem.degG .det detWordP)
              (row5TrueSymbolicSystem.degG .mel melWordPhi10))
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : row5TrueSymbolicSystem.Base, row5TrueSymbolicSystem.degB b ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalB b) -
              quartetTau (quartetSymModel.E
                (row5AmalgC (row5AmalgTrueRealization.evalB b)))| ≤ err) ∧
          (∀ (s : Side) (g : row5TrueSymbolicSystem.Gen s),
            row5TrueSymbolicSystem.degG s g ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalG s g) -
              quartetTau (quartetSymModel.E
                (row5AmalgC (row5AmalgTrueRealization.evalG s g)))| ≤ err) ∧
          (∀ u : List (Sigma row5TrueSymbolicSystem.Gen),
            IsCyclicallyAlternating u → u.length ≤ Lmax →
              totalDeg row5TrueSymbolicSystem u ≤ Dmax →
            |sineCornerTrace p hp (evalCenteredWord (Rp p hp hp13) u)| ≤ err)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_finite_sineCorner_scaled_centering
    row5TrueSymbolicSystem detWordPT2P detWordP melWordPhi10 row5AmalgTrueRealization
    row5AmalgTrueRealization_PT2P row5AmalgTrueRealization_P row5AmalgTrueRealization_Phi10
    row5Amalg_hmod_single row5Amalg_hmod_free Rp hRp_PT2P hRp_P hRp_Phi10 hmarg_alt

/-- Conjunctive form of
`Row5ModelRealization.paleyCliqueConst_lt_c68634297_of_pure_finiteField_marginals`: only the
finite-field realization and the finite-field marginal and alternating-word bounds remain. -/
theorem cliqueBound_c68634297_of_pure_finiteField_marginals
    (Rp : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      Realization row5TrueSymbolicSystem (PrimeSineCorner p hp))
    (hRp_PT2P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det detWordPT2P = primeSineCornerPT2P p hp)
    (hRp_P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det detWordP = primeSineCornerSignProj p hp)
    (hRp_Phi10 : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .mel melWordPhi10 = primeSineCornerPhi10 p hp)
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Lmax := 2 * j + 1
          let Dmax := Lmax * max (row5TrueSymbolicSystem.degG .det detWordPT2P)
            (max (row5TrueSymbolicSystem.degG .det detWordP)
              (row5TrueSymbolicSystem.degG .mel melWordPhi10))
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : ℕ, b ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalB b) - quartetTau (chebT b)| ≤ err) ∧
          (∀ (s : Side) (g : row5TrueSymbolicSystem.Gen s),
            row5TrueSymbolicSystem.degG s g ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalG s g) -
              quartetTau (evalLin chebT (row5TrueSymbolicSystem.expSide s g))| ≤ err) ∧
          (∀ u : List (Sigma row5TrueSymbolicSystem.Gen),
            IsCyclicallyAlternating u → u.length ≤ Lmax →
              totalDeg row5TrueSymbolicSystem u ≤ Dmax →
            |sineCornerTrace p hp (evalCenteredWord (Rp p hp hp13) u)| ≤ err)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  refine cliqueBound_c68634297_of_finiteField_realization Rp hRp_PT2P hRp_P hRp_Phi10 ?_
  intro K' hK'
  obtain ⟨C₀, hC₀, A₀, hA₀, N, hN⟩ := hmarg_alt K' hK'
  refine ⟨C₀, hC₀, A₀, hA₀, N, ?_⟩
  intro p _ hNp hp hp13 j hj hjK
  obtain ⟨h1, h2, h3⟩ := hN p hNp hp hp13 j hj hjK
  refine ⟨fun b hb => ?_, fun s g hg => ?_, h3⟩
  · rw [row5Amalg_trace_evalB]
    exact h1 b hb
  · rw [row5Amalg_trace_evalG]
    exact h2 s g hg

/-- **(Target 1.1).** The literal frozen Row 5 conjunction from `thm:open` on
Mellin-only paths alone, the conjunctive form of
`Row5FromMellinOnlyOpenWord.paleyCliqueConst_lt_c68634297_of_mellinOnly_openWord`. -/
theorem cliqueBound_c68634297_of_mellinOnly_openWord
    (hmel : MellinOnlyOpenWordCancellationStmt) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  have hbase : ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1),
      13 ≤ p → ∀ k : ℕ,
        |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalB k) -
          quartetTau (chebT k)| ≤ C * C_Q ^ k / Real.sqrt p :=
    ⟨baseC, 12, baseC_pos, by norm_num, fun p _ hp hp13 k =>
      abs_base_sub_le_unconditional p hp hp13 k⟩
  obtain ⟨Cb, hCb, hb⟩ := row5Err_of_bound (fun k : ℕ => k) _ hbase row5D₁
  obtain ⟨Cm, hCm, hm⟩ :=
    row5Err_of_bound MelWord.deg _ (abs_mel_sub_le_of_mellinOnly hmel) row5D₁
  obtain ⟨Cd, hCd, hd⟩ := row5Err_of_bound DetWord.deg _ abs_det_sub_le_unconditional row5D₁
  obtain ⟨Ca, hCa, ha⟩ := alt_row5Err_of_center (centeredAltWordStmt_of_mellinOnly hmel) row5D₁
  refine cliqueBound_c68634297_of_pure_finiteField_marginals
    (fun p _ hp _ => primeRow5TrueRealization p hp)
    (fun p _ hp _ => primeRow5TrueRealization_PT2P p hp)
    (fun p _ hp _ => primeRow5TrueRealization_P p hp)
    (fun p _ hp _ => primeRow5TrueRealization_Phi10 p hp) ?_
  intro K' _
  refine ⟨Cb + Cm + Cd + Ca, by positivity, 1, one_pos, 0, ?_⟩
  intro p _ _ hp hp13 j _ _
  dsimp only
  refine ⟨fun b hb' => ?_, fun s g hg => ?_, fun u hu hlen hdeg => ?_⟩
  · exact (hb p hp hp13 j b hb').trans (row5Err_mono p j (by linarith))
  · cases s with
    | det => exact (hd p hp hp13 j g hg).trans (row5Err_mono p j (by linarith))
    | mel => exact (hm p hp hp13 j g hg).trans (row5Err_mono p j (by linarith))
  · exact (ha p hp hp13 j u hu hlen hdeg).trans (row5Err_mono p j (by linarith))

end Realization

/-! ## Sections 4–11: the mixed-permutation arithmetic -/

section Arithmetic

open AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-! ## Section 4: complete quadratic character sums -/

section CharSums

/-- `∑_{x ∈ K} χ(d x + c) = 0` for `d ≠ 0`. -/
theorem sum_quadraticChar_affine (hq : Fintype.card K % 4 = 1) {d : K} (hd : d ≠ 0) (c : K) :
    ∑ x : K, (quadraticChar K (d * x + c) : ℝ) = 0 := by
  have h := quadraticChar_sum_zero (Paley.Basic.ringChar_ne_two_of_card_mod_four hq)
  have h' : ∑ z : K, (quadraticChar K z : ℝ) = 0 := by exact_mod_cast h
  rw [← h']
  exact Fintype.sum_equiv ((Equiv.mulLeft₀ d hd).trans (Equiv.addRight c)) _ _ fun _ => rfl

/-- `∑_{u ∈ K} χ(u (u - r)) = -1` for `r ≠ 0`. -/
theorem sum_quadraticChar_mul_sub (hq : Fintype.card K % 4 = 1) {r : K} (hr : r ≠ 0) :
    ∑ u : K, (quadraticChar K (u * (u - r)) : ℝ) = -1 := by
  have h0 := sum_units_eq_sub (fun u : K => (quadraticChar K (u * (u - r)) : ℝ))
  have hu : ∑ u : Kˣ, (quadraticChar K ((u : K) * ((u : K) - r)) : ℝ) =
      ∑ u : Kˣ, (quadraticChar K (-r * (((u⁻¹ : Kˣ) : K)) + 1) : ℝ) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hu0 := u.ne_zero
    have hui : (u : K) * (u : K)⁻¹ = 1 := mul_inv_cancel₀ hu0
    rw [show (u : K) * ((u : K) - r) = (u : K) ^ 2 * (-r * (((u⁻¹ : Kˣ) : K)) + 1) by
        rw [Units.val_inv_eq_inv_val]; linear_combination (r * (u : K)) * hui,
      map_mul, quadraticChar_sq_one' hu0, one_mul]
  have hinv : ∑ u : Kˣ, (quadraticChar K (-r * (((u⁻¹ : Kˣ) : K)) + 1) : ℝ) =
      ∑ u : Kˣ, (quadraticChar K (-r * (u : K) + 1) : ℝ) :=
    Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun _ => rfl
  have h1 := sum_units_eq_sub (fun z : K => (quadraticChar K (-r * z + 1) : ℝ))
  have h2 := sum_quadraticChar_affine hq (neg_ne_zero.mpr hr) 1
  rw [hu, hinv, h1, h2] at h0
  simp only [zero_mul, zero_sub, mul_neg, mul_zero, neg_zero, zero_add, map_one,
    Int.cast_one, quadraticChar_zero, Int.cast_zero, sub_zero] at h0
  linarith

/-- **Products of two independent linear forms.** If `a ≠ 0` and `a d - b c ≠ 0`, then
`|∑_{x ∈ K} χ((a x + b)(c x + d))| ≤ 1`. -/
theorem abs_sum_quadraticChar_linear_mul_le (hq : Fintype.card K % 4 = 1) {a b c d : K}
    (ha : a ≠ 0) (hdet : a * d - b * c ≠ 0) :
    |∑ x : K, (quadraticChar K ((a * x + b) * (c * x + d)) : ℝ)| ≤ 1 := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, zero_add, map_mul, Int.cast_mul, ← Finset.sum_mul,
      sum_quadraticChar_affine hq ha b, zero_mul, abs_zero]
    norm_num
  · have hr : b / a - d / c ≠ 0 := by
      intro h
      apply hdet
      have h' : b / a = d / c := sub_eq_zero.mp h
      field_simp at h'
      linear_combination -h'
    have hs : ∑ x : K, (quadraticChar K ((a * x + b) * (c * x + d)) : ℝ) =
        (quadraticChar K (a * c) : ℝ) *
          ∑ u : K, (quadraticChar K (u * (u - (b / a - d / c))) : ℝ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (b / a)) _ _ fun x => ?_
      simp only [Equiv.coe_addRight]
      rw [← Int.cast_mul, ← map_mul, show (a * x + b) * (c * x + d) =
        a * c * ((x + b / a) * (x + b / a - (b / a - d / c))) by field_simp; ring]
    rw [hs, sum_quadraticChar_mul_sub hq hr, mul_neg_one, abs_neg]
    exact Paley.FreeProb.Row5FiniteFieldChart.abs_quadraticChar_le_one _

/-- A torus sum that agrees with `ε χ((a x + b)(c x + d))` off `x = 1` and vanishes at `x = 1`
has absolute value at most `3 E` when `|ε| ≤ E`. -/
theorem abs_sum_units_le_three (hq : Fintype.card K % 4 = 1) {s : Kˣ → ℝ} {ε E : ℝ}
    {a b c d : K} (ha : a ≠ 0) (hdet : a * d - b * c ≠ 0) (hε : |ε| ≤ E) (h1 : s 1 = 0)
    (hs : ∀ x : Kˣ, x ≠ 1 →
      s x = ε * (quadraticChar K ((a * x + b) * (c * x + d)) : ℝ)) :
    |∑ x, s x| ≤ 3 * E := by
  set Q : K → ℝ := fun z => (quadraticChar K ((a * z + b) * (c * z + d)) : ℝ) with hQ
  have hpt (x : Kˣ) : s x = ε * Q x - if x = 1 then ε * Q 1 else 0 := by
    by_cases hx : x = 1
    · subst hx; simp [h1]
    · simp [hx, hs x hx, hQ]
  have hsum : ∑ x, s x = ε * (∑ z : K, Q z - Q 0) - ε * Q 1 := by
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ (1 : Kˣ),
      sum_units_eq_sub Q]
    simp only [Finset.mem_univ, ite_true]
  have hQ1 (z : K) : |Q z| ≤ 1 := Paley.FreeProb.Row5FiniteFieldChart.abs_quadraticChar_le_one _
  have hS : |∑ z : K, Q z| ≤ 1 := abs_sum_quadraticChar_linear_mul_le hq ha hdet
  have hQ0 := hQ1 0
  have hQ1' := hQ1 1
  rw [hsum]
  calc |ε * (∑ z : K, Q z - Q 0) - ε * Q 1|
      ≤ |ε| * (|∑ z : K, Q z| + |Q 0|) + |ε| * |Q 1| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        gcongr
        exact abs_sub _ _
    _ ≤ |ε| * (1 + 1) + |ε| * 1 := by gcongr
    _ ≤ 3 * E := by linarith

end CharSums


/-! ## Section 5: convolution traces through diagonal sums -/

section TraceBound

/-- **Convolution traces as averages of diagonal sums.**
`Tr(C_h M) = ∑_t h(t) ∑_x M(t x, x)`. -/
theorem trace_convMat_mul_eq (h : Kˣ → ℝ) (M : Matrix Kˣ Kˣ ℝ) :
    (convMat h * M).trace = ∑ t, h t * ∑ x, M (t * x) x := by
  have hx (x : Kˣ) : ∑ y, h (y * x⁻¹) * M y x = ∑ t, h t * M (t * x) x :=
    (Fintype.sum_equiv (Equiv.mulRight x) (fun t => h t * M (t * x) x) _
      fun t => by simp).symm
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, convMat_apply, hx]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- If every diagonal sum `∑_x M(t x, x)` is at most `B`, then `|Tr(C_h M)| ≤ B ∑ |h|`. -/
theorem abs_trace_convMat_mul_le_of_diagSum (h : Kˣ → ℝ) (M : Matrix Kˣ Kˣ ℝ) {B : ℝ}
    (hB : ∀ t, |∑ x, M (t * x) x| ≤ B) :
    |(convMat h * M).trace| ≤ B * ∑ t, |h t| := by
  rw [trace_convMat_mul_eq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [abs_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB t) (abs_nonneg _)

/-- The normalized form: with `‖C_h‖ ≤ β`, `|Tr(C_h M)| / (q - 1) ≤ B β / √(q - 1)`. -/
theorem abs_trace_convMat_mul_div_le (h : Kˣ → ℝ) (M : Matrix Kˣ Kˣ ℝ) {B β : ℝ}
    (hB : ∀ t, |∑ x, M (t * x) x| ≤ B) (hop : Quartet.matOpNormLe (convMat h) β) :
    |(convMat h * M).trace / (Fintype.card Kˣ : ℝ)| ≤
      B * β / Real.sqrt (Fintype.card Kˣ) := by
  have hn := card_units_real_pos (K := K)
  have hs : 0 < Real.sqrt (Fintype.card Kˣ) := Real.sqrt_pos.mpr hn
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  have htr := (abs_trace_convMat_mul_le_of_diagSum h M hB).trans
    (mul_le_mul_of_nonneg_left (sum_abs_le_of_matOpNormLe hop) hB0)
  rw [abs_div, abs_of_pos hn, div_le_div_iff₀ hn hs]
  calc |(convMat h * M).trace| * Real.sqrt (Fintype.card Kˣ)
      ≤ B * (Real.sqrt (Fintype.card Kˣ) * β) * Real.sqrt (Fintype.card Kˣ) :=
        mul_le_mul_of_nonneg_right htr hs.le
    _ = B * β * (Real.sqrt (Fintype.card Kˣ) * Real.sqrt (Fintype.card Kˣ)) := by ring
    _ = B * β * (Fintype.card Kˣ : ℝ) := by rw [Real.mul_self_sqrt hn.le]

/-- **One Mellin letter before a gap with bounded diagonal sums.** -/
theorem abs_openPathNormTrace_mellin_cons_le (hq : Fintype.card K % 4 = 1) (a b : ℕ)
    (g : OpenPath) {B : ℝ} (hB : ∀ t : Kˣ, |∑ x : Kˣ, evalOpenPath K hq g (t * x) x| ≤ B) :
    |openPathNormTrace K hq (.mellin a b :: g)| ≤
      B * (((a : ℝ) + 1) * ((b : ℝ) + 1)) / Real.sqrt (Fintype.card Kˣ) := by
  have hop := matOpNormLe_mellinOp_uncond hq a b
  rw [mellinOp_eq_convMat_mellinKernel] at hop
  rw [openPathNormTrace]
  simp only [evalOpenPath, evalOpenLetter]
  rw [mellinOp_eq_convMat_mellinKernel]
  exact abs_trace_convMat_mul_div_le _ _ hB hop

/-- **Two Mellin letters around a gap with bounded diagonal sums**, by cyclicity:
`Tr(E_{a,b} G E_{c,d}) = Tr((E_{c,d} E_{a,b}) G)` and `E_{c,d} E_{a,b}` is a convolution. -/
theorem abs_openPathNormTrace_mellin_gap_mellin_le (hq : Fintype.card K % 4 = 1)
    (a b c d : ℕ) (g : OpenPath) {B : ℝ}
    (hB : ∀ t : Kˣ, |∑ x : Kˣ, evalOpenPath K hq g (t * x) x| ≤ B) :
    |openPathNormTrace K hq ([.mellin a b] ++ g ++ [.mellin c d])| ≤
      B * ((((c : ℝ) + 1) * ((d : ℝ) + 1)) * (((a : ℝ) + 1) * ((b : ℝ) + 1))) /
        Real.sqrt (Fintype.card Kˣ) := by
  obtain ⟨h, he, hop⟩ := exists_convMat_mellin_mul hq a b c d
  have htr : (evalOpenPath K hq ([.mellin a b] ++ g ++ [.mellin c d])).trace =
      (convMat h * evalOpenPath K hq g).trace := by
    rw [evalOpenPath_append, evalOpenPath_append, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one]
    rw [he]
  rw [openPathNormTrace, htr]
  exact abs_trace_convMat_mul_div_le _ _ hB hop

end TraceBound

/-! ## Section 6: the gaps `[m₁, U, m₂, R_π]` -/

section Gaps

open Paley.Arithmetic.AppendixAS3

/-- The mark permutation `R_j R_r R_j`, acting by `x ↦ x / (x - 1)` (`x ↦ (1 - x⁻¹)⁻¹`). -/
def permRx : Equiv.Perm (Fin 3) := permRj * permRr * permRj

theorem permRx_two : permRx 2 = 0 := by decide

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_permRx_one :
    Spectral.pgl2Act (Quartet.permPGL (K := K) permRx) (some 1) = none := by
  rw [Paley.FreeProb.Row5DetAndAltOpenPaths.pgl2Act_permPGL_some_one, permRx_two]
  rfl

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_permRx {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    Spectral.pgl2Act (Quartet.permPGL permRx) (some x) = some (1 - x⁻¹)⁻¹ := by
  have h : 1 - x⁻¹ ≠ 0 := by
    intro h
    apply hx1
    have := sub_eq_zero.mp h
    exact (inv_eq_one.mp this.symm)
  rw [permRx, pgl2Act_permPGL_mul, pgl2Act_permPGL_mul, pgl2Act_permPGL_permRj hx0,
    pgl2Act_permPGL_permRr, pgl2Act_permPGL_permRj h]

theorem sum_mul_permTorusMat_of_eq (π : Equiv.Perm (Fin 3)) (F : Kˣ → ℝ) {x z₀ : Kˣ}
    (h : Spectral.pgl2Act (Quartet.permPGL π) (some (x : K)) = some (z₀ : K)) :
    ∑ z, F z * permTorusMat K π z x = F z₀ := by
  rw [Finset.sum_eq_single z₀]
  · simp [permTorusMat, h]
  · intro z _ hz
    have hne : Spectral.pgl2Act (Quartet.permPGL π) (some (x : K)) ≠ some (z : K) := by
      rw [h]
      exact fun e => hz (Units.ext (Option.some_injective _ e)).symm
    simp [permTorusMat, hne]
  · simp

theorem sum_mul_permTorusMat_of_ne (π : Equiv.Perm (Fin 3)) (F : Kˣ → ℝ) {x : Kˣ}
    (h : ∀ z : Kˣ, Spectral.pgl2Act (Quartet.permPGL π) (some (x : K)) ≠ some (z : K)) :
    ∑ z, F z * permTorusMat K π z x = 0 :=
  Finset.sum_eq_zero fun z _ => by simp [permTorusMat, h z]

/-- The gap `[m₁, U, m₂, R_π]`. -/
def gapPath (b₀ b₁ c₀ c₁ : Bool) (π : Equiv.Perm (Fin 3)) : OpenPath :=
  [.det (.mask b₀ b₁), .det .confStep, .det (.mask c₀ c₁), .det (.perm π)]

theorem evalOpenPath_gapPath_apply (hq : Fintype.card K % 4 = 1) (b₀ b₁ c₀ c₁ : Bool)
    (π : Equiv.Perm (Fin 3)) (y x : Kˣ) :
    evalOpenPath K hq (gapPath b₀ b₁ c₀ c₁ π) y x =
      maskVal K b₀ b₁ y * ∑ z, (confTorusOp K y z * maskVal K c₀ c₁ z) * permTorusMat K π z x := by
  simp only [gapPath, evalOpenPath, evalOpenLetter, evalDetLetter, maskMat, Matrix.mul_one]
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, mul_assoc]

end Gaps

/-! ## Section 7: the collapse engine -/

section Collapse

open Paley.Arithmetic.AppendixAS3

/-- `χ(u² B) = χ(B)` for `u ≠ 0`, as reals. -/
theorem quadraticChar_eq_of_eq_sq_mul {A B u : K} (hu : u ≠ 0) (h : A = u ^ 2 * B) :
    (quadraticChar K A : ℝ) = quadraticChar K B := by
  rw [h, map_mul, quadraticChar_sq_one' hu, one_mul]

/-- **Collapse engine.** If the diagonal entries `M(t x, x)` of a gap vanish at `x = 1` and
equal `q^{-1/2} ε χ((a x + b)(c x + d))` elsewhere, with `|ε| ≤ 1`, `a ≠ 0` and
`a d - b c ≠ 0`, then `|∑ₓ M(t x, x)| ≤ 3 / √q`. -/
theorem abs_diagSum_le_of_collapse (hq : Fintype.card K % 4 = 1) (g : OpenPath) (t : Kˣ)
    {ε : ℝ} {a b c d : K} (ha : a ≠ 0) (hdet : a * d - b * c ≠ 0) (hε : |ε| ≤ 1)
    (h1 : evalOpenPath K hq g (t * 1) 1 = 0)
    (hs : ∀ x : Kˣ, x ≠ 1 → evalOpenPath K hq g (t * x) x =
      (Real.sqrt (Fintype.card K))⁻¹ * ε * (quadraticChar K ((a * x + b) * (c * x + d)) : ℝ)) :
    |∑ x, evalOpenPath K hq g (t * x) x| ≤ 3 * (Real.sqrt (Fintype.card K))⁻¹ := by
  refine abs_sum_units_le_three hq (s := fun x => evalOpenPath K hq g (t * x) x)
    (ε := (Real.sqrt (Fintype.card K))⁻¹ * ε) ha hdet ?_ h1 hs
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hε

theorem gapPath_diag_of_eq (hq : Fintype.card K % 4 = 1) (b₀ b₁ c₀ c₁ : Bool)
    (π : Equiv.Perm (Fin 3)) (t x z₀ : Kˣ)
    (h : Spectral.pgl2Act (Quartet.permPGL π) (some (x : K)) = some (z₀ : K)) :
    evalOpenPath K hq (gapPath b₀ b₁ c₀ c₁ π) (t * x) x =
      (Real.sqrt (Fintype.card K))⁻¹ * (maskVal K b₀ b₁ (t * x) *
        (quadraticChar K ((t : K) * x - z₀) : ℝ) * maskVal K c₀ c₁ z₀) := by
  rw [evalOpenPath_gapPath_apply, sum_mul_permTorusMat_of_eq π _ h,
    AppendixASheaf.confTorusOp_apply hq, Units.val_mul]
  ring

theorem gapPath_diag_of_ne (hq : Fintype.card K % 4 = 1) (b₀ b₁ c₀ c₁ : Bool)
    (π : Equiv.Perm (Fin 3)) (t x : Kˣ)
    (h : ∀ z : Kˣ, Spectral.pgl2Act (Quartet.permPGL π) (some (x : K)) ≠ some (z : K)) :
    evalOpenPath K hq (gapPath b₀ b₁ c₀ c₁ π) (t * x) x = 0 := by
  rw [evalOpenPath_gapPath_apply, sum_mul_permTorusMat_of_ne π _ h, mul_zero]

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_permRr_one_ne (z : Kˣ) :
    Spectral.pgl2Act (Quartet.permPGL permRr) (some ((1 : Kˣ) : K)) ≠ some (z : K) := by
  rw [pgl2Act_permPGL_permRr, Units.val_one, sub_self]
  exact fun e => z.ne_zero (Option.some_injective _ e).symm

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_permRx_one_ne (z : Kˣ) :
    Spectral.pgl2Act (Quartet.permPGL permRx) (some ((1 : Kˣ) : K)) ≠ some (z : K) := by
  rw [Units.val_one, pgl2Act_permRx_one]
  simp

omit [Fintype K] [DecidableEq K] in
theorem one_sub_ne_zero_of_ne_one {x : Kˣ} (hx : x ≠ 1) : 1 - (x : K) ≠ 0 :=
  fun h => hx (Units.ext (by rw [Units.val_one]; exact (sub_eq_zero.mp h).symm))

omit [Fintype K] [DecidableEq K] in
theorem val_ne_one_of_ne_one {x : Kˣ} (hx : x ≠ 1) : (x : K) ≠ 1 :=
  fun h => hx (Units.ext (by rw [Units.val_one]; exact h))

/-- The unit `1 - x`. -/
def unitOneSub {x : Kˣ} (hx : x ≠ 1) : Kˣ := Units.mk0 (1 - (x : K)) (one_sub_ne_zero_of_ne_one hx)

/-- The unit `x / (x - 1) = (1 - x⁻¹)⁻¹`. -/
def unitRx {x : Kˣ} (hx : x ≠ 1) : Kˣ :=
  Units.mk0 (1 - (x : K)⁻¹)⁻¹ (inv_ne_zero (by
    intro h
    exact val_ne_one_of_ne_one hx (inv_eq_one.mp (sub_eq_zero.mp h).symm)))

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_permRr_unit {x : Kˣ} (hx : x ≠ 1) :
    Spectral.pgl2Act (Quartet.permPGL permRr) (some (x : K)) = some ((unitOneSub hx : Kˣ) : K) :=
  pgl2Act_permPGL_permRr _

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_permRx_unit {x : Kˣ} (hx : x ≠ 1) :
    Spectral.pgl2Act (Quartet.permPGL permRx) (some (x : K)) = some ((unitRx hx : Kˣ) : K) :=
  pgl2Act_permRx x.ne_zero (val_ne_one_of_ne_one hx)

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_one_unit (x : Kˣ) :
    Spectral.pgl2Act (Quartet.permPGL (K := K) 1) (some (x : K)) = some (x : K) :=
  pgl2Act_permPGL_one _

end Collapse

/-! ## Section 8: the collapsing gaps -/

section Cases

open Paley.Arithmetic.AppendixAS3

omit [Fintype K] [DecidableEq K] in
@[simp] theorem val_unitOneSub {x : Kˣ} (hx : x ≠ 1) :
    ((unitOneSub hx : Kˣ) : K) = 1 - (x : K) := rfl

omit [Fintype K] [DecidableEq K] in
@[simp] theorem val_unitRx {x : Kˣ} (hx : x ≠ 1) :
    ((unitRx hx : Kˣ) : K) = (1 - (x : K)⁻¹)⁻¹ := rfl

omit [Fintype K] [DecidableEq K] in
/-- `(1 - x⁻¹)⁻¹ (x - 1) = x`. -/
theorem unitRx_mul (x : Kˣ) (hx : x ≠ 1) : (1 - (x : K)⁻¹)⁻¹ * ((x : K) - 1) = x := by
  have h0 := x.ne_zero
  have h1 : (x : K) - 1 ≠ 0 := sub_ne_zero.mpr (val_ne_one_of_ne_one hx)
  have h2 : 1 - (x : K)⁻¹ = ((x : K) - 1) / x := by field_simp
  rw [h2, inv_div]
  field_simp

theorem quadraticChar_mul_real (A B : K) :
    (quadraticChar K A : ℝ) * quadraticChar K B = quadraticChar K (A * B) := by
  rw [map_mul, Int.cast_mul]

theorem quadraticChar_neg_real (hq : Fintype.card K % 4 = 1) (W : K) :
    (quadraticChar K (-W) : ℝ) = quadraticChar K W := by
  rw [neg_eq_neg_one_mul, map_mul, Paley.Basic.quadraticChar_neg_one_of_card_mod_four hq, one_mul]

omit [Fintype K] [DecidableEq K] in
theorem det_ne_zero_Rr (t : Kˣ) : -(t : K) * -1 - 1 * ((t : K) + 1) ≠ 0 := by
  rw [show -(t : K) * -1 - 1 * ((t : K) + 1) = -1 by ring]
  exact neg_ne_zero.mpr one_ne_zero

omit [Fintype K] [DecidableEq K] in
theorem det_ne_zero_Rx (t : Kˣ) : -(t : K) * -((t : K) + 1) - 1 * (t : K) ≠ 0 := by
  rw [show -(t : K) * -((t : K) + 1) - 1 * (t : K) = (t : K) ^ 2 by ring]
  exact pow_ne_zero 2 t.ne_zero

omit [Fintype K] [DecidableEq K] in
theorem det_ne_zero_id {t : Kˣ} (ht : t ≠ 1) : -(t : K) * 1 - 1 * -1 ≠ 0 := by
  rw [show -(t : K) * 1 - 1 * -1 = 1 - t by ring]
  exact one_sub_ne_zero_of_ne_one ht

/-- **`[d₁, U, R_r]`-type gap ('s witness).** For `x ≠ 1`,
`M(t x, x) = q^{-1/2} χ((1 - t x)((t + 1) x - 1))`, so every diagonal sum is at most `3 / √q`. -/
theorem abs_diagSum_d1_conf_Rr_le (hq : Fintype.card K % 4 = 1) (t : Kˣ) :
    |∑ x, evalOpenPath K hq (gapPath false true false false permRr) (t * x) x| ≤
      3 * (Real.sqrt (Fintype.card K))⁻¹ := by
  refine abs_diagSum_le_of_collapse hq _ t (ε := 1) (neg_ne_zero.mpr t.ne_zero)
    (det_ne_zero_Rr t) (by simp) (gapPath_diag_of_ne hq _ _ _ _ _ _ _ pgl2Act_permRr_one_ne)
    fun x hx => ?_
  rw [gapPath_diag_of_eq hq _ _ _ _ _ t x _ (pgl2Act_permRr_unit hx)]
  simp only [maskVal, Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one, val_unitOneSub,
    Units.val_mul, quadraticChar_mul_real]
  congr 3
  ring

/-- **`[d₀ d₁, U, d₁, R_r]`.** For `x ≠ 1`,
`M(t x, x) = q^{-1/2} χ(t) χ((1 - t x)((t + 1) x - 1))`. -/
theorem abs_diagSum_d01_conf_d1_Rr_le (hq : Fintype.card K % 4 = 1) (t : Kˣ) :
    |∑ x, evalOpenPath K hq (gapPath true true false true permRr) (t * x) x| ≤
      3 * (Real.sqrt (Fintype.card K))⁻¹ := by
  refine abs_diagSum_le_of_collapse hq _ t (ε := quadraticChar K t) (neg_ne_zero.mpr t.ne_zero)
    (det_ne_zero_Rr t) (Paley.FreeProb.Row5FiniteFieldChart.abs_quadraticChar_le_one _)
    (gapPath_diag_of_ne hq _ _ _ _ _ _ _ pgl2Act_permRr_one_ne) fun x hx => ?_
  rw [gapPath_diag_of_eq hq _ _ _ _ _ t x _ (pgl2Act_permRr_unit hx)]
  simp only [maskVal, Bool.false_eq_true, ite_false, ite_true, one_mul, val_unitOneSub,
    Units.val_mul, mul_assoc, quadraticChar_mul_real]
  congr 1
  exact quadraticChar_eq_of_eq_sq_mul x.ne_zero (by ring)

/-- **`[d₁, U, d₀, R_x]`**, `R_x : x ↦ x / (x - 1)`. For `x ≠ 1`,
`M(t x, x) = q^{-1/2} χ((1 - t x)(t x - t - 1))`. -/
theorem abs_diagSum_d1_conf_d0_Rx_le (hq : Fintype.card K % 4 = 1) (t : Kˣ) :
    |∑ x, evalOpenPath K hq (gapPath false true true false permRx) (t * x) x| ≤
      3 * (Real.sqrt (Fintype.card K))⁻¹ := by
  refine abs_diagSum_le_of_collapse hq _ t (ε := 1) (c := (t : K)) (d := -((t : K) + 1))
    (neg_ne_zero.mpr t.ne_zero) (det_ne_zero_Rx t) (by simp)
    (gapPath_diag_of_ne hq _ _ _ _ _ _ _ pgl2Act_permRx_one_ne) fun x hx => ?_
  rw [gapPath_diag_of_eq hq _ _ _ _ _ t x _ (pgl2Act_permRx_unit hx)]
  have hF := unitRx_mul x hx
  have hF0 : (1 - (x : K)⁻¹)⁻¹ ≠ 0 := (unitRx hx).ne_zero
  simp only [maskVal, Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one, val_unitRx,
    Units.val_mul, mul_assoc, quadraticChar_mul_real]
  congr 1
  generalize (1 - (x : K)⁻¹)⁻¹ = F at hF hF0
  exact quadraticChar_eq_of_eq_sq_mul hF0
    (by linear_combination (-(1 - (t : K) * x) * F * t) * hF)

/-- **`[d₀ d₁, U, d₁, R_x]`.** For `x ≠ 1`,
`M(t x, x) = q^{-1/2} χ(t) χ((1 - t x)(t x - t - 1))`, using `χ(-1) = 1`. -/
theorem abs_diagSum_d01_conf_d1_Rx_le (hq : Fintype.card K % 4 = 1) (t : Kˣ) :
    |∑ x, evalOpenPath K hq (gapPath true true false true permRx) (t * x) x| ≤
      3 * (Real.sqrt (Fintype.card K))⁻¹ := by
  refine abs_diagSum_le_of_collapse hq _ t (ε := quadraticChar K t) (c := (t : K))
    (d := -((t : K) + 1)) (neg_ne_zero.mpr t.ne_zero) (det_ne_zero_Rx t)
    (Paley.FreeProb.Row5FiniteFieldChart.abs_quadraticChar_le_one _)
    (gapPath_diag_of_ne hq _ _ _ _ _ _ _ pgl2Act_permRx_one_ne) fun x hx => ?_
  rw [gapPath_diag_of_eq hq _ _ _ _ _ t x _ (pgl2Act_permRx_unit hx)]
  have hF := unitRx_mul x hx
  have hF0 : (1 - (x : K)⁻¹)⁻¹ ≠ 0 := (unitRx hx).ne_zero
  simp only [maskVal, Bool.false_eq_true, ite_false, ite_true, one_mul, val_unitRx,
    Units.val_mul, mul_assoc, quadraticChar_mul_real]
  congr 1
  generalize (1 - (x : K)⁻¹)⁻¹ = F at hF hF0
  rw [← quadraticChar_neg_real hq]
  exact quadraticChar_eq_of_eq_sq_mul hF0
    (by linear_combination (-(t : K) * (1 - (t : K) * x) * (-(t : K) * x + F * (t + 1))) * hF)

/-- **`[d₁, U, d₀ d₁]`, trivial permutation.** For `t ≠ 1` and `x ≠ 1`,
`M(t x, x) = q^{-1/2} χ(t - 1) χ((1 - t x)(1 - x))`; for `t = 1` the diagonal vanishes. -/
theorem abs_diagSum_d1_conf_d01_id_le (hq : Fintype.card K % 4 = 1) (t : Kˣ) :
    |∑ x, evalOpenPath K hq (gapPath false true true true 1) (t * x) x| ≤
      3 * (Real.sqrt (Fintype.card K))⁻¹ := by
  have h1 : evalOpenPath K hq (gapPath false true true true 1) (t * 1) 1 = 0 := by
    rw [gapPath_diag_of_eq hq _ _ _ _ _ t 1 1 (pgl2Act_one_unit 1)]
    simp [maskVal]
  by_cases ht : t = 1
  · subst ht
    refine abs_diagSum_le_of_collapse hq _ 1 (ε := 0) (a := 1) (b := 0) (c := 0) (d := 1)
      one_ne_zero (by simp) (by simp) h1 fun x _ => ?_
    rw [gapPath_diag_of_eq hq _ _ _ _ _ 1 x x (pgl2Act_one_unit x)]
    simp
  · refine abs_diagSum_le_of_collapse hq _ t (ε := quadraticChar K ((t : K) - 1)) (c := -1)
      (d := 1) (neg_ne_zero.mpr t.ne_zero) (det_ne_zero_id ht)
      (Paley.FreeProb.Row5FiniteFieldChart.abs_quadraticChar_le_one _) h1 fun x _ => ?_
    rw [gapPath_diag_of_eq hq _ _ _ _ _ t x x (pgl2Act_one_unit x)]
    simp only [maskVal, Bool.false_eq_true, ite_false, ite_true, one_mul, Units.val_mul,
      mul_assoc, quadraticChar_mul_real]
    congr 1
    exact quadraticChar_eq_of_eq_sq_mul x.ne_zero (by ring)

/-- **`[d₀ d₁, U, d₁]`, trivial permutation.** For `t ≠ 1` and `x ≠ 1`,
`M(t x, x) = q^{-1/2} χ(t (t - 1)) χ((1 - t x)(1 - x))`; for `t = 1` the diagonal vanishes. -/
theorem abs_diagSum_d01_conf_d1_id_le (hq : Fintype.card K % 4 = 1) (t : Kˣ) :
    |∑ x, evalOpenPath K hq (gapPath true true false true 1) (t * x) x| ≤
      3 * (Real.sqrt (Fintype.card K))⁻¹ := by
  have h1 : evalOpenPath K hq (gapPath true true false true 1) (t * 1) 1 = 0 := by
    rw [gapPath_diag_of_eq hq _ _ _ _ _ t 1 1 (pgl2Act_one_unit 1)]
    simp [maskVal]
  by_cases ht : t = 1
  · subst ht
    refine abs_diagSum_le_of_collapse hq _ 1 (ε := 0) (a := 1) (b := 0) (c := 0) (d := 1)
      one_ne_zero (by simp) (by simp) h1 fun x _ => ?_
    rw [gapPath_diag_of_eq hq _ _ _ _ _ 1 x x (pgl2Act_one_unit x)]
    simp
  · refine abs_diagSum_le_of_collapse hq _ t
      (ε := quadraticChar K ((t : K) * ((t : K) - 1))) (c := -1) (d := 1)
      (neg_ne_zero.mpr t.ne_zero) (det_ne_zero_id ht)
      (Paley.FreeProb.Row5FiniteFieldChart.abs_quadraticChar_le_one _) h1 fun x _ => ?_
    rw [gapPath_diag_of_eq hq _ _ _ _ _ t x x (pgl2Act_one_unit x)]
    simp only [maskVal, Bool.false_eq_true, ite_false, ite_true, one_mul, Units.val_mul,
      mul_assoc, quadraticChar_mul_real]
    congr 1
    exact quadraticChar_eq_of_eq_sq_mul x.ne_zero (by ring)

end Cases

/-! ## Section 9: Mellin words around collapsing gaps -/

section MellinBounds

open Paley.Arithmetic.AppendixAS3

/-- 's witness gap `[d₁, U, R_r]` (`R_r : x ↦ 1 - x` swaps the marks `0` and `1`). -/
def witnessGap : OpenPath := [.det (.mask false true), .det .confStep, .det (.perm permRr)]

theorem evalOpenPath_witnessGap (hq : Fintype.card K % 4 = 1) :
    evalOpenPath K hq witnessGap = evalOpenPath K hq (gapPath false true false false permRr) := by
  simp only [witnessGap, gapPath, evalOpenPath, evalOpenLetter, evalDetLetter,
    Paley.FreeProb.Row5RuleAndCenterClosing.maskMat_false_false, Matrix.one_mul]

/-- The seven literal `1`-`U` gap paths (six distinct templates) whose diagonal sums collapse to
complete quadratic character sums and that are not already literal instances of an earlier closed
shape for a single Mellin letter: the witness `[d₁, U, R_r]` and its explicit-identity form
`[d₁, U, 1, R_r]`, the other three gaps `[m₁, U, m₂, R_π]` with `m₁ ∈ {d₁, d₀ d₁}` and
`π ∈ {R_r, R_x}`, and the two `π = 1` gaps `[d₁, U, d₀ d₁]`, `[d₀ d₁, U, d₁]`. -/
def collapsingGaps : List OpenPath :=
  [witnessGap, gapPath false true false false permRr, gapPath true true false true permRr,
    gapPath false true true false permRx, gapPath true true false true permRx,
    gapPath false true true true 1, gapPath true true false true 1]

theorem abs_diagSum_le_of_mem_collapsingGaps (hq : Fintype.card K % 4 = 1) {g : OpenPath}
    (hg : g ∈ collapsingGaps) (t : Kˣ) :
    |∑ x, evalOpenPath K hq g (t * x) x| ≤ 3 * (Real.sqrt (Fintype.card K))⁻¹ := by
  simp only [collapsingGaps, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [evalOpenPath_witnessGap]
    exact abs_diagSum_d1_conf_Rr_le hq t
  · exact abs_diagSum_d1_conf_Rr_le hq t
  · exact abs_diagSum_d01_conf_d1_Rr_le hq t
  · exact abs_diagSum_d1_conf_d0_Rx_le hq t
  · exact abs_diagSum_d01_conf_d1_Rx_le hq t
  · exact abs_diagSum_d1_conf_d01_id_le hq t
  · exact abs_diagSum_d01_conf_d1_id_le hq t

theorem three_mul_inv_sqrt_div (hq : Fintype.card K % 4 = 1) (X : ℝ) :
    3 * (Real.sqrt (Fintype.card K))⁻¹ * X / Real.sqrt (Fintype.card Kˣ) =
      3 * X / Real.sqrt ((Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1)) := by
  rw [card_units_real hq, Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp

/-- **One Mellin letter before a collapsing gap**, for all degrees:
`|τ(E_{a,b} g)| ≤ 3 (a + 1)(b + 1) / √(q (q - 1))`. -/
theorem abs_openPathNormTrace_mellin_collapsing_le (hq : Fintype.card K % 4 = 1) (a b : ℕ)
    {g : OpenPath} (hg : g ∈ collapsingGaps) :
    |openPathNormTrace K hq (.mellin a b :: g)| ≤
      3 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) /
        Real.sqrt ((Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1)) := by
  rw [← three_mul_inv_sqrt_div hq]
  exact abs_openPathNormTrace_mellin_cons_le hq a b g (abs_diagSum_le_of_mem_collapsingGaps hq hg)

/-- **Two Mellin letters around a collapsing gap**, for all degrees:
`|τ(E_{a,b} g E_{c,d})| ≤ 3 (a + 1)(b + 1)(c + 1)(d + 1) / √(q (q - 1))`. -/
theorem abs_openPathNormTrace_mellin_collapsing_mellin_le (hq : Fintype.card K % 4 = 1)
    (a b c d : ℕ) {g : OpenPath} (hg : g ∈ collapsingGaps) :
    |openPathNormTrace K hq ([.mellin a b] ++ g ++ [.mellin c d])| ≤
      3 * ((((c : ℝ) + 1) * ((d : ℝ) + 1)) * (((a : ℝ) + 1) * ((b : ℝ) + 1))) /
        Real.sqrt ((Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1)) := by
  rw [← three_mul_inv_sqrt_div hq]
  exact abs_openPathNormTrace_mellin_gap_mellin_le hq a b c d g
    (abs_diagSum_le_of_mem_collapsingGaps hq hg)

/-- **, Section 6.3.** For all `a, b` and every finite field with `q ≡ 1 (mod 4)`,
`|τ(E_{a,b} d₁ U R_r)| ≤ 3 (a + 1)(b + 1) / √(q (q - 1))`. Here `R_r = permRr` acts by
`x ↦ 1 - x` (it swaps the marks `0` and `1`). -/
theorem abs_openPathNormTrace_mellin_d1_conf_swap01_le (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    |openPathNormTrace K hq
        [.mellin a b, .det (.mask false true), .det .confStep, .det (.perm permRr)]| ≤
      3 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) /
        Real.sqrt ((Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1)) :=
  abs_openPathNormTrace_mellin_collapsing_le hq a b (g := witnessGap) (by simp [collapsingGaps])

/-- The two-Mellin form of the witness bound. -/
theorem abs_openPathNormTrace_mellin_d1_conf_swap01_mellin_le (hq : Fintype.card K % 4 = 1)
    (a b c d : ℕ) :
    |openPathNormTrace K hq
        [.mellin a b, .det (.mask false true), .det .confStep, .det (.perm permRr), .mellin c d]| ≤
      3 * ((((c : ℝ) + 1) * ((d : ℝ) + 1)) * (((a : ℝ) + 1) * ((b : ℝ) + 1))) /
        Real.sqrt ((Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1)) :=
  abs_openPathNormTrace_mellin_collapsing_mellin_le hq a b c d (g := witnessGap)
    (by simp [collapsingGaps])

omit [DecidableEq K] in
/-- `3 X / √(q (q - 1)) ≤ 3 X / √q`. -/
theorem div_sqrt_mul_le (hq : Fintype.card K % 4 = 1) {X : ℝ} (hX : 0 ≤ X) :
    3 * X / Real.sqrt ((Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1)) ≤
      3 * X / Real.sqrt (Fintype.card K) := by
  have h5 := five_le_card hq
  refine div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith))
    (Real.sqrt_le_sqrt (by nlinarith))

end MellinBounds

/-! ## Section 10: the collapse shapes and the sharpened residual family -/

section Classification

open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord MellinOpenWord

/-- **The new closed shapes:** one Mellin letter followed by a collapsing gap, or two Mellin
letters around one. -/
def CollapseShape (w : OpenPath) : Prop :=
  ∃ g ∈ collapsingGaps, (∃ a b : ℕ, w = .mellin a b :: g) ∨
    ∃ a b c d : ℕ, w = [.mellin a b] ++ g ++ [.mellin c d]

/-- Some cyclic rotation has a `CollapseShape`. -/
def IsCollapseMellinOnlyPath (w : OpenPath) : Prop := RotClosure CollapseShape w

theorem bounded_collapseShape : Bounded64 3 CollapseShape := by
  rintro w ⟨g, hg, ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩⟩ F _ _ _ hq
  · refine (abs_openPathNormTrace_mellin_collapsing_le hq a b hg).trans
      ((div_sqrt_mul_le hq (by positivity)).trans (div_sqrt_le_of_le le_rfl ?_))
    refine mul_le_mul_of_nonneg_left ((mellin_factor_le_sixtyFour a b).trans
      (pow_le_pow_right₀ (by norm_num) ?_)) (by norm_num)
    rw [wordComplexity_cons]
    omega
  · refine (abs_openPathNormTrace_mellin_collapsing_mellin_le hq a b c d hg).trans
      ((div_sqrt_mul_le hq (by positivity)).trans (div_sqrt_le_of_le le_rfl ?_))
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc (((c : ℝ) + 1) * ((d : ℝ) + 1)) * (((a : ℝ) + 1) * ((b : ℝ) + 1))
        ≤ 64 ^ (OpenLetter.mellin c d).complexity * 64 ^ (OpenLetter.mellin a b).complexity :=
          mul_le_mul (mellin_factor_le_sixtyFour c d) (mellin_factor_le_sixtyFour a b)
            (by positivity) (by positivity)
      _ = 64 ^ ((OpenLetter.mellin a b).complexity + (OpenLetter.mellin c d).complexity) := by
          rw [← pow_add, add_comm]
      _ ≤ 64 ^ wordComplexity ([.mellin a b] ++ g ++ [.mellin c d]) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          simp only [wordComplexity_append, wordComplexity_cons, wordComplexity_nil]
          omega

/-- **`thm:open` holds on every rotation of a collapse shape, with no hypothesis.** -/
theorem openWordCancellationOn_collapse : OpenWordCancellationOn IsCollapseMellinOnlyPath :=
  bounded_collapseShape.rot.openWordCancellationOn (by norm_num)

/-- Residual single-Mellin paths outside the collapse family. -/
def IsStrictResidualSingleMellinPath (w : OpenPath) : Prop :=
  IsResidualMellinOnlyPath w ∧ ¬ IsCollapseMellinOnlyPath w ∧ countMellin w = 1

/-- Residual paths with two or more Mellin insertions outside the collapse family. -/
def IsStrictResidualMultiMellinPath (w : OpenPath) : Prop :=
  IsResidualMellinOnlyPath w ∧ ¬ IsCollapseMellinOnlyPath w ∧ 2 ≤ countMellin w

/-- **The sharpened residual family**, split into single and multiple insertions. -/
def IsStrictResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsStrictResidualSingleMellinPath w ∨ IsStrictResidualMultiMellinPath w

theorem isStrictResidualMellinOnlyPath_iff {w : OpenPath} :
    IsStrictResidualMellinOnlyPath w ↔
      IsResidualMellinOnlyPath w ∧ ¬ IsCollapseMellinOnlyPath w := by
  constructor
  · rintro (⟨h, hc, -⟩ | ⟨h, hc, -⟩) <;> exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩
    have h1 := one_le_countMellin h.1 h.2.1
    rcases Nat.lt_or_ge (countMellin w) 2 with h2 | h2
    · exact .inl ⟨h, hc, by omega⟩
    · exact .inr ⟨h, hc, h2⟩

/-- `thm:open` on the sharpened residual family gives it on the old residual family. -/
theorem openWordCancellationOn_residual_of_strict
    (hres : OpenWordCancellationOn IsStrictResidualMellinOnlyPath) :
    OpenWordCancellationOn IsResidualMellinOnlyPath := by
  refine (openWordCancellationOn_or openWordCancellationOn_collapse hres).mono fun w hw => ?_
  by_cases hc : IsCollapseMellinOnlyPath w
  · exact .inl hc
  · exact .inr (isStrictResidualMellinOnlyPath_iff.mpr ⟨hw, hc⟩)

end Classification

/-! ## Section 11: witnesses -/

section Witness

open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord MellinOpenWord

theorem map_det_injective : Function.Injective (List.map OpenLetter.det) :=
  List.map_injective_iff.mpr fun _ _ h => OpenLetter.det.inj h

/-- A path has at most one splitting `g₁ E_{a,b} g₂` around a Mellin letter with `g₁`
deterministic. -/
theorem split_unique : ∀ (g₁ p g₂ s : List DetLetter) (a b a₀ b₀ : ℕ),
    g₁.map OpenLetter.det ++ OpenLetter.mellin a b :: g₂.map OpenLetter.det =
      p.map OpenLetter.det ++ OpenLetter.mellin a₀ b₀ :: s.map OpenLetter.det →
    g₁ = p ∧ a = a₀ ∧ b = b₀ ∧ g₂ = s
  | [], [], _, _, _, _, _, _, h => by
    simp only [List.map_nil, List.nil_append, List.cons.injEq, OpenLetter.mellin.injEq] at h
    exact ⟨rfl, h.1.1, h.1.2, map_det_injective h.2⟩
  | [], _ :: _, _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, _, _, h => by simp at h
  | l :: g₁, l' :: p, g₂, s, a, b, a₀, b₀, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, OpenLetter.det.injEq] at h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := split_unique g₁ p g₂ s a b a₀ b₀ h.2
    exact ⟨by rw [h.1, h₁], h₂, h₃, h₄⟩

/-- On a path written as `p E_{a₀,b₀} s`, a single-gap shape tests the gap `s p`. -/
theorem singleGapShape_split {G : ℕ → ℕ → DetNormalForm → Prop} {p s : List DetLetter}
    {a₀ b₀ : ℕ}
    (h : SingleGapShape G (p.map OpenLetter.det ++ [.mellin a₀ b₀] ++ s.map OpenLetter.det)) :
    G a₀ b₀ (detNormalForm (s ++ p)) := by
  obtain ⟨g₁, g₂, a, b, -, hG, he⟩ := h
  simp only [List.append_assoc, List.singleton_append] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := split_unique _ _ _ _ _ _ _ _ he.symm
  exact hG

/-- The cyclic rotations of a four-letter path. -/
theorem rotClosure_four {P : OpenPath → Prop} {s₁ s₂ s₃ s₄ : OpenLetter} :
    RotClosure P [s₁, s₂, s₃, s₄] →
      P [s₁, s₂, s₃, s₄] ∨ P [s₂, s₃, s₄, s₁] ∨ P [s₃, s₄, s₁, s₂] ∨ P [s₄, s₁, s₂, s₃] := by
  rintro ⟨x, y, h, hP⟩
  rcases x with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, x⟩⟩⟩⟩⟩ <;>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
  · subst h; simp_all
  · obtain ⟨rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; simp_all
  · simp at h

/-- The normal form of the witness gap `[d₁, U, R_r]`: conference label `1`, permutation
`R_r ≠ 1`. -/
abbrev witnessNF : DetNormalForm := detNormalForm [.mask false true, .confStep, .perm permRr]

theorem not_evenLabels_witnessNF : ¬ EvenLabels witnessNF := by
  intro h
  have := h 1 (by decide)
  revert this
  decide

theorem not_dil_perm (π : Equiv.Perm (Fin 3)) : ¬ dilationLetter (.det (.perm π)) := id

theorem countMellin_map_det (g : List DetLetter) : countMellin (g.map OpenLetter.det) = 0 := by
  simp [countMellin, List.countP_eq_zero, isMellinLetter]

theorem not_singleGapShape_of_countMellin {G : ℕ → ℕ → DetNormalForm → Prop} {r : OpenPath}
    (h : countMellin r ≠ 1) : ¬ SingleGapShape G r := by
  rintro ⟨g₁, g₂, a, b, -, -, rfl⟩
  apply h
  rw [countMellin_append, countMellin_append, countMellin_map_det, countMellin_map_det]
  rfl

theorem not_maskPermMellinShape_of_countMellin {r : OpenPath} (h : countMellin r = 1) :
    ¬ MaskPermMellinShape r := by
  rintro ⟨a, b, c, d, g, -, -, rfl⟩
  rw [countMellin_append, countMellin_append] at h
  simp [countMellin, isMellinLetter] at h

theorem not_d1MellinShape_of_countMellin {r : OpenPath} (h : countMellin r = 1) :
    ¬ D1MellinShape r := by
  rintro ⟨a, b, c, d, b₀, rfl⟩
  simp [countMellin, List.countP_cons, isMellinLetter] at h

/-- A path containing a permutation letter, in none of the single-gap, `DilationPermShape`,
`MaskPermMellinShape` or `D1MellinShape` families, lies in no closed or marginal shape: every
other shape asks all letters but some masks `d₁` to be dilation letters. -/
theorem not_closed_marginal_of {r : OpenPath} {π : Equiv.Perm (Fin 3)}
    (hperm : .det (.perm π) ∈ r) (hsC : ¬ SingleGapShape ClosedGap r)
    (hsE : ¬ SingleGapShape (fun _ _ nf => EvenLabels nf) r) (hdp : ¬ DilationPermShape r)
    (hmp : ¬ MaskPermMellinShape r) (hdm : ¬ D1MellinShape r) :
    ¬ ClosedShape r ∧ ¬ MarginalShape r := by
  have hnot {u v : OpenPath} (hu : ∀ s ∈ u, dilationLetter s) (hv : ∀ s ∈ v, dilationLetter s)
      (hr : OpenLetter.det (.perm π) ∈ u ∨ OpenLetter.det (.perm π) ∈ v) : False := by
    rcases hr with h | h
    · exact not_dil_perm _ (hu _ h)
    · exact not_dil_perm _ (hv _ h)
  have htwo {Q : OpenPath → Prop} : ¬ TwoD1EqShape Q r := by
    rintro ⟨u, v, hu, hv, -, rfl, -⟩
    refine hnot hu hv ?_
    simpa using hperm
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨u, v, b, hu, hv, rfl⟩ | ⟨u, v, hu, hv, -, rfl⟩ | h | h | h | h)
    · exact hsC h
    · exact hnot hu hv (by simpa using hperm)
    · exact hnot hu hv (by simpa using hperm)
    · exact htwo h
    · exact hdp h
    · exact hmp h
    · exact hdm h
  · rintro (h | h)
    · exact hsE h
    · exact htwo h

/-- The single-Mellin form: with exactly one Mellin letter and a single gap whose normal form
`nf` has odd labels and nontrivial permutation, only `DilationPermShape` remains to exclude. -/
theorem not_closed_marginal_of_single {r : OpenPath} {π : Equiv.Perm (Fin 3)}
    {nf : DetNormalForm} (hnfE : ¬ EvenLabels nf) (hnfp : nf.perm ≠ 1)
    (hperm : .det (.perm π) ∈ r) (hcount : countMellin r = 1)
    (hsingle : ∀ G : ℕ → ℕ → DetNormalForm → Prop, SingleGapShape G r → G 1 0 nf)
    (hdp : ¬ DilationPermShape r) : ¬ ClosedShape r ∧ ¬ MarginalShape r :=
  not_closed_marginal_of hperm
    (fun h => by
      rcases hsingle _ h with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
      exacts [hnfE h', hnfp h', hnfp h'])
    (fun h => hnfE (hsingle _ h)) hdp (not_maskPermMellinShape_of_countMellin hcount)
    (not_d1MellinShape_of_countMellin hcount)

/-- The witness path `[E_{1,0}, d₁, U, R_r]`. -/
abbrev witnessPath : OpenPath := .mellin 1 0 :: witnessGap

theorem not_dilationPermShape_rot₁ :
    ¬ DilationPermShape [.mellin 1 0, .det (.mask false true), .det .confStep,
      .det (.perm permRr)] := by
  rintro ⟨u, π, hu, -, ⟨b, c, he⟩ | he⟩
  · rcases u with _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, u⟩⟩⟩⟩ <;> simp_all [dilationLetter]
  · have h := congrArg List.dropLast he
    rw [List.dropLast_concat] at h
    exact hu (.det (.mask false true)) (by rw [← h]; simp)

theorem not_dilationPermShape_rot₂ :
    ¬ DilationPermShape [.det (.mask false true), .det .confStep, .det (.perm permRr),
      .mellin 1 0] := by
  rintro ⟨u, π, hu, -, ⟨b, c, he⟩ | he⟩ <;>
    rcases u with _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, u⟩⟩⟩⟩ <;> simp_all [dilationLetter]

theorem not_dilationPermShape_rot₃ :
    ¬ DilationPermShape [.det .confStep, .det (.perm permRr), .mellin 1 0,
      .det (.mask false true)] := by
  rintro ⟨u, π, hu, -, ⟨b, c, he⟩ | he⟩ <;>
    rcases u with _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, u⟩⟩⟩⟩ <;> simp_all [dilationLetter]

theorem not_dilationPermShape_rot₄ :
    ¬ DilationPermShape [.det (.perm permRr), .mellin 1 0, .det (.mask false true),
      .det .confStep] := by
  rintro ⟨u, π, hu, -, ⟨b, c, he⟩ | he⟩ <;>
    rcases u with _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, u⟩⟩⟩⟩ <;> simp_all [dilationLetter]

theorem not_closed_marginal_rot₁ :
    ¬ ClosedShape [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.perm permRr)] ∧
      ¬ MarginalShape
        [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.perm permRr)] :=
  not_closed_marginal_of_single (π := permRr) not_evenLabels_witnessNF (by decide) (by simp) rfl
    (fun _ h => singleGapShape_split (p := [])
      (s := [.mask false true, .confStep, .perm permRr]) h) not_dilationPermShape_rot₁

theorem not_closed_marginal_rot₂ :
    ¬ ClosedShape [.det (.mask false true), .det .confStep, .det (.perm permRr), .mellin 1 0] ∧
      ¬ MarginalShape
        [.det (.mask false true), .det .confStep, .det (.perm permRr), .mellin 1 0] :=
  not_closed_marginal_of_single (π := permRr) not_evenLabels_witnessNF (by decide) (by simp) rfl
    (fun _ h => singleGapShape_split (p := [.mask false true, .confStep, .perm permRr])
      (s := []) h) not_dilationPermShape_rot₂

theorem not_closed_marginal_rot₃ :
    ¬ ClosedShape [.det .confStep, .det (.perm permRr), .mellin 1 0, .det (.mask false true)] ∧
      ¬ MarginalShape
        [.det .confStep, .det (.perm permRr), .mellin 1 0, .det (.mask false true)] :=
  not_closed_marginal_of_single (π := permRr) not_evenLabels_witnessNF (by decide) (by simp) rfl
    (fun _ h => singleGapShape_split (p := [.confStep, .perm permRr])
      (s := [.mask false true]) h) not_dilationPermShape_rot₃

theorem not_closed_marginal_rot₄ :
    ¬ ClosedShape [.det (.perm permRr), .mellin 1 0, .det (.mask false true), .det .confStep] ∧
      ¬ MarginalShape
        [.det (.perm permRr), .mellin 1 0, .det (.mask false true), .det .confStep] :=
  not_closed_marginal_of_single (π := permRr) not_evenLabels_witnessNF (by decide) (by simp) rfl
    (fun _ h => singleGapShape_split (p := [.perm permRr])
      (s := [.mask false true, .confStep]) h) not_dilationPermShape_rot₄

/-- **: the old residual family is nonempty.** `[E_{1,0}, d₁, U, R_r]` is an
admissible Mellin-only path in neither bucket 1 nor bucket 2 under any cyclic rotation. -/
theorem isResidual_witnessPath : IsResidualMellinOnlyPath witnessPath := by
  refine ⟨fun s hs d h => by subst h; simp [witnessGap] at hs,
    ⟨⟨.mellin 1 0, List.mem_cons_self, rfl⟩, by simp [witnessGap, AdmissibleFrom]⟩,
    fun h => ?_, fun h => ?_⟩
  · rcases rotClosure_four h with h | h | h | h
    exacts [not_closed_marginal_rot₁.1 h, not_closed_marginal_rot₂.1 h,
      not_closed_marginal_rot₃.1 h, not_closed_marginal_rot₄.1 h]
  · rcases rotClosure_four h with h | h | h | h
    exacts [not_closed_marginal_rot₁.2 h, not_closed_marginal_rot₂.2 h,
      not_closed_marginal_rot₃.2 h, not_closed_marginal_rot₄.2 h]

/-- The witness is closed by the new collapse family. -/
theorem isCollapse_witnessPath : IsCollapseMellinOnlyPath witnessPath :=
  .self ⟨witnessGap, by simp [collapsingGaps], .inl ⟨1, 0, rfl⟩⟩

/-- **`[E_{1,0}, d₁, U, R_r]` is no longer residual.** -/
theorem not_isStrictResidual_witnessPath : ¬ IsStrictResidualMellinOnlyPath witnessPath :=
  fun h => (isStrictResidualMellinOnlyPath_iff.mp h).2 isCollapse_witnessPath

end Witness

/-! ### Section 11, continued: paths that stay residual -/

section OpenWitness

open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord MellinOpenWord

/-- A non-dilation letter outside the last two positions excludes `DilationPermShape`. -/
theorem not_dilationPermShape_of_mem {r : OpenPath} {s : OpenLetter} (hs : ¬ dilationLetter s)
    (hmem : s ∈ r.dropLast.dropLast) : ¬ DilationPermShape r := by
  rintro ⟨u, π, hu, -, ⟨b, c, rfl⟩ | rfl⟩
  · rw [show u ++ [.det (.mask b c), .det (.perm π)] = (u ++ [.det (.mask b c)]) ++
      [.det (.perm π)] by simp, List.dropLast_concat, List.dropLast_concat] at hmem
    exact hs (hu _ hmem)
  · rw [List.dropLast_concat] at hmem
    exact hs (hu _ (List.mem_of_mem_dropLast hmem))

/-- A conference step excludes `MaskPermMellinShape`. -/
theorem not_maskPermMellinShape_of_conf {r : OpenPath} (h : .det .confStep ∈ r) :
    ¬ MaskPermMellinShape r := by
  rintro ⟨a, b, c, d, g, hg, -, rfl⟩
  simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false, false_or,
    List.mem_map, OpenLetter.det.injEq] at h
  obtain ⟨l, hl, rfl⟩ := h
  exact hg _ hl rfl

/-- A conference step excludes `D1MellinShape`. -/
theorem not_d1MellinShape_of_conf {r : OpenPath} (h : .det .confStep ∈ r) :
    ¬ D1MellinShape r := by
  rintro ⟨a, b, c, d, b₀, rfl⟩
  simp at h

/-- A collapse shape is `E_{a,b}` followed by a collapsing gap, or two Mellin letters around
one; so it is excluded if neither `r.tail` nor `r.tail.dropLast` is a collapsing gap. -/
theorem not_collapseShape_of {r : OpenPath} (h₁ : r.tail ∉ collapsingGaps)
    (h₂ : r.tail.dropLast ∉ collapsingGaps) : ¬ CollapseShape r := by
  rintro ⟨g, hg, ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩⟩
  · exact h₁ hg
  · apply h₂
    simpa using hg

theorem permRj_ne : permRj ≠ permRr ∧ permRj ≠ permRx ∧ permRj ≠ 1 := by decide

/-- The cyclic rotations of a five-letter path. -/
theorem rotClosure_five {P : OpenPath → Prop} {s₁ s₂ s₃ s₄ s₅ : OpenLetter} :
    RotClosure P [s₁, s₂, s₃, s₄, s₅] →
      P [s₁, s₂, s₃, s₄, s₅] ∨ P [s₂, s₃, s₄, s₅, s₁] ∨ P [s₃, s₄, s₅, s₁, s₂] ∨
        P [s₄, s₅, s₁, s₂, s₃] ∨ P [s₅, s₁, s₂, s₃, s₄] := by
  rintro ⟨x, y, h, hP⟩
  rcases x with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | ⟨x₆, x⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
  · subst h; simp_all
  · obtain ⟨rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; simp_all
  · simp at h

/-- `[E_{1,0}, d₁, U, R_j]`: the inner sum is `∑ χ(x) χ(1 - t x) χ(t x² - 1)`-type, of
degree four, and does not collapse (numerically `max_t |S(t)|` grows like `2 √q`). -/
abbrev openSinglePath : OpenPath :=
  [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.perm permRj)]

/-- `[E_{1,0}, d₁, U, R_j, E_{1,0}]`. -/
abbrev openMultiPath : OpenPath :=
  [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.perm permRj), .mellin 1 0]

/-- The normal form of `[d₁, U, R_j]`. -/
abbrev openNF : DetNormalForm := detNormalForm [.mask false true, .confStep, .perm permRj]

theorem not_evenLabels_openNF : ¬ EvenLabels openNF := by
  intro h
  have := h 1 (by decide)
  revert this
  decide

theorem not_mem_collapsingGaps_aux :
    ([.det (.mask false true), .det .confStep, .det (.perm permRj)] : OpenPath) ∉
      collapsingGaps ∧
    ([.det (.mask false true), .det .confStep] : OpenPath) ∉ collapsingGaps ∧
    ([.det (.mask false true), .det .confStep, .det (.perm permRj), .mellin 1 0] : OpenPath) ∉
      collapsingGaps := by
  simp [collapsingGaps, witnessGap, gapPath, permRj_ne]

theorem openSingle_rot :
    ((¬ ClosedShape openSinglePath ∧ ¬ MarginalShape openSinglePath) ∧
      ¬ CollapseShape openSinglePath) ∧
    ((¬ ClosedShape [.det (.mask false true), .det .confStep, .det (.perm permRj), .mellin 1 0] ∧
      ¬ MarginalShape [.det (.mask false true), .det .confStep, .det (.perm permRj),
        .mellin 1 0]) ∧
      ¬ CollapseShape [.det (.mask false true), .det .confStep, .det (.perm permRj),
        .mellin 1 0]) ∧
    ((¬ ClosedShape [.det .confStep, .det (.perm permRj), .mellin 1 0, .det (.mask false true)] ∧
      ¬ MarginalShape [.det .confStep, .det (.perm permRj), .mellin 1 0,
        .det (.mask false true)]) ∧
      ¬ CollapseShape [.det .confStep, .det (.perm permRj), .mellin 1 0,
        .det (.mask false true)]) ∧
    ((¬ ClosedShape [.det (.perm permRj), .mellin 1 0, .det (.mask false true), .det .confStep] ∧
      ¬ MarginalShape [.det (.perm permRj), .mellin 1 0, .det (.mask false true),
        .det .confStep]) ∧
      ¬ CollapseShape [.det (.perm permRj), .mellin 1 0, .det (.mask false true),
        .det .confStep]) := by
  have hc : ∀ r : OpenPath, r.tail ∉ collapsingGaps → r.tail.dropLast ∉ collapsingGaps →
      ¬ CollapseShape r := fun _ => not_collapseShape_of
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact not_closed_marginal_of_single (π := permRj) not_evenLabels_openNF (by decide) (by simp)
      rfl (fun _ h => singleGapShape_split (p := []) (s := [.mask false true, .confStep,
        .perm permRj]) h) (not_dilationPermShape_of_mem (s := .det (.mask false true)) id
        (by simp))
  · exact hc _ not_mem_collapsingGaps_aux.1 not_mem_collapsingGaps_aux.2.1
  · exact not_closed_marginal_of_single (π := permRj) not_evenLabels_openNF (by decide) (by simp)
      rfl (fun _ h => singleGapShape_split (p := [.mask false true, .confStep, .perm permRj])
        (s := []) h) (not_dilationPermShape_of_mem (s := .det (.mask false true)) id (by simp))
  · exact hc _ (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath])
  · exact not_closed_marginal_of_single (π := permRj) not_evenLabels_openNF (by decide) (by simp)
      rfl (fun _ h => singleGapShape_split (p := [.confStep, .perm permRj])
        (s := [.mask false true]) h) (not_dilationPermShape_of_mem (s := .det (.perm permRj)) id
        (by simp))
  · exact hc _ (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath])
  · exact not_closed_marginal_of_single (π := permRj) not_evenLabels_openNF (by decide) (by simp)
      rfl (fun _ h => singleGapShape_split (p := [.perm permRj])
        (s := [.mask false true, .confStep]) h)
        (not_dilationPermShape_of_mem (s := .det (.perm permRj)) id (by simp))
  · exact hc _ (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath])

/-- **A strict residual single-Mellin path.** `[E_{1,0}, d₁, U, R_j]` is admissible and
Mellin-only, and no rotation is closed, marginal or a collapse shape. -/
theorem isStrictResidualSingle_openSinglePath :
    IsStrictResidualSingleMellinPath openSinglePath := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := openSingle_rot
  refine ⟨⟨fun s hs d h => by subst h; simp at hs,
    ⟨⟨.mellin 1 0, List.mem_cons_self, rfl⟩, by simp [AdmissibleFrom]⟩, fun h => ?_,
    fun h => ?_⟩, fun h => ?_, rfl⟩
  · rcases rotClosure_four h with h | h | h | h
    exacts [h₁.1.1 h, h₂.1.1 h, h₃.1.1 h, h₄.1.1 h]
  · rcases rotClosure_four h with h | h | h | h
    exacts [h₁.1.2 h, h₂.1.2 h, h₃.1.2 h, h₄.1.2 h]
  · rcases rotClosure_four h with h | h | h | h
    exacts [h₁.2 h, h₂.2 h, h₃.2 h, h₄.2 h]

/-- Each rotation of `[E_{1,0}, d₁, U, R_j, E_{1,0}]` lies in no closed, marginal or collapse
shape. -/
theorem openMulti_rot_aux {r : OpenPath} (hperm : .det (.perm permRj) ∈ r)
    (hconf : .det .confStep ∈ r) (hcount : countMellin r ≠ 1) {s : OpenLetter}
    (hs : ¬ dilationLetter s) (hmem : s ∈ r.dropLast.dropLast) (h₁ : r.tail ∉ collapsingGaps)
    (h₂ : r.tail.dropLast ∉ collapsingGaps) :
    (¬ ClosedShape r ∧ ¬ MarginalShape r) ∧ ¬ CollapseShape r :=
  ⟨not_closed_marginal_of hperm (not_singleGapShape_of_countMellin hcount)
    (not_singleGapShape_of_countMellin hcount) (not_dilationPermShape_of_mem hs hmem)
    (not_maskPermMellinShape_of_conf hconf) (not_d1MellinShape_of_conf hconf),
    not_collapseShape_of h₁ h₂⟩

/-- **A strict residual multi-Mellin path.** `[E_{1,0}, d₁, U, R_j, E_{1,0}]` is admissible
(its Mellin-to-Mellin gap `d₁ U R_j` leaves the pair stabilizer) and no rotation is closed,
marginal or a collapse shape. -/
theorem isStrictResidualMulti_openMultiPath : IsStrictResidualMultiMellinPath openMultiPath := by
  have hd1 : ¬ dilationLetter (.det (.mask false true)) := id
  have hRj : ¬ dilationLetter (.det (.perm permRj)) := id
  have r₁ := openMulti_rot_aux (r := openMultiPath) (by simp) (by simp) (by decide) hd1
    (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
    (by simp [collapsingGaps, witnessGap, gapPath, permRj_ne])
  have r₂ := openMulti_rot_aux (r := [.det (.mask false true), .det .confStep,
    .det (.perm permRj), .mellin 1 0, .mellin 1 0]) (by simp) (by simp) (by decide) hd1
    (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
    (by simp [collapsingGaps, witnessGap, gapPath])
  have r₃ := openMulti_rot_aux (r := [.det .confStep, .det (.perm permRj), .mellin 1 0,
    .mellin 1 0, .det (.mask false true)]) (by simp) (by simp) (by decide) hRj
    (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
    (by simp [collapsingGaps, witnessGap, gapPath])
  have r₄ := openMulti_rot_aux (r := [.det (.perm permRj), .mellin 1 0, .mellin 1 0,
    .det (.mask false true), .det .confStep]) (by simp) (by simp) (by decide) hRj
    (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
    (by simp [collapsingGaps, witnessGap, gapPath])
  have r₅ := openMulti_rot_aux (r := [.mellin 1 0, .mellin 1 0, .det (.mask false true),
    .det .confStep, .det (.perm permRj)]) (by simp) (by simp) (by decide) hd1
    (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
    (by simp [collapsingGaps, witnessGap, gapPath])
  refine ⟨⟨fun s hs d h => by subst h; simp at hs,
    ⟨⟨.mellin 1 0, List.mem_cons_self, rfl⟩, ?_⟩, fun h => ?_, fun h => ?_⟩, fun h => ?_,
    by decide⟩
  · simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append,
      List.cons_append]
    decide
  · rcases rotClosure_five h with h | h | h | h | h
    exacts [r₁.1.1 h, r₂.1.1 h, r₃.1.1 h, r₄.1.1 h, r₅.1.1 h]
  · rcases rotClosure_five h with h | h | h | h | h
    exacts [r₁.1.2 h, r₂.1.2 h, r₃.1.2 h, r₄.1.2 h, r₅.1.2 h]
  · rcases rotClosure_five h with h | h | h | h | h
    exacts [r₁.2 h, r₂.2 h, r₃.2 h, r₄.2 h, r₅.2 h]

end OpenWitness

end Arithmetic

/-! ## Section 12: the frozen Row 5 conjunction from the residual families -/

section FrozenRow5

open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord

/-- **(Target 1.2).** The literal frozen Row 5 conjunction from `lem:marginal`
and `thm:open` on the old residual Mellin-only family. -/
theorem cliqueBound_c68634297_of_marginal_and_residual (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_mellinOnly_openWord
    (mellinOnlyOpenWordCancellationStmt_of_marginal_and_residual hmarg hres)

/-- **Target 1.3.** The literal frozen Row 5 conjunction from `lem:marginal` and `thm:open` on
the sharpened residual family, which excludes the collapse shapes. -/
theorem cliqueBound_c68634297_of_marginal_and_strictResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsStrictResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_marginal_and_residual hmarg
    (openWordCancellationOn_residual_of_strict hres)

/-- Target 1.1 with the decimal literals of . -/
theorem cliqueBound_c68634297_of_mellinOnly_openWord_decimal
    (hmel : MellinOnlyOpenWordCancellationStmt) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr (cliqueBound_c68634297_of_mellinOnly_openWord hmel)

/-- Target 1.2 with the decimal literals of . -/
theorem cliqueBound_c68634297_of_marginal_and_residual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr (cliqueBound_c68634297_of_marginal_and_residual hmarg hres)

/-- Target 1.3 with the decimal literals of . -/
theorem cliqueBound_c68634297_of_marginal_and_strictResidual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsStrictResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr (cliqueBound_c68634297_of_marginal_and_strictResidual hmarg hres)

/-- The strict corollary agrees with the earlier endpoint. -/
theorem paleyCliqueConst_lt_c68634297_of_marginal_and_strictResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsStrictResidualMellinOnlyPath) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) := by
  obtain ⟨hle, hlt⟩ := cliqueBound_c68634297_of_marginal_and_strictResidual hmarg hres
  exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr hlt)

end FrozenRow5

end Paley.Arithmetic.Row5ExactFrozen
