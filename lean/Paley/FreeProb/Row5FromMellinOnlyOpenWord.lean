/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row5FromOpenWordOnly
public import Paley.FreeProb.Row5DetRuleAndCenterComplete
public import Paley.FreeProb.Row5DetAndAltOpenPaths
public import Paley.FreeProb.Row5CenteringAndRule
public import Paley.Arithmetic.MellinSealing
public import Paley.FreeProb.Row6AmalgArithmeticBridge
import Mathlib.Tactic

/-!
# Row 5 from `thm:open` on Mellin-only open paths

for the Row 5 amalgamated model (the manuscript lines 1215–1335
and 1552–1562). `Row5FromOpenWordOnly.paleyCliqueConst_lt_c68634297_of_openWord_only` used
`Rows6To23.OpenWordCancellationStmt` (`thm:open`) on every admissible open path. Every path that
the Row 5 argument feeds to `thm:open` is made of deterministic letters and Mellin insertions
`E_{a,b}` only: it has no ordinary insertion `U_{d-1}(V/2)`. This module records that and
restricts the hypothesis accordingly.

* Section 1 (`MellinOnly`): `IsMellinOnlyPath w` (no `.ordinary` letter), the restricted
 hypothesis `MellinOnlyOpenWordCancellationStmt`, and the general restriction
 `OpenWordCancellationOn P` of `thm:open` to the paths satisfying `P`.
* Section 2 (`MellinWords`): every single-Mellin path (`IsSingleMellinPath`, the lifts of the
 Mellin words `T_j(s_p) Φ_{a,b}`) is Mellin-only, so the Mellin marginals follow from
 `MellinOnlyOpenWordCancellationStmt`.
* Section 3 (`CenterLift`): the open-path lift of `lem:center` rebuilt with the extra invariant
 that every path is Mellin-only (`word_lift_mellinOnly`,
 `centeredOpenPathLiftOn_mellinOnly_unconditional`); the lifted letters are non-retained
 deterministic paths and Mellin insertions flanked by stabilizer paths, never ordinary letters.
* Section 4 (`Row5`): **Row 5 (`< 0.68634297`) from `MellinOnlyOpenWordCancellationStmt`
 alone** (`paleyCliqueConst_lt_c68634297_of_mellinOnly_openWord`).
* Section 5 (`SingleMulti`): `countMellin` counts the Mellin insertions. The single-Mellin
 paths are exactly the admissible Mellin-only paths with one insertion
 (`isSingleMellinPath_iff`), and the hypothesis splits as
 `SingleMellinCancellationStmt ∧ MultiMellinCancellationStmt`
 (`mellinOnlyOpenWordCancellationStmt_iff_single_multi`). By cyclicity of the trace the
 single-Mellin part is the terminal case `g E_{a,b}` with `g` deterministic
 (`singleMellinCancellationStmt_iff_terminal`).
* Section 6 (`ThroughTwo`): with no hypothesis, every Mellin word `T_j(s_p) Φ_{a,b}` with
 `0 < a + b ≤ 2` has `|τ_p| ≤ 48 (1 + j + a (a + 2) + b (b + 2)) / √p`
 (`abs_sineCornerTrace_mellinWord_le_through_two`), from
 `MellinMultConv.norm_admissible_marginal_through_two`.
* Section 7 (`Row6`): the Row 6 comparison of `Row6AmalgArithmeticBridge` rerun with the
 unconditional base and deterministic marginals and the Mellin-only inputs, giving
 **Row 6 (`< 0.68030`) from `MellinOnlyOpenWordCancellationStmt` and `Row6ModelEdgeStmt`**
 (`paleyCliqueConst_lt_68030_of_mellinOnly_openWord_and_modelEdge`).

What this module does not do. The existing theorem
`Row5DetRuleAndCenterComplete.centeredOpenPathLiftStmt_unconditional` is a bare existential, so
no statement about the particular combination it constructs can be extracted from it. Section 3
re-runs the same construction (`letter_lift` and the induction of `word_lift`) with the
strengthened path predicate; the combination is the same, the recorded invariant is stronger.

Section 6 is a statement about the sine-corner traces `τ_p(T_j(s_p) Φ_{a,b})`, not about
`openPathNormTrace` of an open path `g E_{a,b}` with `g` in the pair stabilizer. Turning it into
the latter would need the stabilizer paths written in terms of `T_j(s)` on the full torus,
which is not done here; so it does not discharge any part of `SingleMellinCancellationStmt`.
Sections 1 and 5 hold for open paths over every finite field with `q ≡ 1 (mod 4)`, and the
hypothesis is stated over all such fields with characteristic `> 3`; Sections 2–4, 6 and 7
specialize to `ZMod p` for primes `p ≥ 13`, as `Row5FromOpenWordOnly` does.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row5FromMellinOnlyOpenWord

open Paley Paley.Arithmetic Paley.Arithmetic.AppendixAAdmissible
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics Paley.FreeProb.Row5DetRuleAndCenterComplete
open Paley.Tree Paley.FreeProb Paley.FreeProb.Row5SineSpaceModel
open Paley.FreeProb.AmalgamatedCentering Paley.FreeProb.Row5SineDiagonalization
open Paley.FreeProb.Row5FiniteFieldChart Paley.FreeProb.Row5TrueSymbolicBridge
open Paley.FreeProb.Row5DetAndAltOpenPaths Paley.FreeProb.Row5CenteringAndRule
open Paley.FreeProb.Row5FromOpenWordOnly

/-! ## Section 1: Mellin-only open paths and the restricted hypothesis -/

section MellinOnly

/-- An open path with no ordinary insertion: every letter is deterministic or a Mellin
insertion `E_{a,b}`. -/
def IsMellinOnlyPath (w : OpenPath) : Prop := ∀ s ∈ w, ∀ d : ℕ, s ≠ .ordinary d

/-- **`thm:open` restricted to Mellin-only paths.** This is `Rows6To23.OpenWordCancellationStmt`
with the extra hypothesis `IsMellinOnlyPath w`. -/
def MellinOnlyOpenWordCancellationStmt : Prop :=
  ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧
    ∀ (w : OpenPath), IsMellinOnlyPath w ∧ AdmissibleOpenPath w →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1),
      3 < ringChar K →
      |openPathNormTrace K hq w| ≤
        C * C_Q ^ (wordComplexity w) / Real.sqrt (Fintype.card K : ℝ)

/-- `thm:open` restricted to the open paths satisfying `P`. -/
def OpenWordCancellationOn (P : OpenPath → Prop) : Prop :=
  ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧
    ∀ (w : OpenPath), P w →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1),
      3 < ringChar K →
      |openPathNormTrace K hq w| ≤
        C * C_Q ^ (wordComplexity w) / Real.sqrt (Fintype.card K : ℝ)

theorem mellinOnlyOpenWordCancellationStmt_iff :
    MellinOnlyOpenWordCancellationStmt ↔
      OpenWordCancellationOn fun w => IsMellinOnlyPath w ∧ AdmissibleOpenPath w :=
  Iff.rfl

theorem openWordCancellationStmt_iff :
    Rows6To23.OpenWordCancellationStmt ↔ OpenWordCancellationOn AdmissibleOpenPath :=
  Iff.rfl

theorem OpenWordCancellationOn.mono {P Q : OpenPath → Prop} (h : OpenWordCancellationOn P)
    (hQP : ∀ w, Q w → P w) : OpenWordCancellationOn Q := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := h
  exact ⟨C, C_Q, hC, hCQ, fun w hw => hall w (hQP w hw)⟩

/-- The full `thm:open` implies its Mellin-only restriction. -/
theorem mellinOnlyOpenWordCancellationStmt_of_openWord
    (hopen : Rows6To23.OpenWordCancellationStmt) : MellinOnlyOpenWordCancellationStmt :=
  OpenWordCancellationOn.mono hopen fun _ hw => hw.2

theorem isMellinOnlyPath_nil : IsMellinOnlyPath [] := fun _ h => absurd h List.not_mem_nil

theorem IsMellinOnlyPath.append {u v : OpenPath} (hu : IsMellinOnlyPath u)
    (hv : IsMellinOnlyPath v) : IsMellinOnlyPath (u ++ v) := fun s hs => by
  rcases List.mem_append.mp hs with h | h
  exacts [hu s h, hv s h]

theorem IsMellinOnlyPath.left {u v : OpenPath} (h : IsMellinOnlyPath (u ++ v)) :
    IsMellinOnlyPath u := fun s hs => h s (List.mem_append_left _ hs)

theorem IsMellinOnlyPath.right {u v : OpenPath} (h : IsMellinOnlyPath (u ++ v)) :
    IsMellinOnlyPath v := fun s hs => h s (List.mem_append_right _ hs)

theorem isMellinOnlyPath_cons_mellin {a b : ℕ} {w : OpenPath} (hw : IsMellinOnlyPath w) :
    IsMellinOnlyPath (.mellin a b :: w) := fun s hs d => by
  rcases List.mem_cons.mp hs with rfl | h
  · exact fun h => OpenLetter.noConfusion h
  · exact hw s h d

theorem isMellinOnlyPath_cons_det {l : DetLetter} {w : OpenPath} (hw : IsMellinOnlyPath w) :
    IsMellinOnlyPath (.det l :: w) := fun s hs d => by
  rcases List.mem_cons.mp hs with rfl | h
  · exact fun h => OpenLetter.noConfusion h
  · exact hw s h d

/-- A deterministic path has no ordinary letter. -/
theorem isMellinOnlyPath_of_isDetPath {w : OpenPath} (h : IsDetPath w) : IsMellinOnlyPath w :=
  fun s hs d hd => by
    obtain ⟨l, rfl⟩ := h s hs
    exact OpenLetter.noConfusion hd

/-- A single-Mellin path has no ordinary letter. -/
theorem isMellinOnlyPath_of_isSingleMellinPath {w : OpenPath} (h : IsSingleMellinPath w) :
    IsMellinOnlyPath w := by
  obtain ⟨g₁, g₂, a, b, -, h1, h2, rfl⟩ := h
  exact (isMellinOnlyPath_of_isDetPath h1).append
    (isMellinOnlyPath_cons_mellin (isMellinOnlyPath_of_isDetPath h2))

/-- Single-Mellin paths are Mellin-only and admissible. -/
theorem mellinOnly_admissible_of_isSingleMellinPath {w : OpenPath} (h : IsSingleMellinPath w) :
    IsMellinOnlyPath w ∧ AdmissibleOpenPath w :=
  ⟨isMellinOnlyPath_of_isSingleMellinPath h, h.admissible⟩

theorem comboBound_imp {P Q : OpenPath → Prop} (hPQ : ∀ w, P w → Q w) {L : OpenCombo} {W : ℝ}
    {Lc : ℕ} (h : ComboBound P L W Lc) : ComboBound Q L W Lc :=
  ⟨h.1, fun t ht => ⟨hPQ _ (h.2 t ht).1, (h.2 t ht).2⟩⟩

theorem bLift_imp {K : Type} [Field K] [Fintype K] [DecidableEq K] {hq : Fintype.card K % 4 = 1}
    {P Q : OpenPath → Prop} (hPQ : ∀ w, P w → Q w)
    {M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ} {W : ℝ} {Lc : ℕ}
    (h : BLift hq P M W Lc) : BLift hq Q M W Lc := by
  obtain ⟨L, hL, hB⟩ := h
  exact ⟨L, hL, comboBound_imp hPQ hB⟩

end MellinOnly

/-! ## Section 2: Mellin words through Mellin-only paths -/

section MellinWords

/-- Under `thm:open` on the paths satisfying `P`, every sine-corner element lifting to paths
satisfying `Q ⊆ P` of weight `≤ W` and complexity `≤ Lc` has trace at most
`6 W C C_Q^{Lc} / √p`. -/
theorem abs_sineCornerTrace_le_of_on {P Q : OpenPath → Prop} (h : OpenWordCancellationOn P)
    (hQP : ∀ w, Q w → P w) :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ (M : PrimeSineCorner p hp) (W : ℝ) (Lc : ℕ),
        BLift (card_zmod_mod_four p hp) Q M.val W Lc →
        |sineCornerTrace p hp M| ≤ 6 * W * (C * C_Q ^ Lc / Real.sqrt p) := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := h
  refine ⟨C, C_Q, hC, hCQ, fun p _ hp hp13 M W Lc hM => ?_⟩
  obtain ⟨L, hL, hB⟩ := hM
  have hchar : 3 < ringChar (ZMod p) := by rw [ZMod.ringChar_zmod_n]; omega
  have hterm : ∀ t ∈ L, |openPathNormTrace (ZMod p) (card_zmod_mod_four p hp) t.2| ≤
      C * C_Q ^ Lc / Real.sqrt p := by
    intro t ht
    have h := hall t.2 (hQP _ (hB.2 t ht).1) (ZMod p) (card_zmod_mod_four p hp) hchar
    rw [ZMod.card] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hCQ (hB.2 t ht).2) hC.le) (Real.sqrt_nonneg _))
  have hBnn : 0 ≤ C * C_Q ^ Lc / Real.sqrt p := by positivity
  rw [sineCornerTrace_eq_evalLin hp M L hL, abs_mul, abs_of_nonneg torusFactor_nonneg]
  calc torusFactor p * |evalLin _ L| ≤ 6 * (l1Weight L * (C * C_Q ^ Lc / Real.sqrt p)) :=
        mul_le_mul (torusFactor_le_six hp hp13) (abs_evalLin_le _ L _ hterm) (abs_nonneg _)
          (by norm_num)
    _ ≤ 6 * W * (C * C_Q ^ Lc / Real.sqrt p) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB.1 hBnn) (by norm_num)

/-- **The Mellin words lift to Mellin-only admissible paths**: every `T_j(s) Φ_{a,b}` with
`a + b > 0` lifts with weight `≤ 3^j` and complexity `≤ 6 j + a + b + 13` to paths with no
ordinary letter. -/
theorem bLift_mellinWord_mellinOnly {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (j : ℕ) {a b : ℕ} (hab : 0 < a + b) :
    BLift hq (fun w => IsMellinOnlyPath w ∧ AdmissibleOpenPath w)
      (evalChebT (sineCornerS K hq) j * sineCornerMellinPhi K hq a b).val (3 ^ j)
      (6 * j + a + b + 13) :=
  bLift_imp (fun _ hw => mellinOnly_admissible_of_isSingleMellinPath hw) (bLift_mellinWord hq j hab)

/-- **Mellin words from the Mellin-only hypothesis**: every `T_j(s_p) Φ_{a,b}` with
`(a, b) ≠ (0, 0)` has `|τ_p| ≤ 6 · 3^j · C C_Q^{6 j + a + b + 13} / √p`. -/
theorem abs_sineCornerTrace_mellinWord_le_of_mellinOnly
    (hmel : MellinOnlyOpenWordCancellationStmt) :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ j a b : ℕ, 0 < a + b →
        |sineCornerTrace p hp (evalChebT (primeSineCornerS p hp) j *
            sineCornerPhi p hp a b)| ≤
          6 * 3 ^ j * (C * C_Q ^ (6 * j + a + b + 13) / Real.sqrt p) := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ :=
    abs_sineCornerTrace_le_of_on (Q := IsSingleMellinPath) hmel
      fun _ hw => mellinOnly_admissible_of_isSingleMellinPath hw
  exact ⟨C, C_Q, hC, hCQ, fun p _ hp hp13 j a b hab =>
    hall p hp hp13 _ _ _ (bLift_mellinWord (card_zmod_mod_four p hp) j hab)⟩

/-- Mellin marginals against the model from any bound on the Mellin words of the shape of
`abs_sineCornerTrace_mellinWord_le_of_openWord`; `(a, b) = (0, 0)` is the unconditional base
marginal. -/
theorem abs_mel_sub_le_of_mellinWordBound
    (hword : ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ j a b : ℕ, 0 < a + b →
        |sineCornerTrace p hp (evalChebT (primeSineCornerS p hp) j *
            sineCornerPhi p hp a b)| ≤
          6 * 3 ^ j * (C * C_Q ^ (6 * j + a + b + 13) / Real.sqrt p)) :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ g : MelWord,
        |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .mel g) -
          quartetTau (evalLin chebT (melWordExp g))| ≤ C * C_Q ^ g.deg / Real.sqrt p := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := hword
  have hCb := baseC_pos
  have hQ7 : 1 ≤ C_Q ^ 7 := one_le_pow₀ hCQ
  have hQ13 : 1 ≤ C_Q ^ 13 := one_le_pow₀ hCQ
  refine ⟨baseC + 6 * C * C_Q ^ 13, max 12 (3 * C_Q ^ 7), by positivity,
    (by norm_num : (1 : ℝ) ≤ 12).trans (le_max_left _ _), fun p _ hp hp13 g => ?_⟩
  obtain ⟨j, a, b⟩ := g
  have hsq : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < p by omega))
  have hM0 : (0 : ℝ) ≤ max 12 (3 * C_Q ^ 7) ^ (j + a + b) := by positivity
  have hdeg : MelWord.deg (j, (a, b)) = j + a + b := by simp [MelWord.deg, add_assoc]
  rw [hdeg]
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    have hexp : melWordExp (j, (0, 0)) = [(1, j)] := by simp [melWordExp]
    have hev : (primeRow5TrueRealization p hp).evalG .mel (j, (0, 0)) =
        (primeRow5TrueRealization p hp).evalB j := by
      rw [primeRow5TrueRealization_evalG_mel, primeRow5TrueRealization_evalB]
      simp only [sineCornerPhi_zero_zero, mul_one]
    rw [hexp, hev]
    simp only [evalLin_cons, evalLin_nil, one_smul, add_zero]
    refine (abs_base_sub_le_unconditional p hp hp13 j).trans
      (div_le_div_of_nonneg_right ?_ hsq.le)
    have h12 : (12 : ℝ) ^ j ≤ max 12 (3 * C_Q ^ 7) ^ j :=
      pow_le_pow_left₀ (by norm_num) (le_max_left _ _) j
    have h12' : (0 : ℝ) ≤ 12 ^ j := by positivity
    have hx : 0 ≤ 6 * C * C_Q ^ 13 * max 12 (3 * C_Q ^ 7) ^ j := by positivity
    nlinarith
  · have hexp : melWordExp (j, (a, b)) = [] := by
      simp only [melWordExp]
      exact ite_eq_right h0
    rw [hexp, evalLin_nil, map_zero, sub_zero, primeRow5TrueRealization_evalG_mel]
    have hab : 0 < a + b := by omega
    refine (hall p hp hp13 j a b hab).trans ?_
    have h := three_pow_mul_le C_Q hCQ j a b
    have hB : (3 * C_Q ^ 7) ^ (j + a + b) ≤ max 12 (3 * C_Q ^ 7) ^ (j + a + b) :=
      pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
    have hkey : 6 * 3 ^ j * (C * C_Q ^ (6 * j + a + b + 13)) ≤
        (baseC + 6 * C * C_Q ^ 13) * max 12 (3 * C_Q ^ 7) ^ (j + a + b) := by
      rw [pow_add C_Q (6 * j + a + b) 13]
      have hC6 : 0 ≤ 6 * C * C_Q ^ 13 := by positivity
      have h1 := mul_le_mul_of_nonneg_left (h.trans hB) hC6
      nlinarith
    calc 6 * 3 ^ j * (C * C_Q ^ (6 * j + a + b + 13) / Real.sqrt p) =
          6 * 3 ^ j * (C * C_Q ^ (6 * j + a + b + 13)) / Real.sqrt p := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hkey hsq.le

/-- Mellin marginals against the model from the Mellin-only hypothesis. -/
theorem abs_mel_sub_le_of_mellinOnly (hmel : MellinOnlyOpenWordCancellationStmt) :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ g : MelWord,
        |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .mel g) -
          quartetTau (evalLin chebT (melWordExp g))| ≤ C * C_Q ^ g.deg / Real.sqrt p :=
  abs_mel_sub_le_of_mellinWordBound (abs_sineCornerTrace_mellinWord_le_of_mellinOnly hmel)

end MellinWords

/-! ## Section 3: the open-path lift of `lem:center` through Mellin-only paths -/

section CenterLift

/-- `CenteredOpenPathLiftStmt` with the lifted paths required to satisfy `P`. For
`P = AdmissibleOpenPath` it is `CenteredOpenPathLiftStmt` itself. -/
def CenteredOpenPathLiftOn (P : OpenPath → Prop) : Prop :=
  ∃ C₁ C₃ : ℝ, 1 ≤ C₁ ∧ 0 ≤ C₃ ∧ ∃ C₂ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
    ∀ u : List (Sigma row5TrueSymbolicSystem.Gen), IsCyclicallyAlternating u →
      (∀ x ∈ u, NondegLetter x) →
      ∃ L : OpenCombo,
        ComboBound P L (C₁ ^ (u.length + totalDeg row5TrueSymbolicSystem u))
          (C₂ * (u.length + totalDeg row5TrueSymbolicSystem u)) ∧
        |sineCornerTrace p hp (evalCenteredWord (primeRow5TrueRealization p hp) u) -
          torusFactor p * evalLin (openPathNormTrace (ZMod p) (card_zmod_mod_four p hp)) L| ≤
          C₃ * C₁ ^ (u.length + totalDeg row5TrueSymbolicSystem u) / Real.sqrt p

theorem centeredOpenPathLiftStmt_iff :
    CenteredOpenPathLiftStmt ↔ CenteredOpenPathLiftOn AdmissibleOpenPath :=
  Iff.rfl

/-- **`thm:open` on `P` closes `lem:center`** for a lift through paths satisfying `P`. -/
theorem centeredAltWordStmt_of_on {P : OpenPath → Prop} (h : OpenWordCancellationOn P)
    (hlift : CenteredOpenPathLiftOn P) : CenteredAltWordStmt := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := h
  obtain ⟨C₁, C₃, hC₁, hC₃, C₂, hlift⟩ := hlift
  have hB : (1 : ℝ) ≤ C₁ * C_Q ^ C₂ := by
    have := one_le_pow₀ (n := C₂) hCQ
    nlinarith
  refine ⟨C₃ + 6 * C + 1, C₁ * C_Q ^ C₂, by positivity, hB, fun p _ hp hp13 u hu hnd => ?_⟩
  obtain ⟨L, hL, hrem⟩ := hlift p hp hp13 u hu hnd
  set n := u.length + totalDeg row5TrueSymbolicSystem u
  have hchar : 3 < ringChar (ZMod p) := by rw [ZMod.ringChar_zmod_n]; omega
  have hsq : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hterm : ∀ t ∈ L, |openPathNormTrace (ZMod p) (card_zmod_mod_four p hp) t.2| ≤
      C * C_Q ^ (C₂ * n) / Real.sqrt p := by
    intro t ht
    have h := hall t.2 (hL.2 t ht).1 (ZMod p) (card_zmod_mod_four p hp) hchar
    rw [ZMod.card] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hCQ (hL.2 t ht).2) hC.le) hsq)
  have hsum := abs_evalLin_le _ L _ hterm
  set τ := sineCornerTrace p hp (evalCenteredWord (primeRow5TrueRealization p hp) u)
  set Sg := evalLin (openPathNormTrace (ZMod p) (card_zmod_mod_four p hp)) L
  have hTnn : 0 ≤ C * C_Q ^ (C₂ * n) / Real.sqrt p := by positivity
  have h1 : |τ| ≤ |τ - torusFactor p * Sg| + torusFactor p * |Sg| := by
    have e := abs_add_le (τ - torusFactor p * Sg) (torusFactor p * Sg)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg torusFactor_nonneg] at e
    exact e
  have h2 : torusFactor p * |Sg| ≤ 6 * (C₁ ^ n * (C * C_Q ^ (C₂ * n) / Real.sqrt p)) :=
    mul_le_mul (torusFactor_le_six hp hp13)
      (hsum.trans (mul_le_mul_of_nonneg_right hL.1 hTnn)) (abs_nonneg _) (by norm_num)
  have hnum := lift_numerator_le C C₃ C₁ C_Q hC₃ hC₁ hCQ C₂ n
  have hpow : (0 : ℝ) ≤ (C₁ * C_Q ^ C₂) ^ n := pow_nonneg (by linarith) _
  calc |τ| ≤ C₃ * C₁ ^ n / Real.sqrt p + 6 * (C₁ ^ n * (C * C_Q ^ (C₂ * n) / Real.sqrt p)) := by
        linarith
    _ = (C₃ * C₁ ^ n + 6 * (C₁ ^ n * (C * C_Q ^ (C₂ * n)))) / Real.sqrt p := by ring
    _ ≤ (C₃ + 6 * C) * (C₁ * C_Q ^ C₂) ^ n / Real.sqrt p := div_le_div_of_nonneg_right hnum hsq
    _ ≤ (C₃ + 6 * C + 1) * (C₁ * C_Q ^ C₂) ^ n / Real.sqrt p := by
        refine div_le_div_of_nonneg_right ?_ hsq
        nlinarith

/-- Stabilizer paths, non-retained paths and Mellin segments have no ordinary letter. -/
theorem isMellinOnlyPath_of_stabDet {w : OpenPath} (h : StabDet w) : IsMellinOnlyPath w :=
  isMellinOnlyPath_of_isDetPath h.1

theorem isMellinOnlyPath_of_nonRetPath {w : OpenPath} (h : NonRetPath w) :
    IsMellinOnlyPath w :=
  isMellinOnlyPath_of_isDetPath h.1

theorem isMellinOnlyPath_of_melSeg {w : OpenPath} (h : MelSeg w) : IsMellinOnlyPath w := by
  obtain ⟨u, v, a, b, -, hu, hv, rfl⟩ := h
  exact (isMellinOnlyPath_of_stabDet hu).append
    (isMellinOnlyPath_cons_mellin (isMellinOnlyPath_of_stabDet hv))

/-- **Every lifted centered letter is Mellin-only**: a deterministic letter lifts to
non-retained deterministic paths and a Mellin letter to `E_{a,b}` flanked by stabilizer paths. -/
theorem isMellinOnlyPath_of_letterPath {s : Side} {w : OpenPath} (h : LetterPath s w) :
    IsMellinOnlyPath w := by
  cases s with
  | det => exact isMellinOnlyPath_of_nonRetPath h
  | mel => exact isMellinOnlyPath_of_melSeg h

/-- **Lift of an alternating word through Mellin-only paths.** The construction of `word_lift`,
with the invariant that every path of the lift has no ordinary letter. -/
theorem word_lift_mellinOnly (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∀ u : List (Sigma row5TrueSymbolicSystem.Gen), IsAlternating u → (∀ x ∈ u, NondegLetter x) →
      ∃ L : OpenCombo,
        ComboBound (fun w => PathOK u w ∧ IsMellinOnlyPath w) L
          (3 ^ totalDeg row5TrueSymbolicSystem u)
          (13 * (u.length + totalDeg row5TrueSymbolicSystem u) + 3) ∧
        Near (torusExt (evalCenteredWord (primeRow5TrueRealization p hp) u).val)
          (evalCombo (ZMod p) (card_zmod_mod_four p hp) L)
          (((u.length + totalDeg row5TrueSymbolicSystem u : ℕ) : ℝ) *
            betaC ^ (u.length + totalDeg row5TrueSymbolicSystem u)) ∧
        Quartet.matOpNormLe (evalCombo (ZMod p) (card_zmod_mod_four p hp) L)
          (betaC ^ (u.length + totalDeg row5TrueSymbolicSystem u))
  | [], _, _ => by
    set hq := card_zmod_mod_four p hp
    change ∃ L : OpenCombo, ComboBound (fun w => PathOK [] w ∧ IsMellinOnlyPath w) L (3 ^ 0)
        (13 * 0 + 3) ∧
      Near (torusExt (evalCenteredWord (primeRow5TrueRealization p hp) []).val)
        (evalCombo (ZMod p) hq L) (((0 : ℕ) : ℝ) * betaC ^ 0) ∧
      Quartet.matOpNormLe (evalCombo (ZMod p) hq L) (betaC ^ 0)
    simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add]
    have hB : ComboBound StabDet (compressCombo sineCombo) 1 3 :=
      ComboBound.compress_stab comboBound_sine_stab
    refine ⟨compressCombo sineCombo, ⟨hB.1, fun t ht =>
      ⟨⟨⟨admissible_det_tail (hB.2 t ht).1.1, fun h => by simp at h⟩,
        isMellinOnlyPath_of_stabDet (hB.2 t ht).1⟩, (hB.2 t ht).2⟩⟩, ?_, ?_⟩
    · have e : torusExt (evalCenteredWord (primeRow5TrueRealization p hp) []).val =
          evalCombo (ZMod p) hq (compressCombo sineCombo) := by
        change torusExt (sineProj (ZMod p) _) = _
        rw [sineProj_eq_torusRestrict hq, torusExt_torusRestrict_evalCombo]
      rw [e]
      exact Near.of_eq rfl
    · exact matOpNormLe_evalCombo_det hq
        ⟨hB.1, fun t ht => ⟨(hB.2 t ht).1.1, (hB.2 t ht).2⟩⟩
  | x :: u, halt, hnd => by
    set hq := card_zmod_mod_four p hp
    obtain ⟨Lx, hxB, hxN, hxT, hxE⟩ := letter_lift p hp x (hnd x List.mem_cons_self)
    obtain ⟨L', hB', hN', hE'⟩ := word_lift_mellinOnly p hp u (isAlternating_tail halt)
      (fun y hy => hnd y (List.mem_cons_of_mem _ hy))
    set δ := row5TrueSymbolicSystem.degG x.1 x.2
    set n' := u.length + totalDeg row5TrueSymbolicSystem u
    have hn : (x :: u).length + totalDeg row5TrueSymbolicSystem (x :: u) = n' + (δ + 1) := by
      rw [List.length_cons, totalDeg_cons]
      omega
    refine ⟨comboMul Lx L', ?_, ?_, ?_⟩
    · have h := hxB.mul (R := fun w => PathOK (x :: u) w ∧ IsMellinOnlyPath w)
        (fun q r hq hr => ⟨pathOK_cons halt hq hr.1,
          (isMellinOnlyPath_of_letterPath hq).append hr.2⟩) hB'
      refine h.mono (le_of_eq ?_) (le_of_eq ?_)
      · rw [totalDeg_cons, pow_add]
      · rw [hn]
        omega
    · have e1 : torusExt (evalCenteredWord (primeRow5TrueRealization p hp) (x :: u)).val =
          torusExt (evalCentered (primeRow5TrueRealization p hp) x.1 x.2).val *
            torusExt (evalCenteredWord (primeRow5TrueRealization p hp) u).val := by
        rw [← torusExt_mul, ← SineCorner.val_mul]
        rfl
      rw [e1, evalCombo_comboMul]
      have h1 := hN'.mul_left hxT
      have h2 := hxN.mul_right hE'
      refine (h1.trans h2).mono ?_
      rw [hn, show betaC ^ (n' + (δ + 1)) = betaC ^ n' * betaC ^ (δ + 1) from pow_add _ _ _]
      push_cast
      have hb1 : (0 : ℝ) ≤ betaC ^ n' := by positivity
      have hb2 : (0 : ℝ) ≤ betaC ^ (δ + 1) := by positivity
      have hδ : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
      nlinarith [mul_nonneg hb1 hb2, mul_nonneg (mul_nonneg hb1 hb2) hδ]
    · rw [evalCombo_comboMul, hn, pow_add, mul_comm (betaC ^ n')]
      exact Quartet.matOpNormLe_mul hxE hE'

/-- **`lem:center` in open-path form through Mellin-only admissible paths, unconditionally.**
The lift of `centeredOpenPathLiftStmt_unconditional`, with the invariant that no lifted path
carries an ordinary letter: weight `≤ (2β)^n`, complexity `≤ 16 n`, trace remainder
`≤ 6 (2β)^n / √p`, `β = 2^{13}`. -/
theorem centeredOpenPathLiftOn_mellinOnly_unconditional :
    CenteredOpenPathLiftOn fun w => IsMellinOnlyPath w ∧ AdmissibleOpenPath w := by
  refine ⟨2 * betaC, 6, by norm_num [betaC], by norm_num, 16, fun p _ hp hp13 u hu hnd => ?_⟩
  set hq := card_zmod_mod_four p hp
  set n := u.length + totalDeg row5TrueSymbolicSystem u
  obtain ⟨L, hB, hN, -⟩ := word_lift_mellinOnly p hp u hu.1 hnd
  have hlen := hu.two_le_length
  have hn2 : 2 ≤ n := by simp only [n]; omega
  have hmel : ∃ x ∈ u, x.1 = Side.mel := by
    obtain ⟨a, mid, b, rfl, hab⟩ := hu.2
    by_cases ha : a.1 = Side.mel
    · exact ⟨a, List.mem_cons_self, ha⟩
    · refine ⟨b, by simp, ?_⟩
      cases h : b.1 <;> cases h' : a.1 <;> simp_all
  have hhead : ∃ s, u.head?.map Sigma.fst = some s := by
    cases u with
    | nil => simp at hlen
    | cons y u => exact ⟨y.1, rfl⟩
  refine ⟨L, ⟨hB.1.trans ?_, fun t ht => ⟨⟨(hB.2 t ht).1.2, (hB.2 t ht).1.1.2 hmel, ?_⟩, ?_⟩⟩,
    ?_⟩
  · have h1 : (3 : ℝ) ^ totalDeg row5TrueSymbolicSystem u ≤ 3 ^ n :=
      pow_le_pow_right₀ (by norm_num) (by simp only [n]; omega)
    exact h1.trans (pow_le_pow_left₀ (by norm_num) (by norm_num [betaC]) n)
  · obtain ⟨s, hs⟩ := hhead
    have h1 := (hB.2 t ht).1.1.1
    rw [hs] at h1
    cases s with
    | det => exact h1 none [] (Or.inl rfl)
    | mel => exact h1 none [] (Or.inl rfl)
  · exact (hB.2 t ht).2.trans (by omega)
  · have hU : (0 : ℝ) < Fintype.card (ZMod p)ˣ := Nat.cast_pos.mpr Fintype.card_pos
    have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < p by omega))
    have hcard := sqrt_le_card_units p hp13
    have hR := RemBound.abs_trace_le hN
    set T := torusExt (evalCenteredWord (primeRow5TrueRealization p hp) u).val
    have e : sineCornerTrace p hp (evalCenteredWord (primeRow5TrueRealization p hp) u) -
        torusFactor p * evalLin (openPathNormTrace (ZMod p) hq) L =
        torusFactor p * ((T - evalCombo (ZMod p) hq L).trace / (Fintype.card (ZMod p)ˣ : ℝ)) := by
      rw [sineCornerTrace_eq_torusFactor_mul, ← trace_evalCombo_div, Matrix.trace_sub, sub_div,
        mul_sub]
    rw [e, abs_mul, abs_of_nonneg torusFactor_nonneg, abs_div, abs_of_pos hU]
    have hn2' : ((n : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    have hβ : (0 : ℝ) ≤ betaC ^ n := by positivity
    have hW : ((n : ℕ) : ℝ) * betaC ^ n ≤ (2 * betaC) ^ n := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hn2' hβ
    have h6 := torusFactor_le_six hp hp13
    have hfrac : |(T - evalCombo (ZMod p) hq L).trace| / (Fintype.card (ZMod p)ˣ : ℝ) ≤
        (2 * betaC) ^ n / Real.sqrt p := by
      refine (div_le_div_of_nonneg_right (hR.trans hW) hU.le).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) hsq hcard
    calc torusFactor p * (|(T - evalCombo (ZMod p) hq L).trace| / (Fintype.card (ZMod p)ˣ : ℝ))
        ≤ 6 * ((2 * betaC) ^ n / Real.sqrt p) :=
          mul_le_mul h6 hfrac (by positivity) (by norm_num)
      _ = 6 * (2 * betaC) ^ n / Real.sqrt p := by ring

/-- The Mellin-only lift is in particular an admissible lift: it recovers
`centeredOpenPathLiftStmt_unconditional`. -/
theorem centeredOpenPathLiftStmt_of_mellinOnly : CenteredOpenPathLiftStmt := by
  obtain ⟨C₁, C₃, h1, h3, C₂, h⟩ := centeredOpenPathLiftOn_mellinOnly_unconditional
  refine ⟨C₁, C₃, h1, h3, C₂, fun p _ hp hp13 u hu hnd => ?_⟩
  obtain ⟨L, hL, hrem⟩ := h p hp hp13 u hu hnd
  exact ⟨L, comboBound_imp (fun _ hw => hw.2) hL, hrem⟩

/-- **Centered alternating words from the Mellin-only hypothesis.** -/
theorem centeredAltWordStmt_of_mellinOnly (hmel : MellinOnlyOpenWordCancellationStmt) :
    CenteredAltWordStmt :=
  centeredAltWordStmt_of_on hmel centeredOpenPathLiftOn_mellinOnly_unconditional

end CenterLift

/-! ## Section 4: Row 5 from the Mellin-only hypothesis -/

section Row5

/-- **Row 5 (`0.68634297`, beating Hanson–Petridis) from `thm:open` on Mellin-only paths.**
Base and deterministic marginals hold with no hypothesis (`abs_base_sub_le_unconditional`,
`abs_det_sub_le_unconditional`). The Mellin marginals lift to single-Mellin paths and the
centered alternating words to non-retained deterministic paths and stabilizer-flanked Mellin
insertions, so neither lift contains an ordinary letter, and
`MellinOnlyOpenWordCancellationStmt` is the only hypothesis. -/
theorem paleyCliqueConst_lt_c68634297_of_mellinOnly_openWord
    (hmel : MellinOnlyOpenWordCancellationStmt) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) := by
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
  refine Row5ModelRealization.paleyCliqueConst_lt_c68634297_of_pure_finiteField_marginals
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

end Row5

/-! ## Section 5: single-Mellin and multi-Mellin paths -/

section SingleMulti

/-- Whether a letter is a Mellin insertion. -/
def isMellinLetter : OpenLetter → Bool
  | .mellin _ _ => true
  | _ => false

/-- The number of Mellin insertions in an open path. -/
def countMellin (w : OpenPath) : ℕ := w.countP isMellinLetter

theorem countMellin_append (u v : OpenPath) :
    countMellin (u ++ v) = countMellin u + countMellin v := List.countP_append

theorem countMellin_of_isDetPath {w : OpenPath} (h : IsDetPath w) : countMellin w = 0 := by
  refine List.countP_eq_zero.mpr fun s hs => ?_
  obtain ⟨l, rfl⟩ := h s hs
  simp [isMellinLetter]

theorem countMellin_cons_mellin (a b : ℕ) (w : OpenPath) :
    countMellin (.mellin a b :: w) = countMellin w + 1 := by
  simp [countMellin, List.countP_cons, isMellinLetter]

theorem countMellin_cons_det (l : DetLetter) (w : OpenPath) :
    countMellin (.det l :: w) = countMellin w := by
  simp [countMellin, isMellinLetter]

/-- An admissible Mellin-only path has at least one Mellin insertion. -/
theorem one_le_countMellin {w : OpenPath} (hm : IsMellinOnlyPath w)
    (ha : AdmissibleOpenPath w) : 1 ≤ countMellin w := by
  obtain ⟨s, hs, hi⟩ := ha.1
  refine List.countP_pos_iff.mpr ⟨s, hs, ?_⟩
  cases s with
  | det l => simp [OpenLetter.isInsertion] at hi
  | ordinary d => exact absurd rfl (hm _ hs d)
  | mellin a b => rfl

/-- A Mellin-only path with no Mellin insertion is deterministic. -/
theorem isDetPath_of_countMellin_eq_zero :
    ∀ {w : OpenPath}, IsMellinOnlyPath w → countMellin w = 0 → IsDetPath w
  | [], _, _ => isDetPath_nil
  | .det l :: w, hm, hc => by
    rw [countMellin_cons_det] at hc
    have h := isDetPath_of_countMellin_eq_zero (fun s hs => hm s (List.mem_cons_of_mem _ hs)) hc
    exact isDetPath_append (u := [.det l]) (isDetPath_singleton l) h
  | .ordinary d :: _, hm, _ => absurd rfl (hm _ List.mem_cons_self d)
  | .mellin a b :: w, _, hc => by
    rw [countMellin_cons_mellin] at hc
    omega

/-- A Mellin-only path with exactly one Mellin insertion is `g₁ E_{a,b} g₂` with `g₁, g₂`
deterministic. -/
theorem exists_split_of_countMellin_eq_one :
    ∀ {w : OpenPath}, IsMellinOnlyPath w → countMellin w = 1 →
      ∃ g₁ g₂ : OpenPath, ∃ a b : ℕ, IsDetPath g₁ ∧ IsDetPath g₂ ∧
        w = g₁ ++ OpenLetter.mellin a b :: g₂
  | [], _, hc => by simp [countMellin] at hc
  | .det l :: w, hm, hc => by
    rw [countMellin_cons_det] at hc
    obtain ⟨g₁, g₂, a, b, h1, h2, rfl⟩ :=
      exists_split_of_countMellin_eq_one (fun s hs => hm s (List.mem_cons_of_mem _ hs)) hc
    exact ⟨.det l :: g₁, g₂, a, b, isDetPath_append (u := [.det l]) (isDetPath_singleton l) h1,
      h2, rfl⟩
  | .ordinary d :: _, hm, _ => absurd rfl (hm _ List.mem_cons_self d)
  | .mellin a b :: w, hm, hc => by
    rw [countMellin_cons_mellin] at hc
    exact ⟨[], w, a, b, isDetPath_nil,
      isDetPath_of_countMellin_eq_zero (fun s hs => hm s (List.mem_cons_of_mem _ hs))
        (by omega), rfl⟩

/-- **The single-Mellin paths are exactly the admissible Mellin-only paths with one Mellin
insertion.** -/
theorem isSingleMellinPath_iff {w : OpenPath} :
    IsSingleMellinPath w ↔
      IsMellinOnlyPath w ∧ AdmissibleOpenPath w ∧ countMellin w = 1 := by
  constructor
  · intro h
    refine ⟨isMellinOnlyPath_of_isSingleMellinPath h, h.admissible, ?_⟩
    obtain ⟨g₁, g₂, a, b, -, h1, h2, rfl⟩ := h
    rw [countMellin_append, countMellin_cons_mellin, countMellin_of_isDetPath h1,
      countMellin_of_isDetPath h2]
  · rintro ⟨hm, ha, hc⟩
    obtain ⟨g₁, g₂, a, b, h1, h2, rfl⟩ := exists_split_of_countMellin_eq_one hm hc
    have hadm := ha.2
    rw [admissibleFrom_detPath_append h1, List.nil_append] at hadm
    exact ⟨g₁, g₂, a, b, hadm.1, h1, h2, rfl⟩

/-- `thm:open` on the admissible Mellin-only paths with exactly one Mellin insertion. -/
def SingleMellinCancellationStmt : Prop :=
  OpenWordCancellationOn fun w =>
    IsMellinOnlyPath w ∧ AdmissibleOpenPath w ∧ countMellin w = 1

/-- `thm:open` on the admissible Mellin-only paths with at least two Mellin insertions, each
gap between consecutive insertions leaving the pair stabilizer `⟨U, d₀, R_j⟩`. -/
def MultiMellinCancellationStmt : Prop :=
  OpenWordCancellationOn fun w =>
    IsMellinOnlyPath w ∧ AdmissibleOpenPath w ∧ 2 ≤ countMellin w

theorem singleMellinCancellationStmt_iff :
    SingleMellinCancellationStmt ↔ OpenWordCancellationOn IsSingleMellinPath := by
  unfold SingleMellinCancellationStmt
  simp only [← isSingleMellinPath_iff]

/-- **The Mellin-only hypothesis splits into its single-Mellin and multi-Mellin parts.** -/
theorem mellinOnlyOpenWordCancellationStmt_of_single_multi
    (h₁ : SingleMellinCancellationStmt) (h₂ : MultiMellinCancellationStmt) :
    MellinOnlyOpenWordCancellationStmt := by
  obtain ⟨C, Q, hC, hQ, hall⟩ := h₁
  obtain ⟨C', Q', hC', hQ', hall'⟩ := h₂
  refine ⟨C + C', max Q Q', by positivity, hQ.trans (le_max_left _ _),
    fun w ⟨hm, ha⟩ K _ _ _ hq hchar => ?_⟩
  have hs : 0 ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_nonneg _
  have hQQ : Q ^ wordComplexity w ≤ max Q Q' ^ wordComplexity w :=
    pow_le_pow_left₀ (by linarith) (le_max_left _ _) _
  have hQQ' : Q' ^ wordComplexity w ≤ max Q Q' ^ wordComplexity w :=
    pow_le_pow_left₀ (by linarith) (le_max_right _ _) _
  have hM0 : (0 : ℝ) ≤ max Q Q' ^ wordComplexity w :=
    pow_nonneg ((zero_le_one.trans hQ).trans (le_max_left _ _)) _
  rcases (one_le_countMellin hm ha).eq_or_lt with h1 | h2
  · refine (hall w ⟨hm, ha, h1.symm⟩ K hq hchar).trans (div_le_div_of_nonneg_right ?_ hs)
    nlinarith [mul_le_mul_of_nonneg_left hQQ hC.le]
  · refine (hall' w ⟨hm, ha, h2⟩ K hq hchar).trans (div_le_div_of_nonneg_right ?_ hs)
    nlinarith [mul_le_mul_of_nonneg_left hQQ' hC'.le]

theorem mellinOnlyOpenWordCancellationStmt_iff_single_multi :
    MellinOnlyOpenWordCancellationStmt ↔
      SingleMellinCancellationStmt ∧ MultiMellinCancellationStmt :=
  ⟨fun h => ⟨OpenWordCancellationOn.mono h fun _ hw => ⟨hw.1, hw.2.1⟩,
      OpenWordCancellationOn.mono h fun _ hw => ⟨hw.1, hw.2.1⟩⟩,
    fun h => mellinOnlyOpenWordCancellationStmt_of_single_multi h.1 h.2⟩

/-- Cyclicity of the trace: a single-Mellin path `g₁ E_{a,b} g₂` has the same normalized trace
as `g₂ g₁ E_{a,b}`. -/
theorem openPathNormTrace_rotate {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (g₁ g₂ : OpenPath) (s : OpenLetter) :
    openPathNormTrace K hq (g₁ ++ s :: g₂) = openPathNormTrace K hq (g₂ ++ g₁ ++ [s]) := by
  unfold openPathNormTrace
  congr 1
  rw [← List.singleton_append, evalOpenPath_append, evalOpenPath_append, evalOpenPath_append,
    evalOpenPath_append, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc]

theorem wordComplexity_rotate (g₁ g₂ : OpenPath) (s : OpenLetter) :
    wordComplexity (g₂ ++ g₁ ++ [s]) = wordComplexity (g₁ ++ s :: g₂) := by
  simp only [wordComplexity_append, wordComplexity_cons, wordComplexity_nil]
  omega

/-- `thm:open` on the deterministic words followed by one Mellin insertion. -/
def TerminalMellinCancellationStmt : Prop :=
  ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧
    ∀ (g : OpenPath) (a b : ℕ), IsDetPath g → 0 < a + b →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1),
      3 < ringChar K →
      |openPathNormTrace K hq (g ++ [.mellin a b])| ≤
        C * C_Q ^ (wordComplexity (g ++ [.mellin a b])) / Real.sqrt (Fintype.card K : ℝ)

/-- **By cyclicity, the single-Mellin part is the terminal case `g E_{a,b}`.** -/
theorem singleMellinCancellationStmt_iff_terminal :
    SingleMellinCancellationStmt ↔ TerminalMellinCancellationStmt := by
  rw [singleMellinCancellationStmt_iff]
  constructor
  · rintro ⟨C, Q, hC, hQ, hall⟩
    refine ⟨C, Q, hC, hQ, fun g a b hg hab => hall _ ⟨g, [], a, b, hab, hg, isDetPath_nil, rfl⟩⟩
  · rintro ⟨C, Q, hC, hQ, hall⟩
    refine ⟨C, Q, hC, hQ, fun w hw K _ _ _ hq hchar => ?_⟩
    obtain ⟨g₁, g₂, a, b, hab, h1, h2, rfl⟩ := hw
    rw [openPathNormTrace_rotate, ← wordComplexity_rotate g₁ g₂]
    exact hall (g₂ ++ g₁) a b (isDetPath_append h2 h1) hab K hq hchar

end SingleMulti

/-! ## Section 6: the Mellin words with `a + b ≤ 2`, unconditionally -/

section ThroughTwo

attribute [local instance] Row5SineDiagonalization.mulCharFintype
  Row5SineDiagonalization.mulCharDecEq

/-- `lem:marginal` through total Legendre degree two, with constant `48`
(`MellinMultConv.norm_admissible_marginal_through_two`), in the form of `margAvg`. -/
theorem norm_margAvg_le_through_two {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (hne : (admChars K).Nonempty) (m n : ℕ) (σ : ℤ)
    (h : m ≠ 0 ∨ n ≠ 0 ∨ σ ≠ 0) (hmn : m + n ≤ 2) :
    ‖margAvg hq m n σ‖ ≤ 48 * ((m + 1 : ℝ) * (n + 1 : ℝ) *
      (1 + |(σ : ℝ)| + (m : ℝ) * (m + 2) + (n : ℝ) * (n + 2))) /
        Real.sqrt (Fintype.card K : ℝ) :=
  MellinMultConv.norm_admissible_marginal_through_two hq m n σ h hmn hne

/-- **The joint trace marginal `avg_η T_j(λ(η)) Φ_{a,b}(η)` for `a + b ≤ 2`, unconditionally**,
for every `j`, over every finite field with `q ≡ 1 (mod 4)`. -/
theorem abs_mean_chebT_phiMult_le_through_two {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (j a b : ℕ) (hjab : j ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0)
    (hab : a + b ≤ 2) :
    |((admChars K).card : ℝ)⁻¹ * ∑ η ∈ admChars K,
        (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (sMult hq η) * phiMult hq a b η| ≤
      48 * (1 + (j : ℝ) + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) /
        Real.sqrt (Fintype.card K : ℝ) := by
  have hsq : 0 ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_nonneg _
  by_cases hne : (admChars K).Nonempty
  · set Bd : ℝ := 48 * (((a : ℝ) + 1) * ((b : ℝ) + 1) *
        (1 + (j : ℝ) + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2))) /
        Real.sqrt (Fintype.card K : ℝ) with hBd
    have hjz : |((j : ℤ) : ℝ)| = (j : ℝ) := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg j)
    have hjz' : |((-(j : ℤ) : ℤ) : ℝ)| = (j : ℝ) := by
      rw [Int.cast_neg, abs_neg, hjz]
    have hba : b + a ≤ 2 := by omega
    have h1 : ‖margAvg hq a b j‖ ≤ Bd := by
      refine (norm_margAvg_le_through_two hq hne a b j (by omega) hab).trans_eq ?_
      rw [hjz]
    have h2 : ‖margAvg hq a b (-j)‖ ≤ Bd := by
      refine (norm_margAvg_le_through_two hq hne a b (-j) (by omega) hab).trans_eq ?_
      rw [hjz']
    have h3 : ‖margAvg hq b a j‖ ≤ Bd := by
      refine (norm_margAvg_le_through_two hq hne b a j (by omega) hba).trans_eq ?_
      rw [hjz, hBd]
      ring
    have h4 : ‖margAvg hq b a (-j)‖ ≤ Bd := by
      refine (norm_margAvg_le_through_two hq hne b a (-j) (by omega) hba).trans_eq ?_
      rw [hjz', hBd]
      ring
    have hD : (0 : ℝ) < 4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by positivity
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_mean_chebT_phiMult hq j a b, norm_mul,
      norm_inv]
    have hnorm : ‖(4 * (((a : ℂ) + 1) * ((b : ℂ) + 1)))‖ =
        4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by
      rw [show (4 * (((a : ℂ) + 1) * ((b : ℂ) + 1))) =
          ((4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
    rw [hnorm]
    have hsum : ‖margAvg hq a b j + margAvg hq a b (-j) + margAvg hq b a j +
        margAvg hq b a (-j)‖ ≤ 4 * Bd := by
      have e1 := norm_add_le (margAvg hq a b j + margAvg hq a b (-j) + margAvg hq b a j)
        (margAvg hq b a (-j))
      have e2 := norm_add_le (margAvg hq a b j + margAvg hq a b (-j)) (margAvg hq b a j)
      have e3 := norm_add_le (margAvg hq a b j) (margAvg hq a b (-j))
      linarith
    calc (4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)))⁻¹ * ‖_‖ ≤
          (4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)))⁻¹ * (4 * Bd) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 48 * (1 + (j : ℝ) + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) /
          Real.sqrt (Fintype.card K : ℝ) := by
        rw [hBd]
        field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero, abs_zero]
    positivity

/-- **The Mellin words `T_j(s_p) Φ_{a,b}` with `0 < a + b ≤ 2` have
`|τ_p| ≤ 48 (1 + j + a (a + 2) + b (b + 2)) / √p`, with no hypothesis**, for every `j`: the
base times Mellin marginals `(a, b) ∈ {(1,0), (0,1), (2,0), (1,1), (0,2)}` are
`norm_admissible_marginal_through_two`. -/
theorem abs_sineCornerTrace_mellinWord_le_through_two (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (j a b : ℕ) (hab0 : 0 < a + b) (hab : a + b ≤ 2) :
    |sineCornerTrace p hp (evalChebT (primeSineCornerS p hp) j * sineCornerPhi p hp a b)| ≤
      48 * (1 + (j : ℝ) + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) / Real.sqrt p := by
  have h := sineCornerTrace_primeRow5TrueRealization_mel (p := p) hp (j, (a, b))
  rw [primeRow5TrueRealization_evalG_mel] at h
  rw [h, ← sqrt_card_zmod p]
  exact abs_mean_chebT_phiMult_le_through_two (card_zmod_mod_four p hp) j a b (by omega) hab

end ThroughTwo

/-! ## Section 7: Row 6 from the Mellin-only hypothesis and the model edge -/

section Row6

open Paley.FreeProb.Row5AmalgFreeProduct Paley.FreeProb.Row5ModelRealization
open Paley.FreeProb.Rows6And8And10ChartBridge Paley.FreeProb.Row6AmalgArithmeticBridge

theorem le_mul_four {a b c d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    a ≤ a * b * c * d ∧ b ≤ a * b * c * d ∧ c ≤ a * b * c * d ∧ d ≤ a * b * c * d ∧
      1 ≤ a * b * c * d := by
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have habc : 1 ≤ a * b * c := one_le_mul_of_one_le_of_one_le hab hc
  have h1 : a ≤ a * b := le_mul_of_one_le_right (by linarith) hb
  have h2 : b ≤ a * b := le_mul_of_one_le_left (by linarith) ha
  have h3 : a * b ≤ a * b * c := le_mul_of_one_le_right (by linarith) hc
  have h4 : c ≤ a * b * c := le_mul_of_one_le_left (by linarith) hab
  have h5 : a * b * c ≤ a * b * c * d := le_mul_of_one_le_right (by linarith) hd
  have h6 : d ≤ a * b * c * d := le_mul_of_one_le_left (by linarith) habc
  exact ⟨by linarith, by linarith, by linarith, h6, by linarith⟩

/-- **Moment comparison for Row 6 from marginal bounds.** The proof of
`Row6AmalgArithmeticBridge.row6_moment_comparison`, with the base, deterministic and Mellin
marginals and the centered alternating words taken as hypotheses in exponential form. -/
theorem row6_moment_comparison_of_bounds
    (hb : ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ k : ℕ, |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalB k) -
        quartetTau (chebT k)| ≤ C * C_Q ^ k / Real.sqrt p)
    (hd : ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ w : DetWord, |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .det w) -
        quartetTau (evalLin chebT (detExpOfInner detInnerExp w))| ≤
          C * C_Q ^ w.deg / Real.sqrt p)
    (hm : ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ g : MelWord, |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .mel g) -
        quartetTau (evalLin chebT (melWordExp g))| ≤ C * C_Q ^ g.deg / Real.sqrt p)
    (hcenter : CenteredAltWordStmt) :
    ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ j : ℕ, |6 * sineCornerTrace p hp (row6Op (primeRow5TrueRealization p hp) ^ j) -
        6 * amalgTrace (row6Op row5AmalgTrueRealization ^ j)| ≤ C * B ^ j / Real.sqrt p := by
  obtain ⟨Cb, Qb, hCb, hQb, hb⟩ := hb
  obtain ⟨Cd, Qd, hCd, hQd, hd⟩ := hd
  obtain ⟨Cm, Qm, hCm, hQm, hm⟩ := hm
  obtain ⟨Ca, Qa, hCa, hQa, ha⟩ := abs_trace_centeredWord_le hcenter
  obtain ⟨hbB, hdB, hmB, haB, hB1⟩ := le_mul_four hQb hQd hQm hQa
  set B₀ : ℝ := Qb * Qd * Qm * Qa with hB₀
  set Cs : ℝ := Cb + Cm + Cd + Ca with hCs
  have hB7 : (1 : ℝ) ≤ 3000 * B₀ ^ 7 := by
    have := one_le_pow₀ (n := 7) hB1
    linarith
  have hCs0 : 0 < Cs := by rw [hCs]; positivity
  clear_value B₀ Cs
  refine ⟨36 * Cs, 3000 * B₀ ^ 7, by linarith, hB7, fun p _ hp hp13 j => ?_⟩
  set Rq := primeRow5TrueRealization p hp
  set Rm := row5AmalgTrueRealization
  set ε : ℝ := Cs * B₀ ^ (7 * j) / Real.sqrt p with hε
  have hε0 : 0 ≤ ε :=
    div_nonneg (mul_nonneg hCs0.le (pow_nonneg (by linarith) _)) (Real.sqrt_nonneg _)
  have hword : ∀ w : Fin j → Fin 3,
      |sineCornerTrace p hp (evalRaw Rq (row6SymList (List.ofFn w))) -
        amalgTrace (evalRaw Rm (row6SymList (List.ofFn w)))| ≤ 6 * 1000 ^ j * ε := by
    intro w
    set u := row6SymList (List.ofFn w)
    have hlen : u.length ≤ 3 * j := by
      simpa only [List.length_ofFn] using row6SymList_length_le (List.ofFn w)
    have hdeg : totalDeg row5TrueSymbolicSystem u ≤ 4 * j := by
      simpa only [List.length_ofFn] using row6SymList_totalDeg_le (List.ofFn w)
    have hcmp := abs_trace_sub_model_le_of_marginal_and_alt Rq (sineCornerTrace p hp)
      (sineCornerTrace_tracial p hp) Rm amalgTrace row5Amalg_tracial row5Amalg_hmod_single
      row5Amalg_hmod_free u hε0 hε0
      (fun k hk => by
        rw [amalgTrace_apply, row5Amalg_trace_evalB]
        have hk' : k ≤ 7 * j := (hk.trans hdeg).trans (by omega)
        exact (hb p hp hp13 k).trans
          (div_sqrt_le_of_pow_le p (by linarith) hCb.le (by linarith) hbB hB1 hk'))
      (fun s g hg => by
        rw [amalgTrace_apply, row5Amalg_trace_evalG]
        cases s with
        | det =>
          have hg' : DetWord.deg g ≤ 7 * j := (hg.trans hdeg).trans (by omega)
          exact (hd p hp hp13 g).trans
            (div_sqrt_le_of_pow_le p (by linarith) hCd.le (by linarith) hdB hB1 hg')
        | mel =>
          have hg' : MelWord.deg g ≤ 7 * j := (hg.trans hdeg).trans (by omega)
          exact (hm p hp hp13 g).trans
            (div_sqrt_le_of_pow_le p (by linarith) hCm.le (by linarith) hmB hB1 hg'))
      (fun v hv hlv hdv => by
        have hn : v.length + totalDeg row5TrueSymbolicSystem v ≤ 7 * j := by omega
        exact (ha p hp hp13 v hv).trans
          (div_sqrt_le_of_pow_le p (by linarith) hCa.le (by linarith) haB hB1 hn))
    refine hcmp.trans ?_
    have h10 : (10 : ℝ) ^ u.length ≤ 1000 ^ j := by
      calc (10 : ℝ) ^ u.length ≤ 10 ^ (3 * j) := pow_le_pow_right₀ (by norm_num) hlen
        _ = 1000 ^ j := by rw [pow_mul]; norm_num
    nlinarith
  rw [row6Op_pow, row6Op_pow, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ w : Fin j → Fin 3,
      |6 * sineCornerTrace p hp (((List.ofFn w).map row6Coeff).prod •
          evalRaw Rq (row6SymList (List.ofFn w))) -
        6 * amalgTrace (((List.ofFn w).map row6Coeff).prod •
          evalRaw Rm (row6SymList (List.ofFn w)))| ≤ 6 * (6 * 1000 ^ j * ε) := by
    intro w
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hc := abs_prod_row6Coeff_le_one (List.ofFn w)
    have hw := hword w
    have h0 : 0 ≤ |sineCornerTrace p hp (evalRaw Rq (row6SymList (List.ofFn w))) -
        amalgTrace (evalRaw Rm (row6SymList (List.ofFn w)))| := abs_nonneg _
    have hc0 := abs_nonneg ((List.ofFn w).map row6Coeff).prod
    nlinarith
  refine (Finset.sum_le_sum fun w _ => hterm w).trans_eq ?_
  have e : (3000 * B₀ ^ 7) ^ j = (3 : ℝ) ^ j * 1000 ^ j * B₀ ^ (7 * j) := by
    rw [mul_pow, ← pow_mul, show (3000 : ℝ) = 3 * 1000 by norm_num, mul_pow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, hε, e]
  push_cast
  ring

/-- Shifted moment comparison for Row 6 from the moment comparison; the proof of
`Row6AmalgArithmeticBridge.row6_shift_comparison`. -/
theorem row6_shift_comparison_of_moment
    (hcmp : ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ j : ℕ, |6 * sineCornerTrace p hp (row6Op (primeRow5TrueRealization p hp) ^ j) -
        6 * amalgTrace (row6Op row5AmalgTrueRealization ^ j)| ≤ C * B ^ j / Real.sqrt p) :
    ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → 13 ≤ p →
      ∀ M : ℝ, 0 ≤ M → ∀ k : ℕ, 1 ≤ k →
        |6 * (((M • 1 + row6CleanMat p) ^ k).trace / (Spectral.localSet (ZMod p)).card) -
            5 * M ^ k - 6 * amalgTrace ((M • row6ModelP + row6ModelOp) ^ k)| ≤
          C * (M + B) ^ k / Real.sqrt p := by
  obtain ⟨C, B, hC, hB, hcmp⟩ := hcmp
  refine ⟨C, B, hC, hB, fun p _ hp hp13 M hM k hk => ?_⟩
  rw [six_trace_shift_row6CleanMat hp hp13, six_amalgTrace_shift_row6ModelOp M hk]
  have e : 6 * M ^ k + ∑ m ∈ Finset.range k, (k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) *
        (6 * ((row6CleanMat p ^ (m + 1)).trace / (Spectral.localSet (ZMod p)).card)) -
      5 * M ^ k - (M ^ k + ∑ m ∈ Finset.range k, (k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) *
        (6 * amalgTrace (row6ModelOp ^ (m + 1)))) =
      ∑ m ∈ Finset.range k, (k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) *
        (6 * sineCornerTrace p hp (row6Op (primeRow5TrueRealization p hp) ^ (m + 1)) -
          6 * amalgTrace (row6ModelOp ^ (m + 1))) := by
    simp only [sineCornerTrace_row6Op_pow hp (Nat.succ_pos _), mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p))
  calc ∑ m ∈ Finset.range k, |(k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) *
        (6 * sineCornerTrace p hp (row6Op (primeRow5TrueRealization p hp) ^ (m + 1)) -
          6 * amalgTrace (row6ModelOp ^ (m + 1)))|
      ≤ ∑ m ∈ Finset.range k, (k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) *
          (C * B ^ (m + 1) / Real.sqrt p) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hcmp p hp hp13 (m + 1)) (by positivity)
    _ = C / Real.sqrt p * ∑ m ∈ Finset.range k,
          (k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) * B ^ (m + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    _ ≤ C / Real.sqrt p * (M + B) ^ k :=
        mul_le_mul_of_nonneg_left (sum_choose_succ_le_add_pow B hM k) (by positivity)
    _ = C * (M + B) ^ k / Real.sqrt p := by ring

/-- The Row 6 sign-chart moments at the certified edge `0.35211` from the shifted comparison
and the model edge; the proof of
`Row6AmalgArithmeticBridge.signChartMoments_row6_of_marginal_open_det`. -/
theorem signChartMoments_row6_of_shift
    (hsh : ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → 13 ≤ p →
      ∀ M : ℝ, 0 ≤ M → ∀ k : ℕ, 1 ≤ k →
        |6 * (((M • 1 + row6CleanMat p) ^ k).trace / (Spectral.localSet (ZMod p)).card) -
            5 * M ^ k - 6 * amalgTrace ((M • row6ModelP + row6ModelOp) ^ k)| ≤
          C * (M + B) ^ k / Real.sqrt p)
    (hedge : Row6ModelEdgeStmt) :
    SignChartMoments row6B row6Lam 0 0 row6Radius row6Edge := by
  obtain ⟨C, B, hC, hB, hcmp⟩ := hsh
  set M : ℝ := row6Radius with hMdef
  have hM : 0 ≤ M := signRadius_nonneg _ _ _ _
  have hz : (0 : ℝ) ≤ row6Edge := by norm_num
  set R : ℝ := M + row6Radius + 1 with hR
  have hR0 : 0 ≤ R := by linarith
  set C' : ℝ := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  refine ⟨C' * (M + B) + 2 * R, by nlinarith, fun K _ => ⟨13, fun p _ hp13 hp => ?_⟩⟩
  intro k
  have hn := card_localSet_pos hp hp13
  have hsq0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p))
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · rw [hk0, pow_zero, pow_zero, pow_zero, Matrix.trace_one, Fintype.card_coe, div_self hn.ne']
    have : 0 < 1 / Real.sqrt p := by positivity
    linarith
  have hshift := abs_trace_row6SignOp_sub_clean_le hp hp13 hM k
  have hc := hcmp p hp hp13 M hM k hk
  have he := hedge k hk
  set F := ((M • 1 + row6SignOp p) ^ k).trace / (Spectral.localSet (ZMod p)).card
  set FL := ((M • 1 + row6CleanMat p) ^ k).trace / (Spectral.localSet (ZMod p)).card
  set G := 6 * amalgTrace ((M • row6ModelP + row6ModelOp) ^ k)
  have hMz : M ^ k ≤ (M + row6Edge) ^ k := pow_le_pow_left₀ hM (by linarith) k
  have hFL : FL ≤ (M + row6Edge) ^ k + C * (M + B) ^ k / Real.sqrt p := by
    have h1 := (abs_le.mp hc).2
    have h2 : 0 ≤ C * (M + B) ^ k / Real.sqrt p := by
      have : 0 ≤ M + B := by linarith
      positivity
    linarith
  have hF : F ≤ FL + (2 * R) ^ k / Real.sqrt p := by
    have := (abs_le.mp hshift).2
    linarith
  have hCk : C * (M + B) ^ k ≤ (C' * (M + B)) ^ k := by
    rw [mul_pow]
    have h1 : C ≤ C' ^ k := (le_max_left C 1).trans (le_self_pow₀ hC'1 (by omega))
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) k)
  have hsum : (C' * (M + B)) ^ k + (2 * R) ^ k ≤ (C' * (M + B) + 2 * R) ^ k :=
    pow_add_pow_le (by nlinarith) (by linarith) (by omega)
  change F ≤ (row6Radius + row6Edge) ^ k + (C' * (M + B) + 2 * R) ^ k / Real.sqrt p
  calc F ≤ (M + row6Edge) ^ k + C * (M + B) ^ k / Real.sqrt p + (2 * R) ^ k / Real.sqrt p := by
        linarith
    _ = (M + row6Edge) ^ k + (C * (M + B) ^ k + (2 * R) ^ k) / Real.sqrt p := by ring
    _ ≤ (row6Radius + row6Edge) ^ k + (C' * (M + B) + 2 * R) ^ k / Real.sqrt p := by
        gcongr
        linarith

/-- **Row 6 (`0.68030`, `thm:linear`) from `thm:open` on Mellin-only paths and the model
edge.** The base and deterministic marginals are unconditional (`Row5FromOpenWordOnly`), so
`lem:marginal` and `NonRetainedDetTraceStmt` are not needed; the Mellin marginals and the
centered alternating words come from `MellinOnlyOpenWordCancellationStmt`. The model-side input
`Row6ModelEdgeStmt` (the spectral edge `0.35211` of `lem:edge`) remains a hypothesis. -/
theorem paleyCliqueConst_lt_68030_of_mellinOnly_openWord_and_modelEdge
    (hmel : MellinOnlyOpenWordCancellationStmt) (hedge : Row6ModelEdgeStmt) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) := by
  have hbase : ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1),
      13 ≤ p → ∀ k : ℕ,
        |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalB k) -
          quartetTau (chebT k)| ≤ C * C_Q ^ k / Real.sqrt p :=
    ⟨baseC, 12, baseC_pos, by norm_num, fun p _ hp hp13 k =>
      abs_base_sub_le_unconditional p hp hp13 k⟩
  have hmom := row6_moment_comparison_of_bounds hbase abs_det_sub_le_unconditional
    (abs_mel_sub_le_of_mellinOnly hmel) (centeredAltWordStmt_of_mellinOnly hmel)
  exact paleyCliqueConst_lt_68030_of_chart_moments fun δ hδ =>
    (signChartMoments_row6_of_shift (row6_shift_comparison_of_moment hmom) hedge).mono
      (add_nonneg (signRadius_nonneg _ _ _ _) (by norm_num)) (by linarith)

end Row6

end Paley.FreeProb.Row5FromMellinOnlyOpenWord
