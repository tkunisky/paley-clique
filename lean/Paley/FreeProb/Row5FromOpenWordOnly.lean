/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.TwistedNonRetainedClosing
public import Paley.FreeProb.Row5DetRuleAndCenterComplete
public import Paley.FreeProb.Row5CenteringAndRule
public import Paley.FreeProb.Row5DetAndAltOpenPaths
public import Paley.FreeProb.Row5ModelRealization
import Mathlib.Tactic

/-!
# Row 5 from `thm:open` alone

for the Row 5 amalgamated model (the manuscript lines 1215–1335).
`Row5CenteringAndRule.paleyCliqueConst_lt_c68634297_of_arithmetic` used `lem:marginal`
(`Mellin.MellinMarginalStmt`) for three things: the base marginals `τ_p(T_k(s_p))`, the
`P`-free deterministic words (which are base marginals), and the Mellin words `T_j(s_p) Φ_{a,b}`.
This module removes it.

* Section 1 (`NormalForm`): every reduced normal form `T_w m R_π` with `w ≠ []` has torus trace
 `O(4^{|w|} √q)`, whatever `m` and `π` (`abs_trace_nfMat_le_of_confWord_ne_nil`). For `π = 1`
 this is the necklace bound of `NonRetainedDetSheafPush`, for `π ≠ 1` the twisted closing bound of
 `TwistedNonRetainedClosing`; neither needs the path to leave the pair stabilizer.
* Section 2 (`Base`): `T_k(s)` lifts with image `J σ_k` (`aLift_evalChebT`), and `J σ_k` is a
 combination of eight group elements `f · T_w` with `|w| = k`. For `k ≥ 1` none is the identity,
 so `|τ_p(T_k(s_p))| ≤ C 12^k / √p` (`abs_sineCornerTrace_chebT_le_unconditional`), and the base
 marginals hold with no hypothesis (`abs_base_sub_le_unconditional`).
* Section 3 (`Rule`): `lem:rule` in trace form with no hypothesis
 (`detWordRuleStmt_unconditional`), and all deterministic marginals.
* Section 4 (`Row5`): Mellin words with `(a, b) ≠ (0, 0)` from `thm:open`, `(a, b) = (0, 0)` from
 the base marginals, centered alternating words from `thm:open` and the unconditional open-path
 lift, giving Row 5 (`< 0.68634297`) from `Rows6To23.OpenWordCancellationStmt` alone
 (`paleyCliqueConst_lt_c68634297_of_openWord_only`).

Primality is not used in Sections 1–3: the bounds hold over every finite field with
`q ≡ 1 (mod 4)` and `q ≥ 5`, as for `TwistedNonRetainedClosing`. The remaining hypothesis
`OpenWordCancellationStmt` is also stated over all such fields with characteristic `> 3`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row5FromOpenWordOnly

open Paley Paley.Arithmetic Paley.Arithmetic.AppendixAAdmissible
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics Paley.FreeProb.Row5DetRuleAndCenterComplete
open Paley.Arithmetic.NonRetainedDetSheafPush Paley.Arithmetic.TwistedNonRetainedClosing
open Paley.Tree Paley.Tree.Realization Paley.FreeProb Paley.FreeProb.Row5SineSpaceModel
open Paley.FreeProb.AmalgamatedCentering Paley.FreeProb.Row5SineDiagonalization
open Paley.FreeProb.Row5FiniteFieldChart Paley.FreeProb.Row5TrueSymbolicBridge
open Paley.FreeProb.Row5DetAndAltOpenPaths Paley.FreeProb.Row5CenteringAndRule

/-! ## Section 1: normal forms with a conference letter -/

section NormalForm

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- **Every normal form with a conference letter has small trace**, with no condition on the
mask or the mark permutation. -/
theorem abs_trace_nfMat_le_of_confWord_ne_nil (hq : Fintype.card K % 4 = 1)
    (h5 : 5 ≤ Fintype.card K) (nf : DetNormalForm)
    (hred : Paley.Arithmetic.ReducedWord nf.confWord)
    (hw : nf.confWord ≠ []) :
    |(nfMat K nf).trace| ≤
      (neckC + 16 * twC) * 4 ^ nf.confWord.length * Real.sqrt (Fintype.card K : ℝ) +
        (3 * nf.confWord.length + 47) := by
  have hs0 : 0 ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_nonneg _
  have hN := neckC_pos
  have hT := twC_pos
  have h4 : (0 : ℝ) ≤ 4 ^ nf.confWord.length := by positivity
  by_cases hπ : nf.perm = 1
  · have h := abs_trace_nfMat_perm_one_le hq nf hred hπ (Or.inl hw)
    have h34 : (3 : ℝ) ^ nf.confWord.length ≤ 4 ^ nf.confWord.length :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h34 hN.le) hs0
    have hx : 0 ≤ 16 * twC * 4 ^ nf.confWord.length * Real.sqrt (Fintype.card K : ℝ) := by
      positivity
    nlinarith
  · have h := abs_trace_nfMat_twisted_le hq h5 nf hred hw hπ
    have e : (4 : ℝ) ^ (nf.confWord.length + 2) = 16 * 4 ^ nf.confWord.length := by
      rw [pow_add]
      ring
    rw [e] at h
    have hx : 0 ≤ neckC * 4 ^ nf.confWord.length * Real.sqrt (Fintype.card K : ℝ) := by
      positivity
    nlinarith

/-- A finite element times a reduced conference word: `f T_w = T_{f · w} f`. -/
theorem fF_mul_tW_val (m : Fin 4) (π : Equiv.Perm (Fin 3)) {w : List (Fin 4)}
    (hw : Paley.Arithmetic.ReducedWord w) :
    (fF m π * tW w).val = ⟨w.map fun a => xorFin4 m (actConf π a), m, π⟩ := by
  have hinj : Function.Injective fun a => xorFin4 m (actConf π a) :=
    (xorFin4_injective' m).comp (actConf_injective' π)
  have e : fF m π * tW w = tW (w.map fun a => xorFin4 m (actConf π a)) * fF m π := by
    rw [← fF_mul_tW_mul_inv, inv_mul_cancel_right]
  rw [e, tW_mul_fF, AppendixACofactor.reduceWord_eq_of_reduced (reducedWord_map hinj hw)]

/-- The trace bound for `f T_w` with `w` reduced and nonempty. -/
theorem abs_trace_nfMat_fF_mul_tW_le (hq : Fintype.card K % 4 = 1) (h5 : 5 ≤ Fintype.card K)
    (m : Fin 4) (π : Equiv.Perm (Fin 3)) {w : List (Fin 4)}
    (hw : Paley.Arithmetic.ReducedWord w)
    (hne : w ≠ []) :
    |(nfMat K (fF m π * tW w).val).trace| ≤
      (neckC + 16 * twC) * 4 ^ w.length * Real.sqrt (Fintype.card K : ℝ) +
        (3 * w.length + 47) := by
  have hval := fF_mul_tW_val m π hw
  have hred : Paley.Arithmetic.ReducedWord (fF m π * tW w).val.confWord :=
    (fF m π * tW w).property
  have hc : (fF m π * tW w).val.confWord = w.map fun a => xorFin4 m (actConf π a) := by
    rw [hval]
  have hne' : (fF m π * tW w).val.confWord ≠ [] := by
    rw [hc]
    exact fun h => hne (List.map_eq_nil_iff.mp h)
  have h := abs_trace_nfMat_le_of_confWord_ne_nil hq h5 _ hred hne'
  rw [hc, List.length_map] at h
  exact h

end NormalForm

/-! ## Section 2: the base marginals, unconditionally -/

section Base

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The trace of the realization, as a function on the group algebra. -/
def trR (K : Type) [Field K] [Fintype K] [DecidableEq K] (x : GA) : ℝ := (realize K x).trace

theorem trR_add (x y : GA) : trR K (x + y) = trR K x + trR K y := by
  rw [trR, trR, trR, realize_add, Matrix.trace_add]

theorem trR_smul (r : ℝ) (x : GA) : trR K (r • x) = r * trR K x := by
  rw [trR, trR, realize_smul, Matrix.trace_smul, smul_eq_mul]

theorem trR_sub (x y : GA) : trR K (x - y) = trR K x - trR K y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y, trR_add, trR_smul]
  ring

theorem trR_sg (g : RNF) : trR K (sg g) = (nfMat K g.val).trace := by
  rw [trR, realize_sg]

/-- `J σ_k` as a combination of eight group elements. -/
theorem chA_eq (k : ℕ) : chA k = (1 / 8 : ℝ) •
    ((sg (fF 0 1 * tW (altWordList 0 2 k)) + sg (fF 0 1 * tW (altWordList 2 0 k))) +
      (sg (fF 2 1 * tW (altWordList 0 2 k)) + sg (fF 2 1 * tW (altWordList 2 0 k))) -
      (sg (fF 0 permJ * tW (altWordList 0 2 k)) + sg (fF 0 permJ * tW (altWordList 2 0 k))) -
      (sg (fF 2 permJ * tW (altWordList 0 2 k)) + sg (fF 2 permJ * tW (altWordList 2 0 k)))) := by
  rw [chA, jA_expand, sigA, tA, tA, smul_mul_smul_comm]
  simp only [sub_mul, add_mul, mul_add, sg_mul_sg]
  rw [show (1 / 4 : ℝ) * (1 / 2) = 1 / 8 by norm_num]
  congr 1
  abel

theorem reducedWord_altWordList {a b : Fin 4} (hab : a ≠ b) (k : ℕ) :
    Paley.Arithmetic.ReducedWord (altWordList a b k) :=
  (isReduced_iff _).mp (isReduced_altWordList hab k)

theorem altWordList_ne_nil (a b : Fin 4) {k : ℕ} (hk : 1 ≤ k) : altWordList a b k ≠ [] := by
  intro h
  have := altWordList_length a b k
  rw [h, List.length_nil] at this
  omega

/-- **The realized `J σ_k` has small trace for `k ≥ 1`.** -/
theorem abs_trR_chA_le (hq : Fintype.card K % 4 = 1) (h5 : 5 ≤ Fintype.card K) {k : ℕ}
    (hk : 1 ≤ k) :
    |trR K (chA k)| ≤
      (neckC + 16 * twC) * 4 ^ k * Real.sqrt (Fintype.card K : ℝ) + (3 * k + 47) := by
  set T := (neckC + 16 * twC) * 4 ^ k * Real.sqrt (Fintype.card K : ℝ) + (3 * k + 47)
  have hb : ∀ (m : Fin 4) (π : Equiv.Perm (Fin 3)) (a b : Fin 4), a ≠ b →
      |(nfMat K (fF m π * tW (altWordList a b k)).val).trace| ≤ T := by
    intro m π a b hab
    have h := abs_trace_nfMat_fF_mul_tW_le hq h5 m π (reducedWord_altWordList hab k)
      (altWordList_ne_nil a b hk)
    rw [altWordList_length] at h
    exact h
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have t1 := abs_le.mp (hb 0 1 0 2 h02)
  have t2 := abs_le.mp (hb 0 1 2 0 h20)
  have t3 := abs_le.mp (hb 2 1 0 2 h02)
  have t4 := abs_le.mp (hb 2 1 2 0 h20)
  have t5 := abs_le.mp (hb 0 permJ 0 2 h02)
  have t6 := abs_le.mp (hb 0 permJ 2 0 h20)
  have t7 := abs_le.mp (hb 2 permJ 0 2 h02)
  have t8 := abs_le.mp (hb 2 permJ 2 0 h20)
  rw [chA_eq]
  simp only [trR_smul, trR_sub, trR_add, trR_sg]
  rw [abs_le]
  constructor <;> linarith

theorem six_mul_add_three_sq_le (k : ℕ) : ((6 * k + 3 : ℕ) : ℝ) ^ 2 ≤ 36 * 4 ^ k := by
  have h := succ_sq_le_four_pow k
  have h1 : ((6 * k + 3 : ℕ) : ℝ) ≤ 6 * ((k : ℝ) + 1) := by push_cast; linarith
  have h2 : (0 : ℝ) ≤ ((6 * k + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The constant of the unconditional base bound. -/
def baseC : ℝ := 12 * neckC + 192 * twC + 5052

theorem baseC_pos : 0 < baseC := by
  have := neckC_pos
  have := twC_pos
  unfold baseC
  positivity

/-- **Base marginals with no hypothesis.** For every prime `p ≥ 13`, `p ≡ 1 (mod 4)`, and every
`k ≥ 1`, `|τ_p(T_k(s_p))| ≤ C 12^k / √p`. The lift of `T_k(s)` has image `J σ_k`, whose eight
group elements all carry a conference word of length `k`, so none is the identity and each has
torus trace `O(4^k √p)` by `thm:neck` or the twisted closing step. -/
theorem abs_sineCornerTrace_chebT_le_unconditional (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (hp13 : 13 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    |sineCornerTrace p hp (evalChebT (primeSineCornerS p hp) k)| ≤
      baseC * 12 ^ k / Real.sqrt p := by
  set hq := card_zmod_mod_four p hp
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have h5 : 5 ≤ Fintype.card (ZMod p) := by omega
  obtain ⟨L, hLe, hLb, hLa⟩ := aLift_evalChebT hq k
  have hnear := near_evalCombo_realize hq (lengths_of_comboBound hLb)
  rw [hLa] at hnear
  have hR := RemBound.abs_trace_le hnear
  rw [Matrix.trace_sub] at hR
  have hC := abs_trR_chA_le hq h5 hk
  rw [hcard] at hC
  have hl1 : l1Weight L ≤ 3 ^ k := hLb.1
  have hl0 : 0 ≤ l1Weight L := l1Weight_nonneg L
  have hsq := six_mul_add_three_sq_le k
  have hc0 : (0 : ℝ) ≤ ((6 * k + 3 : ℕ) : ℝ) ^ 2 := by positivity
  have hW : 22 * ((6 * k + 3 : ℕ) : ℝ) ^ 2 * l1Weight L ≤ 792 * 12 ^ k := by
    have e : (12 : ℝ) ^ k = 4 ^ k * 3 ^ k := by rw [← mul_pow]; norm_num
    rw [e]
    have h1 := mul_le_mul hsq hl1 hl0 (by positivity)
    nlinarith
  have hW0 : 0 ≤ 22 * ((6 * k + 3 : ℕ) : ℝ) ^ 2 * l1Weight L := by positivity
  have hN := neckC_pos
  have hT := twC_pos
  set A := (neckC + 16 * twC) * 4 ^ k
  have hA : 0 ≤ A := by positivity
  have hT' : |(torusExt (evalChebT (primeSineCornerS p hp) k).val).trace| ≤
      A * Real.sqrt p + ((3 * k + 47) + 792 * 12 ^ k) := by
    change |(torusExt (evalChebT (sineCornerS (ZMod p) hq) k).val).trace| ≤ _
    rw [hLe]
    have := abs_sub_abs_le_abs_sub (evalCombo (ZMod p) hq L).trace
      (realize (ZMod p) (chA k)).trace
    change |trR (ZMod p) (chA k)| ≤ _ at hC
    rw [trR] at hC
    linarith
  have hfrac := abs_div_card_units_le hp13 hA (by positivity) hT'
  rw [sineCornerTrace_eq_torusFactor_mul, abs_mul, abs_of_nonneg torusFactor_nonneg]
  have h6 := torusFactor_le_six hp hp13
  have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < p by omega))
  refine (mul_le_mul h6 hfrac (abs_nonneg _) (by norm_num)).trans ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hsp.le
  have h412 : (4 : ℝ) ^ k ≤ 12 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hk12 : (k : ℝ) ≤ 12 ^ k := by
    exact_mod_cast (Nat.lt_pow_self (n := k) (show 1 < 12 by norm_num)).le
  have h1 : (1 : ℝ) ≤ 12 ^ k := one_le_pow₀ (by norm_num)
  have hA' : A ≤ (neckC + 16 * twC) * 12 ^ k :=
    mul_le_mul_of_nonneg_left h412 (by positivity)
  unfold baseC
  nlinarith

/-- **Base marginals against the model, with no hypothesis**: for every `k`,
`|τ_p(T_k(s_p)) - τ(T_k)| ≤ C 12^k / √p`. -/
theorem abs_base_sub_le_unconditional (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p)
    (k : ℕ) :
    |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalB k) - quartetTau (chebT k)| ≤
      baseC * 12 ^ k / Real.sqrt p := by
  rw [primeRow5TrueRealization_evalB]
  cases k with
  | zero =>
    rw [sineCornerTrace_chebT_zero hp hp13, sub_self, abs_zero]
    have := baseC_pos
    positivity
  | succ n =>
    rw [quartetTau_chebT_succ, sub_zero]
    exact abs_sineCornerTrace_chebT_le_unconditional p hp hp13 (by omega)

end Base

/-! ## Section 3: `lem:rule` with no hypothesis -/

section Rule

theorem rule_absorb_twelve (Cb C C_Q : ℝ) (hCb : 0 < Cb) (hC : 0 < C) (hCQ : 1 ≤ C_Q) (d : ℕ) :
    Cb * 12 ^ d + 6 * (3 ^ d * (C * C_Q ^ (8 * d + 6)) +
      66 * ((8 * d + 6 : ℕ) : ℝ) ^ 2 * 3 ^ d) ≤
      (2 * Cb + 6 * C * C_Q ^ 6 + 25344) * (12 * C_Q ^ 8) ^ d := by
  have h := rule_absorb Cb C C_Q hCb hC hCQ d
  have hQ8 : 1 ≤ C_Q ^ 8 := one_le_pow₀ hCQ
  have h12 : (12 : ℝ) ^ d ≤ (12 * C_Q ^ 8) ^ d := pow_le_pow_left₀ (by norm_num) (by nlinarith) d
  have h4 : (0 : ℝ) ≤ 4 ^ d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h12 hCb.le, mul_nonneg hCb.le h4]

/-- **`lem:rule` in trace form, with no hypothesis.** The base marginals are
`abs_base_sub_le_unconditional` and the non-retained paths are
`nonRetainedDetTraceStmt_unconditional`. -/
theorem detWordRuleStmt_unconditional : DetWordRuleStmt := by
  obtain ⟨C, C_Q, hC, hCQ, hn⟩ := nonRetainedDetTraceStmt_unconditional
  have hCb := baseC_pos
  refine ⟨2 * baseC + 6 * C * C_Q ^ 6 + 25344, 12 * C_Q ^ 8, by positivity, ?_,
    fun p _ hp hp13 w _ => ?_⟩
  · have := one_le_pow₀ (n := 8) hCQ
    linarith
  set X := detExpOfInner detInnerExp w
  set s := primeSineCornerS p hp
  set E := evalLin (evalChebT s) X
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < p by omega))
  have hM : (primeRow5TrueRealization p hp).evalG .det w =
      evalDetWord s (primeSineCornerSignProj p hp) w := rfl
  have hA : |sineCornerTrace p hp E - quartetTau (evalLin chebT X)| ≤ baseC * 12 ^ w.deg /
      Real.sqrt p := by
    have e1 : sineCornerTrace p hp E - quartetTau (evalLin chebT X) =
        evalLin (fun m => sineCornerTrace p hp (evalChebT s m) - quartetTau (chebT m)) X := by
      rw [evalLin_sub, linearMap_evalLin]
      congr 1
      exact linearMap_evalLin (quartetTau : _ →ₗ[ℝ] ℝ) chebT X
    rw [e1]
    refine (abs_evalLin_le _ _ (baseC * 12 ^ w.deg / Real.sqrt p) fun t ht => ?_).trans ?_
    · refine (abs_base_sub_le_unconditional p hp hp13 t.2).trans
        (div_le_div_of_nonneg_right ?_ hsq.le)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (detExp_deg w t ht))
        hCb.le
    · have hB : 0 ≤ baseC * 12 ^ w.deg / Real.sqrt p := by positivity
      have := detExp_l1 w
      nlinarith
  have hB := abs_sineCornerTrace_centered_le hC hCQ p hp hp13 (hn p hp hp13) w
  rw [hM]
  have esplit : sineCornerTrace p hp (evalDetWord s (primeSineCornerSignProj p hp) w) -
      quartetTau (evalLin chebT X) =
      sineCornerTrace p hp (evalDetWord s (primeSineCornerSignProj p hp) w - E) +
        (sineCornerTrace p hp E - quartetTau (evalLin chebT X)) := by
    rw [map_sub]
    ring
  rw [esplit]
  refine (abs_add_le _ _).trans ((add_le_add hB hA).trans ?_)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hsq.le
  have := rule_absorb_twelve baseC C C_Q hCb hC hCQ w.deg
  linarith

/-- **All deterministic marginals with no hypothesis**: `P`-free words from the base marginals,
the others from `detWordRuleStmt_unconditional`. -/
theorem abs_det_sub_le_unconditional :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ w : DetWord,
        |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .det w) -
          quartetTau (evalLin chebT (detExpOfInner detInnerExp w))| ≤
          C * C_Q ^ w.deg / Real.sqrt p := by
  obtain ⟨Cr, C_Q, hCr, hCQ, hr⟩ := detWordRuleStmt_unconditional
  have hCb := baseC_pos
  refine ⟨baseC + Cr, max C_Q 12, by positivity, hCQ.trans (le_max_left _ _),
    fun p _ hp hp13 w => ?_⟩
  have hsq : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hM : (1 : ℝ) ≤ max C_Q 12 := hCQ.trans (le_max_left _ _)
  have hMpos : (0 : ℝ) ≤ max C_Q 12 ^ w.deg := pow_nonneg (by linarith) _
  obtain ⟨j, l⟩ := w
  by_cases hl : l = []
  · subst hl
    rw [detExpOfInner_pFree, primeRow5TrueRealization_evalG_det_pFree]
    simp only [evalLin_cons, evalLin_nil, one_smul, add_zero]
    refine (abs_base_sub_le_unconditional p hp hp13 j).trans
      (div_le_div_of_nonneg_right ?_ hsq)
    have h12 : (12 : ℝ) ^ j ≤ max C_Q 12 ^ j :=
      pow_le_pow_left₀ (by norm_num) (le_max_right _ _) j
    have hdeg : DetWord.deg (j, []) = j := by simp [DetWord.deg]
    rw [hdeg]
    have h12' : (0 : ℝ) ≤ 12 ^ j := by positivity
    nlinarith
  · refine (hr p hp hp13 (j, l) hl).trans (div_le_div_of_nonneg_right ?_ hsq)
    have h1 : C_Q ^ DetWord.deg (j, l) ≤ max C_Q 12 ^ DetWord.deg (j, l) :=
      pow_le_pow_left₀ (by linarith) (le_max_left _ _) _
    have h2 : (0 : ℝ) ≤ C_Q ^ DetWord.deg (j, l) := pow_nonneg (by linarith) _
    nlinarith

end Rule

/-! ## Section 4: Row 5 from `thm:open` alone -/

section Row5

/-- **Mellin marginals from `thm:open`**: `(a, b) ≠ (0, 0)` from
`abs_sineCornerTrace_mellinWord_le_of_openWord`, `(a, b) = (0, 0)` from the base marginals. -/
theorem abs_mel_sub_le_of_openWord (hopen : Rows6To23.OpenWordCancellationStmt) :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ g : MelWord,
        |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .mel g) -
          quartetTau (evalLin chebT (melWordExp g))| ≤ C * C_Q ^ g.deg / Real.sqrt p := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := abs_sineCornerTrace_mellinWord_le_of_openWord hopen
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

/-- An exponential bound in the degree, in the `hmarg_alt` format. -/
theorem row5Err_of_bound {α : Type*} (deg : α → ℕ) (P : ∀ (p : ℕ) [Fact p.Prime],
      p % 4 = 1 → α → ℝ)
    (h : ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ x : α, P p hp x ≤ C * C_Q ^ deg x / Real.sqrt p) (D₁ : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p → ∀ (j : ℕ) (x : α),
      deg x ≤ (2 * j + 1) * D₁ → P p hp x ≤ row5Err p j C₀ := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := h
  exact ⟨_, absorb_const_pos C C_Q hC.le hCQ D₁, fun p _ hp hp13 j x hx =>
    (hall p hp hp13 x).trans (pow_absorb C C_Q hC.le hCQ D₁ p j _ hx)⟩

/-- **Row 5 (`0.68634297`, beating Hanson–Petridis) from `thm:open` alone.** Base and
deterministic marginals hold with no hypothesis (`abs_base_sub_le_unconditional`,
`abs_det_sub_le_unconditional`); Mellin marginals and centered alternating words come from
`Rows6To23.OpenWordCancellationStmt`, the latter through the unconditional open-path lift
`centeredOpenPathLiftStmt_unconditional`. Neither `lem:marginal` nor any free-probability,
operator-algebraic or model hypothesis is used. -/
theorem paleyCliqueConst_lt_c68634297_of_openWord_only
    (hopen : Rows6To23.OpenWordCancellationStmt) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) := by
  have hbase : ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1),
      13 ≤ p → ∀ k : ℕ,
        |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalB k) -
          quartetTau (chebT k)| ≤ C * C_Q ^ k / Real.sqrt p :=
    ⟨baseC, 12, baseC_pos, by norm_num, fun p _ hp hp13 k =>
      abs_base_sub_le_unconditional p hp hp13 k⟩
  obtain ⟨Cb, hCb, hb⟩ := row5Err_of_bound (fun k : ℕ => k) _ hbase row5D₁
  obtain ⟨Cm, hCm, hm⟩ := row5Err_of_bound MelWord.deg _ (abs_mel_sub_le_of_openWord hopen) row5D₁
  obtain ⟨Cd, hCd, hd⟩ := row5Err_of_bound DetWord.deg _ abs_det_sub_le_unconditional row5D₁
  obtain ⟨Ca, hCa, ha⟩ := alt_row5Err_of_center
    (centeredAltWordStmt_of_openPathLift hopen centeredOpenPathLiftStmt_unconditional) row5D₁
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

end Paley.FreeProb.Row5FromOpenWordOnly
