/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.MixedMellinRestart
public import Paley.Arithmetic.MellinConvSquareLocalMonodromySeal
public import Paley.Arithmetic.Row5ConicPullbackIrreducibility
import all Paley.Arithmetic.Toolkit.MixedMellinRestart
import all Paley.Arithmetic.Toolkit.RestartExceptionClosure
import all Paley.Arithmetic.Toolkit.MovingAutomatonClosure
import all Paley.Arithmetic.Toolkit.OrdinaryChains
import all Paley.Arithmetic.Toolkit.MixedOneUMellinOrdinary
import all Paley.Arithmetic.Toolkit.TwoUOrdinaryAndMixed
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Arithmetic.Toolkit.MellinSheafStep
import all Paley.Arithmetic.Row5PureCovariantMarginalClosure
import all Paley.Arithmetic.Row5EvenInversionAndPureCovariantClosure
import all Paley.Arithmetic.Row5MellinCommutationCollapse

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

/-!
# Centered Mellin blocks and translated columns

The centered estimate uses the minimal-field marginal theorem and a uniform
bound for its degree recurrence. A denominator test and a second moment
separate the second axis polynomial from the previous closure, including
the semantic rewrite rules.

Translating column x by x puts the diagonal in one row. Covariant prefixes
and diagonal suffixes preserve the resulting operator bound. A shifted
quadratic mask or an ordinary letter of degree two starts this induction
on a centered block. For other gaps the distinct-column estimate is a
hypothesis. The last section also allows sliding through a stabilizing
normal form when the original letters leave the stabilizer.
-/

noncomputable section

namespace Paley.Arithmetic.AppendixAColumnL2

open Matrix FiniteField
open AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2
open AppendixAMellinMulti AppendixAMellinStep AppendixAOrdinary
open Row5ExactFrozen Row5TwoUCollapse MellinOnlyPathClassification
open Row5OddInversionCovarianceClosure Row5EvenInversionAndPureCovariantClosure
open Row5MellinCommutationCollapsePush Row5PureCovariantMarginalClosure
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Paley.FreeProb.Row5DetRuleAndCenterComplete

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)
local notation "U" => confTorusOp K
local notation "B" => openPathNormBound
local notation "len" => wordComplexity
local notation "u" => OpenLetter.det DetLetter.confStep
local notation "m" => OpenLetter.mellin 2 0

section Marginals

open MellinMultConv

private theorem minimalParity (p : ℕ) (hp : p.Prime) (hn : p ≠ 2) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Fact (ringChar F ≠ 2))
      (τ : PadicAlgCl 2 →+* ℂ), Fintype.card F = (if p % 4 = 1 then p else p ^ 2) ∧
      ∀ r : ℕ, 2 ≤ r → EvenAxisParity F τ r := by
  let : Fact p.Prime := ⟨hp⟩
  let d : ℕ := if p % 4 = 1 then 1 else 2
  let F := GaloisField p d
  let : Fintype F := Fintype.ofFinite _
  have hb : Fintype.card F = (if p % 4 = 1 then p else p ^ 2) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p d (by unfold d; split <;> decide)]
    unfold d
    split <;> simp
  have hf : Fintype.card F % 4 = 1 := by
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hn)
    split_ifs at hb with h
    · rw [hb, h]
    rw [hb, Nat.pow_mod, show p % 4 = 3 by omega]
  let : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hf⟩
  obtain ⟨τ⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  exact ⟨F, _, _, inferInstance, τ, hb, (marginalSpectrum_lt_one_iff_axis_parity τ hf).mp
    fun i j h t ↦ marginalSpectrum_lt_one_unconditional τ hf i j t h⟩

private lemma pell_le (i : ℕ) : pellWeight i ≤ 5 ^ i ∧ pellDegree i ≤ 5 ^ i := by
  induction i using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more i hi hj =>
    rw [pellWeight, pellDegree]
    simp only [pow_succ] at hj ⊢
    constructor <;> omega

private lemma fixed_le (p : Pair) (j : ℤ) {n : ℕ} (hn : p.1 + p.2 ≤ n) :
    fixedMarginalBound p.1 p.2 j ≤ 144 * 5 ^ n * cost j p := by
  have h (a b : ℕ) (ha : a ≤ 5 ^ p.1) (hb : b ≤ 5 ^ p.2) : (a : ℝ) * b ≤ 5 ^ n := by
    have he := Nat.mul_le_mul ha hb
    rw [← pow_add] at he
    exact_mod_cast he.trans (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨a, b⟩ := pell_le p.1
  obtain ⟨c, d⟩ := pell_le p.2
  have e : (marginalBettiBound p.1 p.2 j : ℝ) ≤
      5 ^ n * (|(j : ℝ)| + 1) + 5 ^ n + 5 ^ n := by
    unfold marginalBettiBound
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (h _ _ a c)
      (by positivity : (0 : ℝ) ≤ |(j : ℝ)| + 1)) (h _ _ b c)) (h _ _ a d)
  let D := (p.1 + 1 : ℝ) * (p.2 + 1 : ℝ)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  have hc : |(j : ℝ)| + 1 ≤ marginalCost p.1 p.2 j := by
    unfold marginalCost
    linarith [show 0 ≤ (p.1 : ℝ) * (p.1 + 2) by positivity,
      show 0 ≤ (p.2 : ℝ) * (p.2 + 2) by positivity]
  have hd : 1 ≤ marginalCost p.1 p.2 j := by linarith [abs_nonneg (j : ℝ)]
  have he : D ≤ cost j p := le_mul_of_one_le_right (by linarith) hd
  have hf : marginalCost p.1 p.2 j ≤ cost j p := le_mul_of_one_le_left (by linarith) hD
  have h₁ : cost j p ≤ 5 ^ n * cost j p :=
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have h₂ := mul_le_mul_of_nonneg_left (hc.trans hf) (by positivity : (0 : ℝ) ≤ 5 ^ n)
  have h₃ := mul_le_mul_of_nonneg_left (hd.trans hf) (by positivity : (0 : ℝ) ≤ 5 ^ n)
  change 48 * cost j p + 24 * (D + _) ≤ _
  linarith

variable (hq : Fintype.card K % 4 = 1)

private lemma marginal_le [Fintype (MulChar K ℂ)] [DecidableEq (MulChar K ℂ)]
    (p : Pair) (j : ℤ) {n : ℕ} (hn : p.1 + p.2 ≤ n) (hp : p.1 ≠ 0 ∨ p.2 ≠ 0 ∨ j ≠ 0)
    (hs : (Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)).Nonempty) :
    let s := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)
    ‖(s.card : ℂ)⁻¹ * ∑ η ∈ s, mult hq η p * jacobiPhase K hq η ^ j‖ ≤
      144 * 5 ^ n * cost j p / Real.sqrt q := by
  simp_rw [mult_complex]
  exact (norm_admissible_marginal_of_minimal_axis_parity minimalParity hq _ _ _ hp hs).trans
    (div_le_div_of_nonneg_right (fixed_le p j hn) (by positivity))

/-- The Pell recurrence costs at most five per unit of degree. This turns the
fixed marginal theorem into a uniform bound without a polynomial rank hypothesis. -/
theorem centered_restart_trace {w : OpenPath} (hw : MellinBlock false w) (hz : Centered w) :
    |openPathNormTrace K hq w| ≤ 436 * 160 ^ len w / Real.sqrt q := by
  let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
  let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
  refine (trace_bound hq hw.1 hw.2.1 hw.2.2
    (by positivity : (0 : ℝ) ≤ 144 * 5 ^ len w) ?_).trans ?_
  · intro s hs p hp
    exact marginal_le hq _ _ ((degree_bound _ _ hp).trans
      (Nat.le_of_add_right_le (size_control w))) (hz p hp) hs
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hb : B w ≤ 160 ^ len w :=
    (openPathNormBound_le_two_pow_complexity w).trans (by gcongr; norm_num)
  refine (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left (totalCost_le w) (by positivity : (0 : ℝ) ≤ 144 * 5 ^ len w)))
      |>.trans_eq ?_
  rw [show (160 : ℝ) = 5 * 32 by norm_num, mul_pow]
  ring

/-- This moment will distinguish the second axis polynomial from a product
with just one ordinary insertion, even after an approximate rewrite. -/
private lemma square_test :
    |openPathNormTrace K hq [m, m] - 1| ≤ 20000000 / Real.sqrt q := by
  let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
  let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
  let ps : List Pair := [(4, 0), (2, 0)]
  have hw : Row5PureCovariantMarginalClosure.Pure [m, m] := by
    simp [Row5PureCovariantMarginalClosure.Pure, IsOddInvDilationLetter]
  have he (η : MulChar K ℂ) (hr : Regular η) : covWordEig hq [m, m] η - ((1 : ℝ) : ℂ) =
      (ps.map (mult hq η)).sum * jacobiPhase K hq η ^ phaseDegree [m, m] := by
    rw [product_formula hq _ hr, mult_expansion,
      show expansion (effectivePairs [m, m]) = [(4, 0), (2, 0), (0, 0)] by rfl,
      show phaseDegree [m, m] = 0 by rfl]
    simp [ps, mult, mellinMult]
    ring
  refine (deviation hq hw rfl rfl 1 ps he (by positivity : (0 : ℝ) ≤ 144 * 5 ^ 4) ?_).trans
    (div_le_div_of_nonneg_right ?_ (by positivity))
  · intro s hs p hp
    apply marginal_le hq _ _ _ _ hs
    all_goals
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [phaseDegree]
  norm_num [phaseDegree, ps, cost, marginalCost, openPathNormBound, openLetterNormBound]

end Marginals


section Denominators

variable (hq : Fintype.card K % 4 = 1) (hc : Fintype.card K = 25)

private def integers := (Int.castRingHom ℝ).range

private lemma int_cast (z : ℤ) : (z : ℝ) ∈ integers := ⟨z, rfl⟩

include hc in
omit [Field K] [DecidableEq K] in
private lemma sqrt_five : Real.sqrt q = 5 := by
  rw [hc]
  norm_num

include hc hq in
private lemma int_vertex (x : Kˣ) : 5 * torusVertexV K x ∈ integers := by
  rw [torusVertexV_eq_sum hq, sqrt_five hc, ← mul_assoc, show (5 : ℝ) * (1 / 5) = 1 by
    norm_num, one_mul]
  exact integers.sum_mem fun _ _ ↦ integers.mul_mem
    (integers.mul_mem (int_cast _) (int_cast _)) (int_cast _)

include hc in
private lemma int_first (x y : Kˣ) : 5 ^ 2 * mellinOp K hq 1 0 x y ∈ integers := by
  rw [mellinOp_one_zero_apply_hadamard hq, AppendixASheaf.confTorusOp_apply hq, hadW,
    conf_d0_conf_apply hq, sqrt_five hc]
  convert integers.mul_mem (int_cast (quadraticChar K ((x : K) - y)))
    (integers.mul_mem (int_cast (quadraticChar K x)) (int_vertex hq hc (y * x⁻¹))) using 1
  ring

private lemma int_mask (i j : Bool) (x : Kˣ) : maskVal K i j x ∈ integers := by
  unfold maskVal
  split_ifs <;> exact integers.mul_mem (by first | exact int_cast _ | exact integers.one_mem)
    (by first | exact int_cast _ | exact integers.one_mem)

private def second : OpenLetter → Prop
  | .mellin a b => a + b = 2
  | _ => False

include hc in
private lemma int_letter (l : OpenLetter) (hl : l.complexity ≤ 3) (hn : ¬ second l)
    (x y : Kˣ) : 5 ^ l.complexity * evalOpenLetter K hq l x y ∈ integers := by
  have h5 : (5 : ℝ) ∈ integers := by simp
  have h (z : ℝ) (hz : z ∈ integers) (i : ℕ) :
      (5 : ℝ) ^ i * z ∈ integers := integers.mul_mem (integers.pow_mem h5 i) hz
  cases l with
  | det l =>
    cases l with
    | perm π =>
      rw [evalOpenLetter, evalDetLetter, permTorusMat_apply]
      split <;> exact h _ (by simp) _
    | mask i j =>
      rw [evalOpenLetter, evalDetLetter, maskMat, diagonal_apply]
      split
      · exact h _ (int_mask _ _ _) _
      simp
    | confStep =>
      rw [evalOpenLetter, evalDetLetter, AppendixASheaf.confTorusOp_apply hq, sqrt_five hc,
        OpenLetter.complexity, pow_one, mul_inv_cancel_left₀ (by norm_num : (5 : ℝ) ≠ 0)]
      exact int_cast _
  | ordinary d =>
    rw [evalOpenLetter, ordinaryOp, diagonal_apply]
    split
    · change d ≤ 3 at hl
      change 5 ^ d * _ ∈ integers
      interval_cases d
      · simp
      · simp
      · rw [show 2 - 1 = (1 : ℕ) by rfl, U_one_eval_half, pow_succ', pow_one, mul_assoc]
        exact integers.mul_mem h5 (int_vertex hq hc x)
      rw [show 3 - 1 = (2 : ℕ) by rfl, U_two_eval_half]
      convert integers.mul_mem h5 (integers.sub_mem (integers.pow_mem (int_vertex hq hc x) 2)
        (integers.pow_mem h5 2)) using 1
      ring
    simp
  | mellin a b =>
    change a + b ≠ 2 at hn
    have : a = 0 ∧ b = 0 ∨ a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 := by
      simp only [OpenLetter.complexity] at hl
      split_ifs at hl <;> omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [evalOpenLetter, zero_op hq, Matrix.one_apply]
      split <;> exact h _ (by simp) _
    · exact int_first hq hc x y
    rw [evalOpenLetter, mellinOp_zero_one_eq_d0_conj hq, maskMat, Matrix.mul_diagonal,
      Matrix.diagonal_mul, OpenLetter.complexity]
    convert integers.mul_mem (integers.mul_mem (int_mask true false x) (int_first hq hc x y))
      (int_mask true false y) using 1
    norm_num
    ring

include hc in
private lemma int_path {w : OpenPath} (hl : len w ≤ 3) (hn : ∀ l ∈ w, ¬ second l)
    (x y : Kˣ) : 5 ^ len w * evalOpenPath K hq w x y ∈ integers := by
  induction w generalizing x with
  | nil => simp [evalOpenPath, wordComplexity_nil, Matrix.one_apply]; split <;> simp
  | cons l w ih =>
    rw [wordComplexity_cons] at hl
    rw [wordComplexity_cons, pow_add, evalOpenPath, Matrix.mul_apply, Finset.mul_sum]
    apply integers.sum_mem
    intro z _
    rw [mul_mul_mul_comm]
    exact integers.mul_mem (int_letter hq hc l (by omega) (hn _ List.mem_cons_self) x z)
      (ih (by omega) (fun s hs ↦ hn s (List.mem_cons_of_mem _ hs)) z)

end Denominators

section Diagnostic

/-- A short word with the same trace as the second Chebyshev polynomial. -/
private def detects (w : OpenPath) : Prop :=
  len w ≤ 3 ∧ ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k]
    (hk : Fintype.card k % 4 = 1), openPathNormTrace k hk w = openPathNormTrace k hk [m]

variable {w v a b : OpenPath}

private lemma detects.rotate (h : detects (a ++ b)) : detects (b ++ a) :=
  ⟨by rw [wordComplexity_append_comm]; exact h.1, fun k _ _ _ hk ↦ by
    rw [openPathNormTrace_append_comm]; exact h.2 k hk⟩

private lemma detects.find (h : detects w) : ∃ l ∈ w, second l := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := GaloisField 5 2
  let : Fintype F := Fintype.ofFinite _
  let : DecidableEq F := Classical.decEq F
  have hc : Fintype.card F = 25 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 _ (by decide)]
    rfl
  have hk : Fintype.card F % 4 = 1 := by rw [hc]
  by_contra! hn
  have he := h.2 F hk
  rw [openPathNormTrace_mellin_two_zero, openPathNormTrace, card_units_real hk, hc] at he
  have hi : 5 ^ 3 * (evalOpenPath F hk w).trace ∈ integers := by
    rw [Matrix.trace, Finset.mul_sum]
    refine integers.sum_mem fun x _ ↦ ?_
    rw [diag_apply]
    have hmem := integers.mul_mem (integers.pow_mem (by simp : (5 : ℝ) ∈ integers) (3 - len w))
      (int_path hk hc h.1 hn x x)
    rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel h.1] at hmem
  obtain ⟨z, hz⟩ := hi
  change (z : ℝ) = _ at hz
  norm_num at he
  have : (5 : ℝ) * z = -1272 := by linarith
  have ht : 5 * z = -1272 := by exact_mod_cast this
  omega

private lemma free_eval (hq : Fintype.card K % 4 = 1) (h : len w = 0) :
    evalOpenPath K hq w = 1 ∧ B w = 1 ∧ netPerm w = 1 ∧
      parity invBit w = false ∧ parity charBit w = false ∧ parity d1Bit w = false := by
  induction w with
  | nil => simp [evalOpenPath, openPathNormBound, netPerm, parity]
  | cons l w ih =>
    obtain ⟨hp, hi, _⟩ := free_letters h
    rw [wordComplexity_cons] at h
    obtain ⟨he, hb, hn, hx, hy, hz⟩ := ih (by omega)
    have he' : l = .ordinary 0 ∨ l = .mellin 0 0 := by
      rcases hp l List.mem_cons_self with rfl | ⟨i, j, rfl⟩
      · exact .inl rfl
      obtain ⟨rfl, rfl⟩ := hi i j List.mem_cons_self
      exact .inr rfl
    rcases he' with rfl | rfl <;>
      simpa [evalOpenPath, he, evalOpenLetter, ordinaryOp, zero_op hq, openPathNormBound,
        openLetterNormBound, netPerm, parity, invBit, charBit, d1Bit] using
        And.intro hb (And.intro hn (And.intro hx (And.intro hy hz)))

private lemma detects.shape (h : detects w) :
    ∃ x y l, w = x ++ l :: y ∧ len x = 0 ∧ len y = 0 ∧ (l = m ∨ l = .mellin 0 2) := by
  obtain ⟨l, hl, hm⟩ := h.find
  obtain ⟨x, y, rfl⟩ := List.append_of_mem hl
  have ht := h.1
  rw [wordComplexity_append, wordComplexity_cons] at ht
  cases l with
  | mellin i j =>
    refine ⟨_, _, _, rfl, ?_⟩
    change i + j = 2 at hm
    simp only [OpenLetter.complexity] at ht
    simp only [OpenLetter.mellin.injEq]
    split_ifs at ht <;> omega
  | _ => contradiction

private lemma detects.stats (h : detects w) (hq : Fintype.card K % 4 = 1) :
    B w = 3 ∧ netPerm w = 1 ∧ parity invBit w = false ∧ parity charBit w = false ∧
      parity d1Bit w = false ∧
      (evalOpenPath K hq w = mellinOp K hq 2 0 ∨ evalOpenPath K hq w = mellinOp K hq 0 2) := by
  obtain ⟨x, y, l, rfl, hx, hy, hl⟩ := h.shape
  obtain ⟨ex, bx, nx, ix, cx, dx⟩ := free_eval hq hx
  obtain ⟨ey, by', ny, iy, cy, dy⟩ := free_eval hq hy
  rw [bound_append, net_prod, evalOpenPath_append, parity_append, parity_append charBit,
    parity_append d1Bit, ix, cx, dx, ex, bx, nx]
  rcases hl with rfl | rfl <;>
    norm_num [ey, parity, charBit, invBit, d1Bit, evalOpenPath, evalOpenLetter, openPathNormBound,
      openLetterNormBound, netPerm] at by' ny ⊢ <;> exact ⟨by', ny, iy, cy, dy⟩

private lemma detects.bound (h : detects w) : B w = 3 := by
  obtain ⟨_, _, _, _, hk, _⟩ := test_field
  exact (h.stats hk).1

private lemma detects.no_short (h : detects w) (s : MixedReduction w v) (hl : len v < len w) :
    False := by
  have he := (cheap v).trans (pow_le_pow_right₀ (by norm_num) (show len v ≤ 2 by
    have := h.1
    omega))
  rw [s.1, h.bound] at he
  norm_num at he

end Diagnostic

section SecondMoment

variable (hq : Fintype.card K % 4 = 1) {w v a b : OpenPath}
local notation "M" => evalOpenPath K hq

private lemma square_rotate (A D : Matrix Kˣ Kˣ ℝ) :
    (A * D * (A * D)).trace = (D * A * (D * A)).trace := by
  rw [← sq, ← sq, Matrix.trace_mul_pow_comm_of_ne_zero _ _ (by decide : 2 ≠ 0)]

private lemma detects.square (h : detects w) :
    |(M w * M w).trace / N - 1| ≤ 20000000 / Real.sqrt q := by
  have ht := square_test hq
  simp only [openPathNormTrace, evalOpenPath, evalOpenLetter, Matrix.mul_one] at ht
  rcases (h.stats hq).2.2.2.2.2 with he | he <;> rw [he]
  · exact ht
  rw [mellinOp_zero_two_eq_d0_conj hq, Matrix.mul_assoc (maskMat K true false),
    square_rotate]
  simp only [Matrix.mul_assoc, maskMat_d0_mul_self, Matrix.mul_one, ← mellinOp_two_zero hq]
  exact ht

include hq in
private lemma conf_square (f : Kˣ → ℝ) :
    (U * diagonal f * (U * diagonal f)).trace =
      ((∑ x, f x) ^ 2 - ∑ x, f x ^ 2) / q := by
  rw [Matrix.trace, sq, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_ite_eq' Finset.univ x
    (fun y ↦ f y ^ 2) |>.trans (ite_eq_left (Finset.mem_univ _)), ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, mul_mul_mul_comm, confTorusOp_mul_swap hq]
  simp only [eq_comm (a := y) (b := x)]
  split_ifs with he
  · subst y
    ring
  ring

private lemma mixed_square (hw : MixedGap w) (hp : netPerm w = 1) (hb : B w = 3) :
    |(U * M w * (U * M w)).trace| ≤ 45 := by
  obtain ⟨f, hf, he⟩ := plain_diag hq (mixed_cost hw).2 hp
  have ht := (mixedGap_bound hq hw).2
  rw [openPathNormTrace, he, trace_diagonal, abs_div, Nat.abs_cast, hb,
    div_le_iff₀ (by positivity)] at ht
  have hn : N ≤ q := by rw [card_units_real hq]; linarith
  have hs : |∑ x, f x| ≤ 6 * Real.sqrt q := by
    refine ht.trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_)
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity), mul_assoc 6, Real.mul_self_sqrt
      (by positivity)]
    ring
  have hx : (∑ x, f x) ^ 2 ≤ 36 * q := by
    have := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at this
    norm_num at this
    exact this
  have hy : ∑ x, f x ^ 2 ≤ 9 * q := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (9 : ℝ)) fun x _ ↦ ?_).trans ?_
    · have h := hf x
      rw [hb] at h
      nlinarith [sq_abs (f x), abs_nonneg (f x)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  rw [he, conf_square hq, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
  have hz : 0 ≤ ∑ x, f x ^ 2 := by positivity
  exact abs_le.mpr (by constructor <;> linarith [sq_nonneg (∑ x, f x)])

private lemma one_square {z : Bool} (hw : OneUMixedGap z w) (hb : B w = 3) :
    |(M w * M w).trace| ≤ 45 := by
  have aux {v : OpenPath} {g : List DetLetter} (hv : MixedGap v) (hp : netPerm v = 1)
      (hg : (Row5ResidualSingleMellin.splitMasks g).2 = []) (he : B v = 3) :
      |(U * (M v * M (g.map .det)) * (U * (M v * M (g.map .det)))).trace| ≤ 45 := by
    have hm : IsMaskPermWord g := by
      intro l hl
      have h := (masks_stats hg).1 (.det l) (List.mem_map.mpr ⟨l, hl, rfl⟩)
      intro he
      subst l
      exact h
    rw [← evalOpenPath_append]
    apply mixed_square hq (extendMixed hv hm)
    · rw [net_prod, hp, (masks_stats hg).2, one_mul]
    rw [bound_append, openPathNormBound_map_det, mul_one, he]
  cases hw with
  | @left v g i j hv hp hg =>
    rw [bound_append, bound_append, openPathNormBound_map_det, one_mul,
      show B [u] = 1 by simp [openPathNormBound, openLetterNormBound], one_mul] at hb
    have he := aux (g := g) hv hp (by rw [hg]) hb
    simp only [evalOpenPath_append, evalOpenPath, evalOpenLetter, evalDetLetter,
      Matrix.mul_one, Matrix.mul_assoc _ U]
    rw [square_rotate, Matrix.mul_assoc U]
    exact he
  | @right v g i j hv hp hg =>
    rw [bound_append, bound_append, openPathNormBound_map_det, mul_one,
      show B [u] = 1 by simp [openPathNormBound, openLetterNormBound], mul_one] at hb
    have he := aux (g := g) hv hp (by rw [hg]) hb
    obtain ⟨f, _, ef⟩ := plain_diag hq (mixed_cost hv).2 hp
    obtain ⟨t, _, et⟩ := plain_diag hq (masks_stats (g := g) (by rw [hg])).1
      (masks_stats (g := g) (by rw [hg])).2
    simp only [evalOpenPath_append, evalOpenPath, evalOpenLetter, evalDetLetter,
      Matrix.mul_one, Matrix.mul_assoc _ U]
    rw [square_rotate, Matrix.mul_assoc U, ef, et, diagonal_mul_diagonal]
    simpa only [ef, et, diagonal_mul_diagonal, mul_comm (f _) (t _)] using he

private def secondTarget (w : OpenPath) : Prop :=
  (inactive w ∧ w.countP confBit = 0 ∧ |openPathNormTrace K hq w| ≤ 6 / Real.sqrt q) ∨
    |(M w * M w).trace| ≤ 45

private lemma change_cut (h : secondTarget hq (a ++ b)) : secondTarget hq (b ++ a) := by
  unfold secondTarget at *
  rw [openPathNormTrace_append_comm, evalOpenPath_append, square_rotate, ← evalOpenPath_append]
  simp only [inactive, List.mem_append, List.countP_append] at h ⊢
  rw [add_comm]
  exact h.imp_left fun he ↦ ⟨fun i j hi ↦ he.1 i j hi.symm, he.2⟩

private lemma empty_axis (h : secondTarget hq w) : secondTarget hq (.mellin 0 0 :: w) := by
  have he : M (.mellin 0 0 :: w) = M w := by
    rw [evalOpenPath, evalOpenLetter, zero_op hq, Matrix.one_mul]
  unfold secondTarget openPathNormTrace at *
  rw [he]
  refine h.imp_left fun ht ↦ ⟨?_, by simpa [confBit] using ht.2⟩
  intro i j hi
  rcases List.mem_cons.mp hi with h | h
  · simpa using h
  exact ht.1 i j h

private lemma terminal_target (hw : MixedTerminal w) (hb : B w = 3) : secondTarget hq w := by
  have aux {x : OpenPath} (hx : MixedGap x ∨ ∃ c, OneUMixedGap c x) (he : B x = 3) :
      secondTarget hq x := by
    rcases hx with hx | ⟨_, hx⟩
    · obtain ⟨ho, ht⟩ := mixedGap_bound hq hx
      exact .inl ⟨(plain_stats ho).1, (plain_stats ho).2, by norm_num [he] at ht; exact ht⟩
    exact .inr (one_square hq hx he)
  have strip {x : OpenPath} {i j : ℕ} (hx : 2 ≤ B x) (he : B [.mellin i j] * B x = 3) :
      i = 0 ∧ j = 0 := by
    by_contra! hn
    have ht : 2 ≤ B [.mellin i j] := by
      have h : 2 ≤ (i + 1) * (j + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        omega
      change 2 ≤ ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * 1
      rw [mul_one]
      exact_mod_cast h
    nlinarith
  have h0 : B [.mellin 0 0] = 1 := by norm_num [openPathNormBound, openLetterNormBound]
  cases hw with
  | @single i j x hx =>
    have he : B [.mellin i j] * B x = 3 := by rw [← bound_append]; exact hb
    obtain ⟨rfl, rfl⟩ := strip (mixed_stats hx).1 he
    rw [h0, one_mul] at he
    exact empty_axis hq (aux hx he)
  | @pair i j k l x hx =>
    have hp : 2 ≤ B ([.mellin i j] ++ x) := by
      rw [bound_append]
      exact (mixed_stats hx).1.trans (le_mul_of_one_le_left (openPathNormBound_nonneg _)
        (bound_ge_one _))
    rw [bound_append, mul_comm] at hb
    obtain ⟨rfl, rfl⟩ := strip hp hb
    rw [h0, one_mul, bound_append] at hb
    obtain ⟨rfl, rfl⟩ := strip (mixed_stats hx).1 hb
    rw [h0, one_mul] at hb
    exact change_cut hq (a := [.mellin 0 0]) (b := .mellin 0 0 :: x)
      (empty_axis hq (empty_axis hq (aux hx hb)))

private lemma detects.reject (hw : detects w) (s : MixedReduction w v)
    (hv : RotClosure MixedTerminal v) : False := by
  obtain ⟨F, _, _, _, hk, hc⟩ := test_field
  have hb := s.1.trans hw.bound
  have ht : secondTarget hk v := by
    obtain ⟨a, b, rfl, h⟩ := hv
    exact change_cut hk (terminal_target hk h (by rw [bound_append, mul_comm, ← bound_append, hb]))
  let X := evalOpenPath F hk w
  let Y := evalOpenPath F hk v
  let L := (Fintype.card Fˣ : ℝ)
  have hX : Quartet.matOpNormLe X 3 := hw.bound ▸ matOpNormLe_evalOpenPath_uncond hk w
  have hY : Quartet.matOpNormLe Y 3 := hb ▸ matOpNormLe_evalOpenPath_uncond hk v
  have hn : Near X Y 10100 := by
    apply (s.2 F hk).mono
    rw [hw.bound]
    have hl : (len w : ℝ) ≤ 3 := by exact_mod_cast hw.1
    nlinarith [sq_nonneg (3 - (len w : ℝ)), Nat.cast_nonneg (α := ℝ) (len w),
      pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2]
  have h₁ := NonRetainedDetSheafPush.abs_trace_sub_le_of_near (hn.mul_left hX)
  have h₂ := NonRetainedDetSheafPush.abs_trace_sub_le_of_near (hn.mul_right hY)
  have h₃ : |(X * X).trace / L - 1| ≤ 20000000 / Real.sqrt (Fintype.card F) := hw.square hk
  have he : Real.sqrt (Fintype.card F : ℝ) = 5 ^ 14 := by
    rw [hc, Nat.cast_pow, Nat.cast_ofNat, show 28 = 14 * 2 by rfl, pow_mul,
      Real.sqrt_sq (by positivity)]
  have hd : L = 5 ^ 28 - 1 := by unfold L; rw [card_units_real hk, hc]; norm_num
  rw [he, hd] at h₃
  rcases ht with ⟨hi, hu, ht⟩ | ht
  · obtain ⟨l, hl, hbl, _, e⟩ := inactive_plain hk hi hu
    have hx : ∃ f, X = convMat f := by
      unfold X
      rcases (hw.stats hk).2.2.2.2.2 with h | h <;>
        rw [h, mellinOp_eq_convMat_mellinKernel] <;> exact ⟨_, rfl⟩
    obtain ⟨f, hf⟩ := hx
    have ho : |openPathNormTrace F hk l| ≤ 2 * B l / Real.sqrt (Fintype.card F) := by
      rw [hbl, hb, openPathNormTrace, ← e]
      norm_num
      exact ht
    have hxy : |(X * Y).trace / L| ≤ 27 / Real.sqrt (Fintype.card F) := by
      rw [hf] at hX ⊢
      have hx := AppendixAOrdinary.mixed hk hl ho hX
      rw [hbl, hb, ← e] at hx
      norm_num at hx
      exact hx
    rw [he, hd] at hxy
    linarith [(abs_le.mp h₁).2, (abs_le.mp h₃).1, (abs_le.mp hxy).2]
  change |(Y * Y).trace| ≤ 45 at ht
  linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).2, (abs_le.mp h₃).1, (abs_le.mp ht).2]

end SecondMoment

section Exclusion

variable {w v a b : OpenPath}

private def clean (w : OpenPath) : Prop :=
  ∀ l ∈ w, l = .ordinary 0 ∨ l = .mellin 0 0 ∨ l = m ∨ l = .mellin 0 2

private lemma clean.append (h : clean (a ++ b)) : clean a ∧ clean b :=
  ⟨fun l hl ↦ h l (List.mem_append_left _ hl), fun l hl ↦ h l (List.mem_append_right _ hl)⟩

private lemma clean.stats (h : clean w) :
    netPerm w = 1 ∧ parity invBit w = false ∧ parity charBit w = false ∧
      parity d1Bit w = false ∧ (inactive w → B w = 1) := by
  induction w with
  | nil => simp [netPerm, parity, openPathNormBound]
  | cons l w ih =>
    obtain ⟨hn, hi, hc, hd, hb⟩ := ih fun s hs ↦ h s (List.mem_cons_of_mem _ hs)
    rw [show l :: w = [l] ++ w from rfl, net_prod, parity_append, parity_append charBit,
      parity_append d1Bit, bound_append, hn, hi, hc, hd]
    refine ⟨?_, ?_, ?_, ?_, fun he ↦ ?_⟩
    · rcases h l List.mem_cons_self with rfl | rfl | rfl | rfl <;> simp [netPerm]
    · rcases h l List.mem_cons_self with rfl | rfl | rfl | rfl <;> rfl
    · rcases h l List.mem_cons_self with rfl | rfl | rfl | rfl <;> rfl
    · rcases h l List.mem_cons_self with rfl | rfl | rfl | rfl <;> rfl
    rw [hb fun i j hij ↦ he i j (List.mem_cons_of_mem _ hij)]
    rcases h l List.mem_cons_self with rfl | rfl | rfl | rfl
    · norm_num [openPathNormBound, openLetterNormBound]
    · norm_num [openPathNormBound, openLetterNormBound]
    · exact absurd (he 2 0 List.mem_cons_self).1 (by decide)
    exact absurd (he 0 2 List.mem_cons_self).2 (by decide)

private lemma detects.cleanPath (h : detects w) : clean w := by
  have free {x : OpenPath} (hx : len x = 0) : clean x := by
    intro l hl
    obtain ⟨hp, hi, _⟩ := free_letters hx
    rcases hp l hl with h | ⟨i, j, rfl⟩
    · exact .inl h
    obtain ⟨rfl, rfl⟩ := hi _ _ hl
    exact .inr (.inl rfl)
  obtain ⟨x, y, l, rfl, hx, hy, hl⟩ := h.shape
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · exact free hx _ hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact .inr (.inr hl)
  exact free hy _ hs

private lemma detects.no_det (h : detects w) (d : DetLetter) : OpenLetter.det d ∉ w := by
  intro hd
  simpa using h.cleanPath _ hd

private lemma detects.active (h : detects w) : ¬ inactive w :=
  fun hi ↦ by linarith [h.bound, h.cleanPath.stats.2.2.2.2 hi]

private lemma detects.no_conv (h : detects (a ++ b))
    (hc : ConvolutionGap (b ++ (correction a).map .det)) : False := by
  obtain ⟨ha, hb⟩ := h.cleanPath.append
  have he : netPerm (b ++ (correction a).map .det) = 1 := by
    rw [net_prod, hb.stats.1]
    simp [correction, ha.stats.2.1, netPerm]
  have hx : MixedGap (b ++ (correction a).map .det) ∨
      ∃ c, OneUMixedGap c (b ++ (correction a).map .det) := by
    rcases hc with hm | hm | ⟨_, hn⟩
    · exact .inl hm
    · exact .inr hm
    contradiction
  obtain ⟨hz, hi, _⟩ := mixed_stats hx
  have h₁ := hb.stats.2.2.2.2 fun i j hij ↦ hi i j (List.mem_append_left _ hij)
  rw [bound_append, openPathNormBound_map_det, h₁] at hz
  norm_num at hz

private lemma ordinary_inactive (h : IsClosedOrdinaryPath w) : inactive w := by
  intro i j hm
  let l := OpenLetter.mellin i j
  have no {x : OpenPath} (hx : IsOrdinaryGap x) : l ∉ x := fun hl ↦ hx _ hl
  have red {x y : OpenPath} (hr : OrdinaryReduction x y) : l ∈ x ↔ l ∈ y := by
    induction hr <;> simp_all [l]
  obtain ⟨x, y, rfl, v, hr, a, b, rfl, ht⟩ := h
  have hn : l ∉ b ++ a := by
    generalize b ++ a = t at ht ⊢
    cases ht with
    | fixed ha => exact no ha
    | single ha hb =>
      simp only [List.mem_append, List.mem_singleton, no ha, no hb, l]
      simp
    | pair _ ha hb => exact no (two_gap ha hb)
  exact False.elim (hn (List.mem_append.mpr
    (List.mem_append.mp ((red hr).mp (List.mem_append.mpr (List.mem_append.mp hm).symm))).symm))

private lemma chain_inactive {gs : List (List DetLetter)} (ha : IsOrdinaryGap a) :
    inactive (a ++ chainPath gs) := by
  obtain ⟨k, hk⟩ := chain_spelling gs
  intro i j hm
  rw [hk, List.mem_append] at hm
  exact False.elim (hm.elim (ha _) (by simp))

private lemma old_second (hw : RestartClosed w) : ¬ detects w := by
  induction hw <;> intro h
  case rotate _ ih => exact ih h.rotate
  case marked ha _ _ => exact h.active (chain_inactive ha)
  case sheaf ha _ => exact h.active (chain_inactive ha)
  case ordinary ho => exact h.active (ordinary_inactive ho)
  case mixed hm =>
    obtain ⟨x, y, rfl, v, s, hv⟩ := hm
    exact h.rotate.reject s hv
  case shorten s hl _ _ => exact h.no_short s hl
  case convolution _ hg => exact h.no_conv hg
  case reflected hr =>
    obtain ⟨x, y, rfl, _⟩ := hr
    exact h.no_det (.perm permRr) (by simp)
  case axis ha =>
    have he := h.bound
    rcases ha with rfl | rfl <;> norm_num [openPathNormBound, openLetterNormBound] at he
  case drop => exact h.no_det .confStep (by simp)

private lemma even_second (h : detects w) (he : EvenCore w) : False := by
  obtain ⟨x, y, rfl, _, _, _, ⟨_, hd | ⟨_, hc⟩⟩ | ⟨k, hk, hd⟩⟩ := he
  · exact Bool.false_ne_true (h.cleanPath.append.1.stats.2.2.2.1.symm.trans hd)
  · exact Bool.false_ne_true (h.cleanPath.stats.2.2.1.symm.trans hc)
  have hm : k + 1 ∈ degrees x := by rw [hd]; simp
  obtain ⟨l, hl, hl'⟩ := List.mem_filterMap.mp hm
  rcases h.cleanPath.append.1 l hl with rfl | rfl | rfl | rfl <;> simp at hl'

private lemma extended_second (hw : ExtendedRestartClosed w) : ¬ detects w := by
  induction hw <;> intro h
  case old ho => exact old_second ho h
  case columns _ _ hp => exact hp ((net_prod _ _).symm.trans h.cleanPath.stats.1)
  case first => exact absurd (h.cleanPath _ List.mem_cons_self) (by simp)
  case one => exact h.no_det .confStep (by simp)
  case triple =>
    apply h.no_det (.perm _)
    exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  case even he => exact even_second h he
  case odd ho =>
    obtain ⟨x, y, rfl, _, _, hi⟩ := ho
    exact Bool.false_ne_true (h.cleanPath.append.2.stats.2.1.symm.trans hi)
  case rotate _ ih => exact ih h.rotate
  case rewrite hl he _ ih =>
    apply ih
    exact ⟨hl.trans h.1, fun k _ _ _ hk ↦ by
      rw [← h.2 k hk, openPathNormTrace, openPathNormTrace, he k hk]⟩
  case shorten s hl _ _ => exact h.no_short s hl
  case drop => exact h.no_det .confStep (by simp)

/-- The second Chebyshev polynomial on the first Mellin axis. -/
def wave63dNewWitness : OpenPath := [m]

theorem wave63dNewWitness_not_extended : ¬ ExtendedRestartClosed wave63dNewWitness :=
  fun h ↦ extended_second h ⟨by decide, fun _ _ _ _ _ ↦ rfl⟩

end Exclusion

section Unfold

variable {p r w v : OpenPath} (hq : Fintype.card K % 4 = 1)
local notation "M" => evalOpenPath K hq

private lemma cost_le (w : OpenPath) : B w ≤ 160 ^ len w :=
  (openPathNormBound_le_two_pow_complexity w).trans (by gcongr; norm_num)

/-- Translate each column separately. The original diagonal becomes the row at one. -/
def unfoldColumns (A : Matrix Kˣ Kˣ ℝ) : Matrix Kˣ Kˣ ℝ :=
  Matrix.of fun t x ↦ A (t * x) x

/-- Control all superpositions of the translated columns at once. -/
def UnfoldedColumns (w : OpenPath) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (hk : Fintype.card k % 4 = 1),
    Quartet.matOpNormLe (unfoldColumns (evalOpenPath k hk w)) (436 * 160 ^ len w)

private lemma of_trace_le (he : |(M w).trace| ≤ 436 * 160 ^ len w * Real.sqrt N) :
    |openPathNormTrace K hq w| ≤ 872 * 160 ^ len w / Real.sqrt q := by
  have hd : 1 / Real.sqrt N ≤ 2 / Real.sqrt q := by
    have hu := two_div_sqrt_card_units_le hq
    simp only [div_eq_mul_inv] at hu ⊢
    linarith [show 0 ≤ (Real.sqrt q)⁻¹ by positivity]
  rw [openPathNormTrace, abs_div, Nat.abs_cast]
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ N)).trans ?_
  rw [← Real.mul_self_sqrt (by positivity : 0 ≤ N)]
  rw [Real.sqrt_mul_self (by positivity), mul_div_mul_right _ _ (by positivity : Real.sqrt N ≠ 0)]
  convert mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 436 * 160 ^ len w) using 1 <;>
    ring

theorem UnfoldedColumns.trace (h : UnfoldedColumns w) :
    |openPathNormTrace K hq w| ≤ 872 * 160 ^ len w / Real.sqrt q := by
  have he : |(M w).trace| ≤ 436 * 160 ^ len w * Real.sqrt N := by
    simpa [unfoldColumns, Matrix.trace, Matrix.mulVec, dotProduct, Pi.single_apply] using
      (h K hq).abs_dotProduct_mulVec_le (Pi.single 1 1) (fun _ ↦ 1)
  exact of_trace_le hq he

private lemma unfold_left {A X : Matrix Kˣ Kˣ ℝ} {b : Bool} (ha : Cov false b A) :
    unfoldColumns (A * X) = A * unfoldColumns X * maskMat K b false := by
  ext t x
  rw [maskMat, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, unfoldColumns,
    Matrix.of_apply, Matrix.mul_apply]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun r ↦ ?_
  have he : A (t * x) (r * x) = maskVal K b false x * A t r := by
    simpa [maskVal, scale, twist, mul_comm] using ha t r x
  simp only [Equiv.coe_mulRight, unfoldColumns, Matrix.of_apply, he]
  ring

theorem UnfoldedColumns.left (h : UnfoldedColumns w)
    (hp : ∀ l ∈ p, IsOddInvDilationLetter l) (hi : parity invBit p = false) :
    UnfoldedColumns (p ++ w) := by
  intro k _ _ _ hk
  have hc := cov_path hk hp
  rw [hi] at hc
  rw [evalOpenPath_append, unfold_left hc, wordComplexity_append, pow_add]
  refine matOpNormLe_mono' (Quartet.matOpNormLe_mul
    (Quartet.matOpNormLe_mul (matOpNormLe_evalOpenPath_uncond hk _) (h k hk))
      (matOpNormLe_maskMat k _ _)) ?_
  rw [mul_one, mul_left_comm]
  gcongr
  exact cost_le _

theorem UnfoldedColumns.right (h : UnfoldedColumns w)
    (hv : IsOrdinaryGap v) (hp : netPerm v = 1) : UnfoldedColumns (w ++ v) := by
  intro k _ _ _ hk
  obtain ⟨f, _, e⟩ := plain_diag hk hv hp
  have he : unfoldColumns (evalOpenPath k hk w * evalOpenPath k hk v) =
      unfoldColumns (evalOpenPath k hk w) * evalOpenPath k hk v := by
    rw [e]
    ext
    simp [unfoldColumns]
  rw [evalOpenPath_append, he, wordComplexity_append, pow_add, ← mul_assoc]
  refine matOpNormLe_mono' (Quartet.matOpNormLe_mul (h k hk)
    (matOpNormLe_evalOpenPath_uncond hk _)) ?_
  gcongr
  exact cost_le _

/-- Centering fills the missing value at ratio one in the off-identity estimate. -/
theorem centered_entry (hr : MellinBlock false r) (hz : Centered r) (x y : Kˣ) :
    |M r x y| ≤ 436 * 160 ^ len r / Real.sqrt q := by
  have hc := cov_path hq hr.1
  rw [hr.2.1, hr.2.2] at hc
  have he (a b : Kˣ) : M r a b = M r 1 (a⁻¹ * b) := by
    simpa [scale, twist] using (hc a b a⁻¹).symm
  rw [he]
  by_cases h : x⁻¹ * y = 1
  · have ht : openPathNormTrace K hq r = M r 1 1 := by
      simp only [openPathNormTrace, Matrix.trace, diag_apply]
      rw [Finset.sum_congr rfl (g := fun _ ↦ M r 1 1)
        (fun z _ ↦ by simpa using he z z), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (by positivity : N ≠ 0)]
    rw [h, ← ht]
    exact centered_restart_trace hq hr hz
  refine (mellin_block_off_one hq hr.1 _ h).trans ?_
  gcongr <;> norm_num

theorem centered_ordinary (hr : MellinBlock false r) (hz : Centered r) (hv : IsOrdinaryGap v) :
    |openPathNormTrace K hq (v ++ r)| ≤ 436 * 160 ^ len (v ++ r) / Real.sqrt q := by
  rw [openPathNormTrace, evalOpenPath_append, abs_div, Nat.abs_cast, Matrix.trace]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  calc
    _ ≤ (∑ _x : Kˣ, 160 ^ len v * (436 * 160 ^ len r / Real.sqrt q)) / N := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity)
      intro x _
      rw [diag_apply, Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        ((AppendixAOrdinary.row hq _ hv x).trans (cost_le _))
        (by positivity : 0 ≤ 436 * 160 ^ len r / Real.sqrt q))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (centered_entry hq hr hz y x) (abs_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, wordComplexity_append, pow_add,
        mul_div_cancel_left₀ _ (by positivity : N ≠ 0)]
      ring

/-- A diagonal restart is tested on the multiplicative translates of its weights. -/
def Sampled (d : OpenPath) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (hk : Fintype.card k % 4 = 1),
    ∃ f : kˣ → ℝ, evalOpenPath k hk d = diagonal f ∧
      Quartet.matOpNormLe (Matrix.of fun t x ↦ f (t * x) / Real.sqrt (Fintype.card k))
        (160 ^ len d)

private lemma sample_cost (d : OpenPath) : (1 : ℝ) ≤ 160 ^ len d :=
  one_le_pow₀ (by norm_num)

theorem sampled_shift : Sampled [.det (.mask false true)] := by
  intro k _ _ _ hk
  refine ⟨maskVal k false true, by simp [evalOpenPath, evalOpenLetter, evalDetLetter, maskMat],
    matOpNormLe_mono' ?_ (sample_cost _)⟩
  have hm := Quartet.matOpNormLe_mul (matOpNormLe_maskMat k true false)
    (Quartet.matOpNormLe_mul (matOpNormLe_permTorusMat k permRj) (matOpNormLe_confTorusOp hk))
  rw [one_mul, one_mul] at hm
  convert hm using 1
  ext t x
  rw [maskMat, Matrix.diagonal_mul, permRj_mul_apply,
    AppendixASheaf.confTorusOp_apply hk, Matrix.of_apply]
  simp only [maskVal, Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one, Units.val_mul]
  rw [div_eq_inv_mul, mul_left_comm, ← Int.cast_mul, ← map_mul, mul_sub, Units.mul_inv]

theorem sampled_ordinary_two : Sampled [.ordinary 2] := by
  intro k _ _ _ hk
  refine ⟨torusVertexV k, ?_, matOpNormLe_mono' ?_ (sample_cost _)⟩
  · simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one, ordinaryOp,
      show 2 - 1 = (1 : ℕ) by decide, U_one_eval_half]
  have hm := Quartet.matOpNormLe_mul (matOpNormLe_permTorusMat k permRj)
    (Quartet.matOpNormLe_mul (matOpNormLe_maskMat k true false) (matOpNormLe_hadW hk))
  rw [one_mul, one_mul] at hm
  convert hm using 1
  ext t x
  rw [Matrix.of_apply, permRj_mul_apply, maskMat, Matrix.diagonal_mul]
  change _ = maskVal k true false t⁻¹ * hadW k t⁻¹ x
  rw [hadW, conf_d0_conf_apply hk, inv_inv, mul_comm x t, ← mul_div_assoc, ← mul_assoc]
  simp only [maskVal, Bool.false_eq_true, ite_false, ite_true, mul_one]
  rw [quadraticChar_mul_self_unit _ (t⁻¹).ne_zero, one_mul]

theorem Sampled.restart (hp : Sampled p) (hr : MellinBlock false r) (hz : Centered r) :
    UnfoldedColumns (p ++ r) := by
  intro k _ _ _ hk
  obtain ⟨f, hf, hn⟩ := hp k hk
  let c := Real.sqrt (Fintype.card k)
  have hc : 0 < c := by unfold c; positivity
  let g := fun t ↦ c * evalOpenPath k hk r t 1
  have hg : ∀ t, |g t| ≤ 436 * 160 ^ len r := by
    intro t
    rw [show g t = _ from rfl, abs_mul, abs_of_pos hc, mul_comm]
    exact (le_div_iff₀ hc).mp (centered_entry hk hr hz _ _)
  have he : unfoldColumns (evalOpenPath k hk (p ++ r)) =
      diagonal g * Matrix.of (fun t x ↦ f (t * x) / c) := by
    have hh := cov_path hk hr.1
    rw [hr.2.1, hr.2.2] at hh
    ext t x
    have htx : evalOpenPath k hk r (t * x) x = evalOpenPath k hk r t 1 := by
      simpa [scale, twist, mul_comm] using hh t 1 x
    simp only [evalOpenPath_append, hf, unfoldColumns, Matrix.of_apply, Matrix.diagonal_mul,
      htx, g]
    field_simp
  rw [he, wordComplexity_append, add_comm, pow_add, ← mul_assoc]
  exact Quartet.matOpNormLe_mul (Quartet.matOpNormLe_diagonal (by positivity) hg) hn

/-- The part of the squared norm that couples distinct input columns.
Signs are retained in the sum. -/
def distinctColumns (A : Matrix Kˣ Kˣ ℝ) (v : Kˣ → ℝ) : ℝ :=
  ∑ t, ∑ x, ∑ y, if x = y then 0 else A (t * x) x * v x * (A (t * y) y * v y)

private lemma energy_split (A : Matrix Kˣ Kˣ ℝ) (v : Kˣ → ℝ) :
    let z := unfoldColumns A *ᵥ v
    z ⬝ᵥ z = distinctColumns A v + ∑ x, (∑ t, A t x ^ 2) * v x ^ 2 := by
  intro z
  have he (x : Kˣ) : ∑ t, A t x ^ 2 = ∑ t, A (t * x) x ^ 2 :=
    (Fintype.sum_equiv (Equiv.mulRight x) _ _ fun _ ↦ rfl).symm
  simp_rw [he, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun x t ↦ A (t * x) x ^ 2 * v x ^ 2)]
  unfold distinctColumns
  rw [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [z, Matrix.mulVec, dotProduct, unfoldColumns, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single x]
  · simp [sq]
    ring
  · intro y _ hy
    simp [Ne.symm hy, mul_comm]
  simp

private lemma energy_le {A : Matrix Kˣ Kˣ ℝ} {c : ℝ} (ha : Quartet.matOpNormLe A c)
    (v : Kˣ → ℝ) :
    let z := unfoldColumns A *ᵥ v
    z ⬝ᵥ z ≤ distinctColumns A v + c ^ 2 * (v ⬝ᵥ v) := by
  intro z
  unfold z
  rw [energy_split, dotProduct, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [← sq]
  exact mul_le_mul_of_nonneg_right (col_sq ha x) (sq_nonneg _)

/-- In the last step only the constant input vector is needed. The estimate
is on the suffix alone, independently of which balanced block precedes it. -/
def SumTest (w : OpenPath) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (hk : Fintype.card k % 4 = 1),
    distinctColumns (evalOpenPath k hk w) (fun _ ↦ 1) ≤
      (435 * 160 ^ len w) ^ 2 * (Fintype.card kˣ : ℝ)

theorem SumTest.trace (h : SumTest w) (hp : MellinBlock false p) :
    |openPathNormTrace K hq (p ++ w)| ≤ 872 * 160 ^ len (p ++ w) / Real.sqrt q := by
  let v : Kˣ → ℝ := fun _ ↦ 1
  let z := unfoldColumns (M w) *ᵥ v
  have h₁ : v ⬝ᵥ v = N := by simp [v, dotProduct]
  have hz : Real.sqrt (z ⬝ᵥ z) ≤ 436 * 160 ^ len w * Real.sqrt N := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, (energy_le (matOpNormLe_evalOpenPath_uncond hq w) v).trans ?_⟩
    rw [h₁, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ N)]
    have ht := pow_le_pow_left₀ (openPathNormBound_nonneg w) (cost_le w) 2
    refine (add_le_add (h K hq) (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ N))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((160 : ℝ) ^ len w)])
      (by positivity)
  have hc := cov_path hq hp.1
  rw [hp.2.1, hp.2.2] at hc
  have he : (M (p ++ w)).trace = (Pi.single 1 1) ⬝ᵥ (M p *ᵥ z) := by
    have ht : (M (p ++ w)).trace =
        (Pi.single 1 1) ⬝ᵥ (unfoldColumns (M (p ++ w)) *ᵥ v) := by
      simp [Matrix.trace, unfoldColumns, Matrix.mulVec, dotProduct, Pi.single_apply, v]
    rw [ht, evalOpenPath_append, unfold_left hc,
      Paley.FreeProb.Row5RuleAndCenterClosing.maskMat_false_false, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  apply of_trace_le
  rw [he, wordComplexity_append, pow_add]
  refine ((matOpNormLe_evalOpenPath_uncond hq p).abs_dotProduct_mulVec_le _ _).trans ?_
  have ht : Pi.single (1 : Kˣ) (1 : ℝ) ⬝ᵥ Pi.single 1 1 = 1 := by
    simp [dotProduct, Pi.single_apply]
  rw [ht, Real.sqrt_one, mul_one]
  refine (mul_le_mul (cost_le p) hz (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  ring

end Unfold

section Closure

variable {w v p r : OpenPath}

open Row5ArbitraryDegreeMobiusClosurePush in
theorem inverse_restart_trace (hq : Fintype.card K % 4 = 1)
    {π σ : Equiv.Perm (Fin 3)} (hm : IsInverseMovingPair π σ)
    (hp : MellinBlock false p) (hr : MellinBlock false r) (hz : Centered r) :
    let w := p ++ [.det (.perm π)] ++ (r ++ [.det (.perm σ)])
    |openPathNormTrace K hq w| ≤ 10000 * 160 ^ len w / Real.sqrt q := by
  intro w
  have ha := cov_path hq hp.1
  have hb := cov_path hq hr.1
  rw [hp.2.1, hp.2.2] at ha
  rw [hr.2.1, hr.2.2] at hb
  have ht := abs_trace_inverseMoving hq (π := π) (σ := σ) ha
    (matOpNormLe_evalOpenPath_uncond hq p) hb (matOpNormLe_evalOpenPath_uncond hq r)
    hm (C := 436 * 160 ^ len r) (centered_restart_trace hq hr hz)
  rw [openPathNormTrace, abs_div, Nat.abs_cast]
  simp only [w, evalOpenPath_append, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  refine ht.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hpr : (160 : ℝ) ^ (len p + len r) ≤ 160 ^ len w := by
    apply pow_le_pow_right₀ (by norm_num)
    simp only [w, wordComplexity_append]
    omega
  rw [pow_add] at hpr
  have hn := openPathNormBound_nonneg r
  have he := mul_le_mul (mul_le_mul_of_nonneg_left (cost_le p) (by norm_num : (0 : ℝ) ≤ 4))
    (add_le_add (cost_le r) (le_refl (436 * 160 ^ len r))) (by positivity) (by positivity)
  linarith [show (0 : ℝ) ≤ 160 ^ len w by positivity]

/-- Initial estimates before deterministic normalization. -/
inductive RestartSeed : OpenPath → Prop
  | old {w : OpenPath} (h : ExtendedRestartClosed w) : RestartSeed w
  | centered {v r : OpenPath} (hv : IsOrdinaryGap v)
      (hr : MellinBlock false r) (hz : Centered r) : RestartSeed (v ++ r)
  | unfolded {w : OpenPath} (h : UnfoldedColumns w) : RestartSeed w
  | inverse {p r : OpenPath} {π σ : Equiv.Perm (Fin 3)}
      (hm : Row5ArbitraryDegreeMobiusClosurePush.IsInverseMovingPair π σ)
      (hp : MellinBlock false p) (hr : MellinBlock false r) (hz : Centered r) :
      RestartSeed (p ++ [.det (.perm π)] ++ (r ++ [.det (.perm σ)]))
  | sum {p w : OpenPath} (hp : MellinBlock false p) (h : SumTest w) : RestartSeed (p ++ w)
  | rotate {a b : OpenPath} (h : RestartSeed (b ++ a)) : RestartSeed (a ++ b)

theorem RestartSeed.trace (hq : Fintype.card K % 4 = 1)
    (h : RestartSeed w) :
    |openPathNormTrace K hq w| ≤ 10000 * 160 ^ len w / Real.sqrt q := by
  induction h with
  | rotate _ ih =>
    rw [openPathNormTrace_append_comm, wordComplexity_append_comm]
    exact ih
  | old h => exact (h.trace hq).trans (by gcongr; norm_num)
  | centered hv hr hz => exact (centered_ordinary hq hr hz hv).trans (by gcongr; norm_num)
  | unfolded h => exact (h.trace hq).trans (by gcongr; norm_num)
  | inverse hm hp hr hz => exact inverse_restart_trace hq hm hp hr hz
  | sum hp h => exact (h.trace hq hp).trans (by gcongr; norm_num)

/-- Normalization may expand a word once. The rules with a recursive error term
consume at least one letter of complexity at each application. -/
inductive GeneralRestartClosed : OpenPath → Prop
  | seed {w : OpenPath} (h : RestartSeed w) : GeneralRestartClosed w
  | normalize {w v : OpenPath} (s : MixedReduction w v) (hl : len v < 4 * len w)
      (h : RestartSeed v) : GeneralRestartClosed w
  | rotate {a b : OpenPath} (h : GeneralRestartClosed (b ++ a)) : GeneralRestartClosed (a ++ b)
  | adj {w : OpenPath} (h : GeneralRestartClosed w) : GeneralRestartClosed (OpenPath.adj w)
  | rewrite {w v : OpenPath} (hl : len v ≤ len w)
      (he : ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (hk : Fintype.card k % 4 = 1),
        evalOpenPath k hk w = evalOpenPath k hk v)
      (h : GeneralRestartClosed v) : GeneralRestartClosed w
  | shorten {w v : OpenPath} (s : MixedReduction w v) (hl : len v < len w)
      (h : GeneralRestartClosed v) : GeneralRestartClosed w
  | drop {n : ℕ} {g h : OpenPath} (a b : OpenPath) (s : TransportedGap n g h)
      (hn : n ≤ 40 * len g) (hw : GeneralRestartClosed (a ++ h ++ b)) :
      GeneralRestartClosed (a ++ [u] ++ g ++ [u] ++ b)

theorem GeneralRestartClosed.old (h : ExtendedRestartClosed w) : GeneralRestartClosed w :=
  .seed (.old h)

theorem GeneralRestartClosed.unfolded (h : UnfoldedColumns w) : GeneralRestartClosed w :=
  .seed (.unfolded h)

theorem GeneralRestartClosed.centered (hv : IsOrdinaryGap v)
    (hr : MellinBlock false r) (hz : Centered r) : GeneralRestartClosed (v ++ r) :=
  .seed (.centered hv hr hz)

private lemma pay (hq : Fintype.card K % 4 = 1) {j : ℕ} (hl : j < 4 * len w)
    {c : ℝ} (hc : c ≤ 374 * ((len w : ℝ) ^ 2 + 1))
    (hd : |openPathNormTrace K hq w - openPathNormTrace K hq v| ≤ c * B w / N)
    (hv : |openPathNormTrace K hq v| ≤ 10000 * 160 ^ j / Real.sqrt q) :
    |openPathNormTrace K hq w| ≤ 10000 * 160 ^ (4 * len w) / Real.sqrt q := by
  have hb := openPathNormBound_nonneg w
  have he : c * B w ≤ 3740 * 160 ^ (4 * len w) := by
    refine (mul_le_mul_of_nonneg_right hc hb).trans ?_
    have hm : (3 : ℝ) ^ len w ≤ 160 ^ (4 * len w) := by
      refine le_trans (b := (160 : ℝ) ^ len w) (by gcongr; norm_num) ?_
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [poly_cost w]
  have ht := abs_add_le (openPathNormTrace K hq w - openPathNormTrace K hq v)
    (openPathNormTrace K hq v)
  rw [sub_add_cancel] at ht
  have hu := (hd.trans (div_le_div_of_nonneg_right he (by positivity : 0 ≤ N))).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (sqrt_card_le_card_units hq))
  refine ht.trans ((add_le_add hu hv).trans ?_)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hr : (160 : ℝ) ^ (j + 1) ≤ 160 ^ (4 * len w) :=
    pow_le_pow_right₀ (by norm_num) hl
  rw [pow_succ] at hr
  linarith [show (0 : ℝ) ≤ 160 ^ j by positivity]

theorem GeneralRestartClosed.trace (hq : Fintype.card K % 4 = 1)
    (h : GeneralRestartClosed w) :
    |openPathNormTrace K hq w| ≤ 10000 * 160 ^ (4 * len w) / Real.sqrt q := by
  induction h with
  | seed h => exact (h.trace hq).trans (by gcongr <;> first | omega | norm_num)
  | normalize s hl h =>
    have hd := s.abs_trace_sub_le hq
    rw [← card_units_real hq] at hd
    exact pay hq hl (by linarith) hd (h.trace hq)
  | rotate _ ih =>
    rw [openPathNormTrace_append_comm, wordComplexity_append_comm]
    exact ih
  | adj _ ih =>
    rw [openPathNormTrace_adj, wordComplexity_adj]
    exact ih
  | rewrite hl he _ ih =>
    rw [openPathNormTrace, he K hq]
    exact ih.trans (by gcongr; norm_num)
  | shorten s hl _ ih =>
    have hd := s.abs_trace_sub_le hq
    rw [← card_units_real hq] at hd
    exact pay hq (by omega) (by linarith) hd ih
  | @drop n g h a b s hn _ ih =>
    refine pay hq ?_ ?_ (s.remove hq a b) ih
    · simp only [wordComplexity_append, wordComplexity_cons, wordComplexity_nil,
        OpenLetter.complexity, s.cost.2]
      omega
    let x := a ++ [u] ++ g ++ [u] ++ b
    have hn' : (n : ℝ) ≤ 40 * (len x : ℝ) := by
      exact_mod_cast hn.trans (Nat.mul_le_mul_left _ (by
        simp only [x, wordComplexity_append]; omega))
    change (n : ℝ) + 2 ≤ 374 * ((len x : ℝ) ^ 2 + 1)
    nlinarith [sq_nonneg ((len x : ℝ) - 1)]

theorem openWordCancellationOn_generalRestartClosed :
    OpenWordCancellationOn GeneralRestartClosed :=
  ⟨10000, 160 ^ 4, by norm_num, by norm_num, fun _ h _ _ _ _ hk _ ↦ by
    rw [← pow_mul]
    exact h.trace hk⟩

theorem general_restart_reduction (P : OpenPath → Prop) :
    OpenWordCancellationOn P ↔
      OpenWordCancellationOn (fun w ↦ P w ∧ ¬ GeneralRestartClosed w) := by
  refine ⟨fun h ↦ h.mono fun _ hw ↦ hw.1, fun h ↦ ?_⟩
  exact (openWordCancellationOn_or openWordCancellationOn_generalRestartClosed h).mono
    fun w hw ↦ (em (GeneralRestartClosed w)).imp_right fun hn ↦ ⟨hw, hn⟩

theorem general_restart_residual_iff :
    Paley.FreeProb.Rows6To23.OpenWordCancellationStmt ↔
      OpenWordCancellationOn (fun w ↦ AdmissibleOpenPath w ∧ ¬ GeneralRestartClosed w) :=
  openWordCancellationStmt_iff.trans (general_restart_reduction _)

theorem extended_to_general_residual :
    OpenWordCancellationOn (fun w ↦ AdmissibleOpenPath w ∧ ¬ ExtendedRestartClosed w) ↔
      OpenWordCancellationOn (fun w ↦ AdmissibleOpenPath w ∧ ¬ GeneralRestartClosed w) :=
  extended_restart_residual_iff.symm.trans general_restart_residual_iff

theorem general_restart_mellin_only_iff :
    MellinOnlyOpenWordCancellationStmt ↔ OpenWordCancellationOn
      (fun w ↦ (IsMellinOnlyPath w ∧ AdmissibleOpenPath w) ∧ ¬ GeneralRestartClosed w) :=
  mellinOnlyOpenWordCancellationStmt_iff.trans (general_restart_reduction _)

open Paley.FreeProb in
theorem row5_of_general_residual (h : OpenWordCancellationOn
    (fun w ↦ (IsMellinOnlyPath w ∧ AdmissibleOpenPath w) ∧ ¬ GeneralRestartClosed w)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c68634297_of_mellinOnly_openWord (general_restart_mellin_only_iff.mpr h)

open Paley.FreeProb in
theorem row6_of_general_residual (h : OpenWordCancellationOn
    (fun w ↦ (IsMellinOnlyPath w ∧ AdmissibleOpenPath w) ∧ ¬ GeneralRestartClosed w))
    (hedge : Row6AmalgArithmeticBridge.Row6ModelEdgeStmt) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_68030_of_mellinOnly_openWord_and_modelEdge
    (general_restart_mellin_only_iff.mpr h) hedge

end Closure

section Families

variable {w p r v : OpenPath}

private lemma stable_letter {l : DetLetter} (hl : IsOddInvDilationLetter (.det l)) :
    inPairStabGap [l] := by
  cases l with
  | confStep => exact inPairStabGap_confStep
  | mask i j =>
    cases j
    · cases i
      · unfold inPairStabGap
        decide
      exact inPairStabGap_d0
    exact False.elim hl
  | perm π =>
    change π = 1 ∨ π = permRj at hl
    rcases hl with rfl | rfl
    · unfold inPairStabGap
      decide
    exact inPairStabGap_Rj

/-- Inside the dilation alphabet an admissible word has at most one insertion. -/
private lemma pure_pairs {prev : Option Bool} {g : List DetLetter}
    (hw : ∀ l ∈ w, IsOddInvDilationLetter l) (ha : AdmissibleFrom prev g w)
    (hg : inPairStabGap g) :
    (effectivePairs w = [] ∧ ¬ HasOpenInsertion w) ∨
      (prev ≠ some false ∧ ∃ s, effectivePairs w = [s] ∧ s ≠ (0, 0)) := by
  induction w generalizing prev g with
  | nil => exact .inl ⟨rfl, by simp [HasOpenInsertion]⟩
  | cons l w ih =>
    have hl := hw l List.mem_cons_self
    have ht : ∀ x ∈ w, IsOddInvDilationLetter x := fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)
    cases l with
    | ordinary => exact False.elim hl
    | det d =>
      have ht := ih (prev := prev) (g := g ++ [d]) ht ha
        (inPairStabGap_append hg (stable_letter hl))
      simpa [effectivePairs, HasOpenInsertion, OpenLetter.isInsertion] using ht
    | mellin a b =>
      rw [AdmissibleFrom] at ha
      obtain ⟨he, _⟩ | ⟨hn, _⟩ := ih ht ha.2.2 inPairStabGap_nil
      · refine .inr ⟨fun h ↦ ha.2.1 h hg, if parity charBit w then (b, a) else (a, b),
          by rw [effectivePairs, he], ?_⟩
        have := ha.1
        split <;> simp <;> omega
      exact (hn rfl).elim

theorem pure_dilation_seed (hw : ∀ l ∈ w, IsOddInvDilationLetter l)
    (ha : AdmissibleOpenPath w) : RestartSeed w := by
  obtain ⟨_, hn⟩ | ⟨_, s, hs, hn⟩ := pure_pairs hw ha.2 inPairStabGap_nil
  · exact (hn ha.1).elim
  cases hi : parity invBit w with
  | true => exact .old (.odd ⟨[], w, rfl, by simp, hw, hi⟩)
  | false =>
    cases hc : parity charBit w with
    | true => exact .old (.even ⟨[], w, rfl, by simp, hw, hi,
        .inl ⟨rfl, .inr ⟨by simp, hc⟩⟩⟩)
    | false =>
      exact .centered (v := []) (by simp [IsOrdinaryGap]) ⟨hw, hi, hc⟩ (centered_single hs hn)

theorem pure_dilation_closed (hw : ∀ l ∈ w, IsOddInvDilationLetter l)
    (ha : AdmissibleOpenPath w) : GeneralRestartClosed w :=
  .seed (pure_dilation_seed hw ha)

theorem general_residual_exit (hw : AdmissibleOpenPath w ∧ ¬ GeneralRestartClosed w) :
    ∃ l ∈ w, ¬ IsOddInvDilationLetter l := by
  by_contra! h
  exact hw.2 (pure_dilation_closed h hw.1)

theorem wave63dNewWitness_separation :
    AdmissibleOpenPath wave63dNewWitness ∧ GeneralRestartClosed wave63dNewWitness ∧
      ¬ ExtendedRestartClosed wave63dNewWitness := by
  have ha : AdmissibleOpenPath wave63dNewWitness :=
    ⟨⟨m, List.mem_cons_self, rfl⟩, by simp [wave63dNewWitness, AdmissibleFrom]⟩
  exact ⟨ha, pure_dilation_closed (by simp [wave63dNewWitness, IsOddInvDilationLetter]) ha,
    wave63dNewWitness_not_extended⟩

theorem general_restart_strict :
    {w | AdmissibleOpenPath w ∧ ExtendedRestartClosed w} ⊂
      {w | AdmissibleOpenPath w ∧ GeneralRestartClosed w} := by
  obtain ⟨ha, he, hn⟩ := wave63dNewWitness_separation
  exact ⟨fun _ h ↦ ⟨h.1, .old h.2⟩, fun h ↦ hn (h (a := wave63dNewWitness) ⟨ha, he⟩).2⟩

theorem mixed_restart (hp : ∀ l ∈ p, IsOddInvDilationLetter l)
    (hi : parity invBit p = false) (hw : Sampled w) (hr : MellinBlock false r)
    (hz : Centered r) (hv : IsOrdinaryGap v) (h : netPerm v = 1) :
    GeneralRestartClosed (p ++ (w ++ r) ++ v) :=
  .unfolded (((hw.restart hr hz).left hp hi).right hv h)

private lemma strip_center {a b : ℕ} (hab : 0 < a + b) (i : ℕ) :
    Centered (.mellin a b :: (restartStrip i).map .det) := by
  have he (g : List DetLetter) : effectivePairs (g.map .det) = [] := by
    induction g with
    | nil => rfl
    | cons _ _ ih => exact ih
  refine centered_single (p := (a, b)) ?_ (by simp; omega)
  have hc := (strip_block i a b).2.2
  change xor false (parity charBit ((restartStrip i).map .det)) = false at hc
  rw [Bool.false_xor] at hc
  simp [effectivePairs, he, hc]

private lemma general_cons_rotate {l : OpenLetter} (h : GeneralRestartClosed (w ++ [l])) :
    GeneralRestartClosed (l :: w) :=
  .rotate (a := [l]) h

/-- Both ordinary degrees and all four Mellin indices are free. The right
block may include any number of pairs of conference steps and first masks. -/
theorem shifted_mixed_restarts {a b c d i j : ℕ} (ha : 0 < a + b) (hc : 0 < c + d)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (n : ℕ) :
    let w := [OpenLetter.ordinary i, .mellin a b, .det (.mask false true), .mellin c d] ++
      (restartStrip n).map .det ++ [.ordinary j]
    AdmissibleOpenPath w ∧ GeneralRestartClosed w := by
  intro w
  refine ⟨⟨⟨.ordinary i, by simp [w], rfl⟩, ?_⟩, ?_⟩
  · simp [w, AdmissibleFrom, admissibleFrom_append_det, ha, hc, hi, hj,
      isOutsidePairStabGap_d1]
  have ht := mixed_restart (p := [.mellin a b]) (v := [.ordinary j, .ordinary i])
    (by simp [IsOddInvDilationLetter]) rfl sampled_shift (strip_block n c d)
    (strip_center hc n) (by simp [IsOrdinaryGap]) (by simp [netPerm])
  simp only [w, List.append_assoc, List.cons_append, List.nil_append]
  refine general_cons_rotate ?_
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using ht

theorem ordinary_mixed_restarts {a b c d i j : ℕ} (ha : 0 < a + b) (hc : 0 < c + d)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (s n : ℕ) :
    let w := [OpenLetter.ordinary i, .mellin a b] ++ (restartStrip s).map .det ++
      [.ordinary 2, .mellin c d] ++ (restartStrip n).map .det ++ [.ordinary j]
    AdmissibleOpenPath w ∧ GeneralRestartClosed w := by
  intro w
  refine ⟨⟨⟨.ordinary i, by simp [w], rfl⟩, ?_⟩, ?_⟩
  · simp [w, List.append_assoc, AdmissibleFrom, admissibleFrom_append_det, ha, hc, hi, hj]
  have hp := strip_block s a b
  have ht := mixed_restart (v := [.ordinary j, .ordinary i]) hp.1 hp.2.1
    sampled_ordinary_two (strip_block n c d) (strip_center hc n)
    (by simp [IsOrdinaryGap]) (by simp [netPerm])
  simp only [w, List.append_assoc, List.cons_append, List.nil_append]
  refine general_cons_rotate ?_
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using ht

end Families

section Normalization

open StabilizerStripping

variable {g h : List DetLetter} {w v p r : OpenPath}

/-- A context can include ordinary and Mellin letters on either side of the change. -/
def GeneralPeelsTo (w v : OpenPath) : Prop :=
  ∀ x y : OpenPath, GeneralRestartClosed (x ++ v ++ y) → GeneralRestartClosed (x ++ w ++ y)

theorem GeneralPeelsTo.refl (w : OpenPath) : GeneralPeelsTo w w := fun _ _ hw ↦ hw

theorem GeneralPeelsTo.trans (a : GeneralPeelsTo w v) (b : GeneralPeelsTo v p) :
    GeneralPeelsTo w p := fun x y hw ↦ a x y (b x y hw)

theorem GeneralPeelsTo.append (a : GeneralPeelsTo w v) (b : GeneralPeelsTo p r) :
    GeneralPeelsTo (w ++ p) (v ++ r) := by
  intro x y hw
  rw [← List.append_assoc] at hw
  have ht := b (x ++ v) y hw
  rw [List.append_assoc] at ht
  simpa only [List.append_assoc] using a x (p ++ y) ht

theorem GeneralPeelsTo.flatten {xs ys : List OpenPath} (h : List.Forall₂ GeneralPeelsTo xs ys) :
    GeneralPeelsTo xs.flatten ys.flatten := by
  induction h with
  | nil => exact .refl _
  | cons a _ ih => exact a.append ih

theorem GeneralPeelsTo.close (a : GeneralPeelsTo w v) (h : GeneralRestartClosed v) :
    GeneralRestartClosed w := by
  simpa using a [] [] (by simpa using h)

theorem GeneralPeelsTo.reduce (a : MixedReduction w v) (hl : len v < len w) :
    GeneralPeelsTo w v := by
  intro x y hw
  refine .shorten (((MixedReduction.refl _).append a).append (.refl _)) ?_ hw
  simp only [wordComplexity_append]
  omega

/-- The two spellings can contain arbitrary Möbius permutations and both masks.
No derivation by elementary collapses is needed. -/
theorem MixedReduction.same_form (he : detNormalForm g = detNormalForm h)
    (hl : h.length ≤ g.length) : MixedReduction (g.map .det) (h.map .det) := by
  refine ⟨by simp only [openPathNormBound_map_det], ?_⟩
  intro k _ _ _ hk
  have H := near_evalDetPath_nfMat hk h
  rw [← he] at H
  rw [wordComplexity_map_det, openPathNormBound_map_det, mul_one]
  refine ((near_evalDetPath_nfMat hk g).trans H.symm).mono ?_
  have hs : (h.length : ℝ) ^ 2 ≤ (g.length : ℝ) ^ 2 := by gcongr
  linarith [sq_nonneg (g.length : ℝ)]

theorem GeneralPeelsTo.same_form (he : detNormalForm g = detNormalForm h)
    (hl : h.length < g.length) : GeneralPeelsTo (g.map .det) (h.map .det) :=
  .reduce (MixedReduction.same_form he hl.le) (by simpa only [wordComplexity_map_det] using hl)

theorem GeneralPeelsTo.transport {n : ℕ} (s : TransportedGap n w v) (hn : n ≤ 40 * len w) :
    GeneralPeelsTo ([u] ++ w ++ [u]) v := by
  intro x y hw
  simpa only [List.append_assoc] using GeneralRestartClosed.drop x y s hn hw

theorem GeneralPeelsTo.permutation (π : Equiv.Perm (Fin 3)) :
    ∃ i j : Bool, let d := [OpenLetter.det (.mask i j), .det (.perm π)]
                  GeneralPeelsTo ([u] ++ d ++ [u]) d := by
  obtain ⟨i, j, n, hn, h⟩ := transported_mask π
  exact ⟨i, j, .transport h (hn.trans (by change 40 ≤ 40 * 2; decide))⟩

private lemma fix_two {π : Equiv.Perm (Fin 3)} (h : π 2 = 2) : π = 1 ∨ π = permRj := by
  have h₀ : π 0 ≠ 2 := h ▸ π.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h₁ : π 1 ≠ 2 := h ▸ π.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hn : π 0 ≠ π 1 := π.injective.ne (by decide)
  by_cases he : π 0 = 0
  · left
    apply Equiv.ext
    intro x
    fin_cases x
    · exact he
    · change π 1 = 1
      omega
    exact h
  right
  apply Equiv.ext
  intro x
  fin_cases x
  · change π 0 = 1
    omega
  · change π 1 = 0
    omega
  exact h

private def normalStrip (g : List DetLetter) :=
  (detNormalForm g).confWord.flatMap fun a ↦ [maskLetter a, .confStep, maskLetter a]

private lemma normal_strip (hc : stripStabilizer 1 0 (detNormalForm g).confWord = []) :
    ∀ d ∈ normalStrip g, IsOddInvDilationLetter (.det d) := by
  rw [stripStabilizer_eq_nil_iff] at hc
  intro d hd
  obtain ⟨a, ha, hd⟩ := List.mem_flatMap.mp hd
  have hs := hc a ha
  have hm' : IsOddInvDilationLetter (.det (maskLetter a)) := by
    have hv : a = 0 ∨ a = 2 := by
      revert hs
      fin_cases a <;> decide
    rcases hv with rfl | rfl <;> trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact hm'
  · trivial
  exact hm'

theorem normal_dilation (hg : inPairStabGap g) :
    ∀ l ∈ (normalGap (detNormalForm g)).map .det, IsOddInvDilationLetter l := by
  obtain ⟨hp, hm, hc⟩ := hg
  intro l hl
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
  rcases List.mem_append.mp hd with hd | hd
  · exact normal_strip hc d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · rcases hm with he | he <;> rw [he] <;> trivial
  exact fix_two hp

private lemma spelling_length (g : List DetLetter) :
    (normalGap (detNormalForm g)).length ≤ 3 * g.length + 2 := by
  have he (l : List (Fin 4)) :
      (l.flatMap fun a ↦ [maskLetter a, .confStep, maskLetter a]).length = 3 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp
      omega
  rw [normalGap, List.length_append, he]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (length_detNormalForm_confWord_le _)) 2

/-- The whole deterministic complement of the insertion may be in the pair
stabilizer, even when many individual letters leave it. -/
theorem one_mellin_stabilizer {a b : ℕ} (hab : 0 < a + b) (hg : inPairStabGap g) :
    let w := [.mellin a b] ++ g.map OpenLetter.det
    AdmissibleOpenPath w ∧ GeneralRestartClosed w := by
  intro w
  have ha : AdmissibleOpenPath [.mellin a b] :=
    ⟨⟨_, List.mem_cons_self, rfl⟩, by simp [AdmissibleFrom, hab]⟩
  refine ⟨admissibleOpenPath_append_det_right ha g,
    .normalize ((MixedReduction.refl _).append (.of_ordinary (.block (.refl g)))) ?_
      (pure_dilation_seed ?_ (admissibleOpenPath_append_det_right ha _))⟩
  · have := spelling_length g
    simp only [w, wordComplexity_append, wordComplexity_map_det, wordComplexity_cons,
      OpenLetter.complexity, wordComplexity_nil]
    split_ifs <;> omega
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · rw [List.mem_singleton.mp hl]
    trivial
  exact normal_dilation hg l hl

end Normalization

section Correlations

variable {p w : OpenPath}

/-- To cross a new gap, it suffices to bound the increase in signed
correlations. This local condition is required only at the gaps which
cannot be treated by covariance, diagonal multiplication or peeling. -/
def GapCorrelation (p w : OpenPath) : Prop :=
  0 < len p ∧ ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k]
    (hk : Fintype.card k % 4 = 1) (v : kˣ → ℝ),
    let z := unfoldColumns (evalOpenPath k hk w) *ᵥ v
    distinctColumns (evalOpenPath k hk (p ++ w)) v ≤
      B p ^ 2 * (z ⬝ᵥ z) + B (p ++ w) ^ 2 * (v ⬝ᵥ v)

private lemma growth (hp : 0 < len p) (w : OpenPath) :
    B p ^ 2 * (436 * 160 ^ len w) ^ 2 + 2 * B (p ++ w) ^ 2 ≤
      (436 * 160 ^ len (p ++ w)) ^ 2 := by
  have hv := openPathNormBound_nonneg p
  have ht : 2 * B p ≤ 160 ^ len p := by
    refine (mul_le_mul_of_nonneg_left (openPathNormBound_le_two_pow_complexity p)
      (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    have h : (2 : ℝ) ≤ 80 ^ len p := by
      exact le_trans (by norm_num : (2 : ℝ) ≤ 80 ^ 1) (pow_le_pow_right₀ (by norm_num) hp)
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2 : ℝ) ^ len p)).trans_eq
      (by rw [← mul_pow]; norm_num)
  rw [wordComplexity_append, pow_add, bound_append]
  have hl : B p * B w ≤ B p * 160 ^ len w :=
    mul_le_mul_of_nonneg_left (cost_le w) hv
  have h₁ := pow_le_pow_left₀ (mul_nonneg hv (openPathNormBound_nonneg w)) hl 2
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
    (sq_nonneg ((160 : ℝ) ^ len w))
  nlinarith only [h₁, h₂, sq_nonneg (B p * 160 ^ len w)]

theorem UnfoldedColumns.step (hw : UnfoldedColumns w) (hp : GapCorrelation p w) :
    UnfoldedColumns (p ++ w) := by
  intro k _ _ _ hk
  refine ⟨by positivity, fun v ↦ ?_⟩
  refine (energy_le (matOpNormLe_evalOpenPath_uncond hk _) v).trans ?_
  have ht := (hp.2 k hk v).trans (add_le_add
    (mul_le_mul_of_nonneg_left ((hw k hk).2 v) (sq_nonneg _)) le_rfl)
  refine (add_le_add ht le_rfl).trans ?_
  exact le_trans (by apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_right (growth hp.1 w) (Quartet.dotProduct_self_nonneg v))

/-- No two translated columns of a reflection meet. -/
theorem unfolded_reflection : UnfoldedColumns [.det (.perm permRr)] := by
  intro k _ _ _ hk
  let w : OpenPath := [.det (.perm permRr)]
  have he (v : kˣ → ℝ) : distinctColumns (evalOpenPath k hk w) v = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun x _ ↦
      Finset.sum_eq_zero fun y _ ↦ ?_
    simp only [w, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one,
      permTorusMat_permRr_apply, Units.val_mul]
    split_ifs with h hx hy
    · rfl
    · have h₁ : (1 + (t : k)) * x = 1 := by linear_combination hx
      have h₂ : (1 + (t : k)) * y = 1 := by linear_combination hy
      have hn : 1 + (t : k) ≠ 0 := left_ne_zero_of_mul_eq_one h₁
      exact (h (Units.ext (mul_left_cancel₀ hn (h₁.trans h₂.symm)))).elim
    all_goals simp
  refine matOpNormLe_mono' (a := B w) ⟨openPathNormBound_nonneg _, fun v ↦ ?_⟩ ?_
  · simpa only [he, zero_add] using energy_le (matOpNormLe_evalOpenPath_uncond hk w) v
  exact (cost_le w).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

end Correlations

section Chains

/-- Each stage has a dilation block and a general gap. They act from the right
end of the list first. The final word can itself be a mixed seed. -/
def restartRun (xs : List (OpenPath × OpenPath)) (w : OpenPath) : OpenPath :=
  xs.foldr (fun s v ↦ s.1 ++ (s.2 ++ v)) w

/-- The test only sees the current gap and the suffix. It does not require any
control on the trace or any test on the block to the left of the gap. -/
def localTests (xs : List (OpenPath × OpenPath)) (w : OpenPath) : Prop :=
  ∀ l p g r, xs = l ++ (p, g) :: r → g = [] ∨ GapCorrelation g (restartRun r w)

theorem unfolded_restart_run {xs : List (OpenPath × OpenPath)} {w : OpenPath}
    (hw : UnfoldedColumns w)
    (hd : ∀ s ∈ xs, (∀ a ∈ s.1, IsOddInvDilationLetter a) ∧ parity invBit s.1 = false)
    (hc : localTests xs w) : UnfoldedColumns (restartRun xs w) := by
  induction xs with
  | nil => exact hw
  | cons s xs ih =>
    obtain ⟨p, g⟩ := s
    have hp := hd (p, g) List.mem_cons_self
    have ht := ih (fun a ha ↦ hd a (List.mem_cons_of_mem _ ha))
      fun l b d r he ↦ hc ((p, g) :: l) b d r (by simp [he])
    refine UnfoldedColumns.left (p := p) (w := g ++ restartRun xs w) ?_ hp.1 hp.2
    rcases hc [] p g xs rfl with rfl | hg
    · exact ht
    exact ht.step hg

/-- Arbitrary degrees, ordinary gaps and permutations can occur at the tests.
The exterior ordinary gap is free when its product permutation is trivial. -/
theorem general_mixed_chain {xs : List (OpenPath × OpenPath)} {w v z : OpenPath}
    (hw : UnfoldedColumns w)
    (hd : ∀ s ∈ xs, (∀ a ∈ s.1, IsOddInvDilationLetter a) ∧ parity invBit s.1 = false)
    (hc : localTests xs w) (hv : IsOrdinaryGap v) (hp : netPerm v = 1)
    (hz : GeneralPeelsTo z (restartRun xs w ++ v)) : GeneralRestartClosed z :=
  hz.close (.unfolded ((unfolded_restart_run hw hd hc).right hv hp))

local notation "ρ" => OpenLetter.det (DetLetter.perm permRr)

/-- A triple encodes the two Mellin degrees followed by the length of a strip. -/
def stripPath (t : ℕ × ℕ × ℕ) : OpenPath :=
  .mellin t.1 t.2.1 :: (restartStrip t.2.2).map .det

def reflectedStages (xs : List (ℕ × ℕ × ℕ)) : List (OpenPath × OpenPath) :=
  xs.map fun t ↦ (stripPath t, [ρ])

def reflectedRun (xs : List (ℕ × ℕ × ℕ)) (last : ℕ × ℕ × ℕ) : OpenPath :=
  restartRun (reflectedStages xs) (stripPath last ++ [ρ])

private lemma reflected_cons (t last : ℕ × ℕ × ℕ) (xs : List (ℕ × ℕ × ℕ)) :
    reflectedRun (t :: xs) last = .mellin t.1 t.2.1 ::
      ((reflectionGap t.2.2).map .det ++ reflectedRun xs last) := by
  simp [reflectedRun, reflectedStages, restartRun, stripPath, reflectionGap]

theorem reflectedRun_admissible {xs : List (ℕ × ℕ × ℕ)} {last : ℕ × ℕ × ℕ}
    (h : ∀ t ∈ last :: xs, 0 < t.1 + t.2.1) : AdmissibleOpenPath (reflectedRun xs last) := by
  have ha : ∀ (prev : Option Bool) (g : List DetLetter),
      (prev = some false → isOutsidePairStabGap g) →
      AdmissibleFrom prev g (reflectedRun xs last) := by
    induction xs with
    | nil =>
      intro prev g hg
      have he : reflectedRun [] last =
          .mellin last.1 last.2.1 :: (reflectionGap last.2.2).map .det := by
        simp [reflectedRun, reflectedStages, restartRun, stripPath, reflectionGap]
      rw [he, AdmissibleFrom]
      exact ⟨h _ List.mem_cons_self, hg, admissibleFrom_append_det_right (w := []) trivial _⟩
    | cons t xs ih =>
      intro prev g hg
      rw [reflected_cons, AdmissibleFrom, admissibleFrom_append_det, List.nil_append]
      refine ⟨h _ (by simp), hg, ih ?_ _ _ (fun _ ↦ reflectionGap_outside _)⟩
      exact fun a ha ↦ h a (by simp at ha ⊢; tauto)
  refine ⟨?_, ha none [] (by simp)⟩
  cases xs with
  | nil => exact ⟨_, List.mem_cons_self, rfl⟩
  | cons => rw [reflected_cons]; exact ⟨_, List.mem_cons_self, rfl⟩

/-- For n + 1 reflected restarts there are n correlation tests. The last
reflection and every strip are unconditional, including all Mellin degrees. -/
theorem reflectedRun_closed {xs : List (ℕ × ℕ × ℕ)} {last : ℕ × ℕ × ℕ}
    (hc : ∀ l t r, xs = l ++ t :: r → GapCorrelation [ρ] (reflectedRun r last)) :
    GeneralRestartClosed (reflectedRun xs last) := by
  suffices UnfoldedColumns (reflectedRun xs last) from .unfolded this
  induction xs with
  | nil =>
    have hp := strip_block last.2.2 last.1 last.2.1
    exact unfolded_reflection.left hp.1 hp.2.1
  | cons t xs ih =>
    have ht := ih fun l a r he ↦ hc (t :: l) a r (by simp [he])
    have hp := strip_block t.2.2 t.1 t.2.1
    exact (ht.step (hc [] t xs rfl)).left hp.1 hp.2.1

/-- Any residual reflected word forces a specific off-diagonal failure on a
proper suffix, over one finite field and for one real superposition. -/
theorem reflectedRun_obstruction {xs : List (ℕ × ℕ × ℕ)} {last : ℕ × ℕ × ℕ}
    (hn : ¬ GeneralRestartClosed (reflectedRun xs last)) :
    ∃ l t r, xs = l ++ t :: r ∧
      ∃ (k : Type) (_ : Field k) (_ : Fintype k) (_ : DecidableEq k)
        (hk : Fintype.card k % 4 = 1) (v : kˣ → ℝ),
        let w := reflectedRun r last
        let z := unfoldColumns (evalOpenPath k hk w) *ᵥ v
        B [ρ] ^ 2 * (z ⬝ᵥ z) + B ([ρ] ++ w) ^ 2 * (v ⬝ᵥ v) <
          distinctColumns (evalOpenPath k hk ([ρ] ++ w)) v := by
  by_contra! he
  apply hn
  apply reflectedRun_closed
  intro l t r h
  refine ⟨by decide, ?_⟩
  intro k h₁ h₂ h₃ hk v
  exact le_of_not_gt (he l t r h k h₁ h₂ h₃ hk v)

/-- Even when all the intermediate tests are unavailable, one unweighted
test on the suffix suffices. It is independent of the first block. -/
theorem reflectedRun_sum {xs : List (ℕ × ℕ × ℕ)} {last : ℕ × ℕ × ℕ}
    (h : SumTest (ρ :: reflectedRun xs last)) (t : ℕ × ℕ × ℕ) :
    GeneralRestartClosed (reflectedRun (t :: xs) last) :=
  .seed (.sum (strip_block t.2.2 t.1 t.2.1) h)

theorem reflectedRun_residual {xs : List (ℕ × ℕ × ℕ)} {last : ℕ × ℕ × ℕ}
    (hl : 0 < last.1 + last.2.1) (hn : ¬ GeneralRestartClosed (reflectedRun xs last)) :
    4 ≤ xs.length + 1 ∧ ∀ t r, xs = t :: r → ¬ SumTest (ρ :: reflectedRun r last) := by
  refine ⟨?_, ?_⟩
  · cases xs with
    | nil => exact (hn (reflectedRun_closed (by simp))).elim
    | cons t xs =>
      cases xs with
      | nil =>
        have ht := RestartSeed.inverse (π := permRr) (σ := permRr)
          (by unfold Row5ArbitraryDegreeMobiusClosurePush.IsInverseMovingPair
                     Row5TwoPermMellinClosurePush.Moving
              decide)
          (strip_block t.2.2 t.1 t.2.1) (strip_block last.2.2 last.1 last.2.1)
          (strip_center hl last.2.2)
        apply (hn (.seed ?_)).elim
        simpa [reflectedRun, reflectedStages, restartRun, stripPath, List.append_assoc] using ht
      | cons s xs =>
        cases xs with
        | nil =>
          have ht := ExtendedRestartClosed.triple (i := false) (j := false) (k := false)
            (l := false) (a := false) (b := false) (strip_block t.2.2 t.1 t.2.1)
            (strip_block s.2.2 s.1 s.2.1) (strip_block last.2.2 last.1 last.2.1)
          apply (hn (.old ?_)).elim
          simpa [reflectedRun, reflectedStages, restartRun, stripPath, turnBlock,
            List.append_assoc] using ht
        | cons => simp
  rintro t r rfl h
  exact hn (reflectedRun_sum h t)

end Chains

section Corrected

open StabilizerStripping
variable {w p v : OpenPath}

private lemma balanced_correction (hp : ∀ l ∈ p, IsOddInvDilationLetter l) :
    MellinBlock false ((correction p).reverse.map .det ++ p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · simp only [correction, List.mem_map, List.mem_reverse, List.mem_cons, List.not_mem_nil,
        or_false] at hl
      obtain ⟨a, ha, rfl⟩ := hl
      rcases ha with rfl | rfl
      · cases parity invBit p <;> simp [IsOddInvDilationLetter]
      trivial
    exact hp l hl
  · simp only [correction, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append]
    change xor false (xor (decide ((if parity invBit p then permRj else 1) = permRj))
      (parity invBit p)) = false
    cases parity invBit p <;> decide
  simp only [correction, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append]
  change xor (charBit (.det (.mask (parity charBit p) false))) (xor false (parity charBit p)) =
    false
  cases parity charBit p <;> rfl

private lemma centered_correction (hz : Centered p) :
    Centered ((correction p).reverse.map .det ++ p) := by
  simpa [Centered, correction, effectivePairs, phaseDegree] using hz

/-- Simultaneously remove both parity restrictions from a centered block.
The two corrections cancel exactly and use four deterministic letters. -/
theorem normalized_centered {z : OpenPath} (h : MixedReduction w (z ++ (v ++ p)))
    (hl : len (z ++ (v ++ p)) + 4 < 4 * len w)
    (hp : ∀ l ∈ p ++ z, IsOddInvDilationLetter l) (hz : Centered (p ++ z))
    (hv : IsOrdinaryGap v) : GeneralRestartClosed w := by
  let d := (correction (p ++ z)).map OpenLetter.det
  let e := (correction (p ++ z)).reverse.map OpenLetter.det
  have hd : IsOrdinaryGap (v ++ d) :=
    gap_append hv (by simp [d, correction, IsOrdinaryGap])
  have hc := RestartSeed.centered hd (balanced_correction hp) (centered_correction hz)
  have hi : MixedReduction w (z ++ ((v ++ d) ++ (e ++ p))) := by
    constructor
    · rw [← h.1]
      simp only [bound_append, d, e, openPathNormBound_map_det, mul_one, one_mul]
    intro k _ _ _ hk
    have he : evalOpenPath k hk (v ++ p) = evalOpenPath k hk ((v ++ d) ++ (e ++ p)) := by
      simp only [evalOpenPath_append, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (evalOpenPath k hk d), correction_inv hk, Matrix.one_mul]
    rw [evalOpenPath_append, ← he, ← evalOpenPath_append]
    exact h.2 k hk
  refine .normalize hi ?_ (.rotate ?_)
  · simp only [wordComplexity_append] at hl ⊢
    have hd' : len d = 2 := rfl
    have he' : len e = 2 := rfl
    omega
  simpa only [List.append_assoc, e] using hc

theorem centered_any_parity (hp : ∀ l ∈ p, IsOddInvDilationLetter l)
    (hz : Centered p) (hv : IsOrdinaryGap v) (hl : 2 ≤ len (v ++ p)) :
    GeneralRestartClosed (v ++ p) := by
  apply normalized_centered (p := p) (v := v) (z := []) (.refl _) _ _ _ hv
  · simp only [List.nil_append]
    omega
  · simpa
  simpa

/-- Only the conference labels of the normal form are restricted. Neither
the final Klein mask nor the permutation must fix the pair chart. -/
theorem one_mellin_normal {a b : ℕ} (hab : 0 < a + b) (g : List DetLetter)
    (hg : stripStabilizer 1 0 (detNormalForm g).confWord = []) :
    let w := [.mellin a b] ++ g.map OpenLetter.det
    AdmissibleOpenPath w ∧ GeneralRestartClosed w := by
  intro w
  by_cases h : g = []
  · subst g
    exact one_mellin_stabilizer hab inPairStabGap_nil
  let z := (normalStrip g).map OpenLetter.det
  let v := [OpenLetter.det (maskLetter (detNormalForm g).mask), .det (.perm (detNormalForm g).perm)]
  let p := [OpenLetter.mellin a b]
  have ha : AdmissibleOpenPath p := ⟨⟨_, List.mem_cons_self, rfl⟩, by simp [p, AdmissibleFrom, hab]⟩
  refine ⟨admissibleOpenPath_append_det_right ha g, .rotate ?_⟩
  have he : (normalGap (detNormalForm g)).map OpenLetter.det = z ++ v := by
    rw [normalGap, List.map_append]
    rfl
  have hred : MixedReduction (g.map .det ++ p) (z ++ (v ++ p)) := by
    rw [← List.append_assoc, ← he]
    exact (MixedReduction.of_ordinary (.block (.refl g))).append (.refl _)
  have hd : ∀ l ∈ p ++ z, IsOddInvDilationLetter l := by
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · rw [List.mem_singleton.mp hl]
      trivial
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
    exact normal_strip hg d hd
  refine normalized_centered hred ?_ hd ?_ (by simp [IsOrdinaryGap, v, maskLetter])
  · rw [← List.append_assoc, ← he]
    have := spelling_length g
    have hg' := List.length_pos_of_ne_nil h
    simp only [wordComplexity_append, wordComplexity_map_det, p, wordComplexity_cons,
      OpenLetter.complexity, wordComplexity_nil]
    split_ifs <;> omega
  have ha' := admissibleOpenPath_append_det_right ha (normalStrip g)
  obtain ⟨_, hf⟩ | ⟨_, s, hs, hn⟩ := pure_pairs hd ha'.2 inPairStabGap_nil
  · exact (hf ha'.1).elim
  exact centered_single hs hn

end Corrected

section Slides

/-- The parity is read after normalization. The slide itself keeps the
original spelling of the gap, so it has no cost in word complexity. -/
def slidMellin (g : List DetLetter) (a b : ℕ) : OpenLetter :=
  if parity charBit ((normalGap (detNormalForm g)).map .det) then
    .mellin b a
  else
    .mellin a b

theorem slidMellin_cost (g : List DetLetter) (a b : ℕ) :
    (slidMellin g a b).complexity = (OpenLetter.mellin a b).complexity ∧
      openLetterNormBound (slidMellin g a b) = openLetterNormBound (.mellin a b) := by
  unfold slidMellin
  split <;> simp [OpenLetter.complexity, openLetterNormBound, add_comm, mul_comm]

/-- Unlike an exact dilation slide this can incur a puncture error. The
two normalizations cost at most 44 times the squared length of the gap,
in units of the norm bound of the insertion. -/
theorem mellin_slide_normal {g : List DetLetter} (hg : inPairStabGap g) (a b : ℕ) :
    MixedReduction ([.mellin a b] ++ g.map .det) (g.map .det ++ [slidMellin g a b]) := by
  have hb : B [slidMellin g a b] = B [.mellin a b] := by
    simp [openPathNormBound, (slidMellin_cost g a b).2]
  refine ⟨by rw [bound_append, bound_append, hb, mul_comm], ?_⟩
  intro k _ _ _ hk
  have he := mellin_slide_block hk (normal_dilation hg) a b
  rw [eval_normalGap hk] at he
  have hs : evalOpenPath k hk [.mellin a b] * nfMat k (detNormalForm g) =
      nfMat k (detNormalForm g) * evalOpenPath k hk [slidMellin g a b] := by
    simp only [slidMellin, evalOpenPath, Matrix.mul_one]
    split <;> rename_i h <;> simpa [h, evalOpenLetter] using he
  have hn := near_evalDetPath_nfMat hk g
  have hl := hn.mul_left (matOpNormLe_evalOpenPath_uncond hk [.mellin a b])
  have hr := hn.symm.mul_right (matOpNormLe_evalOpenPath_uncond hk [slidMellin g a b])
  rw [hs] at hl
  rw [hb] at hr
  rw [evalOpenPath_append, evalOpenPath_append, bound_append, openPathNormBound_map_det,
    mul_one, wordComplexity_append, wordComplexity_map_det]
  refine (hl.trans hr).mono ?_
  rw [mul_comm (B _), ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (openPathNormBound_nonneg _)
  rw [← add_mul]
  push_cast
  gcongr <;> norm_num

/-- Disjoint replacements share one budget, independent of their number. -/
theorem mixed_reduction_flatten {xs ys : List OpenPath} (h : List.Forall₂ MixedReduction xs ys) :
    MixedReduction xs.flatten ys.flatten := by
  induction h with
  | nil => exact .refl _
  | cons a _ ih => exact a.append ih

theorem slides_close {xs ys : List OpenPath} (h : List.Forall₂ MixedReduction xs ys)
    (hl : len ys.flatten = len xs.flatten) (hp : 0 < len xs.flatten)
    (hy : RestartSeed ys.flatten) : GeneralRestartClosed xs.flatten :=
  .normalize (mixed_reduction_flatten h) (by omega) hy

end Slides

section Consecutive

/-- An algebraic run of any length. These can occur as the targets of
reductions. Two consecutive blocks here would violate the raw gap test. -/
def phaseRun (xs : List (ℕ × ℕ)) : OpenPath :=
  xs.flatMap fun t ↦ [.mellin t.1 t.2, u, .det (.mask true false)]

theorem phaseRun_data (xs : List (ℕ × ℕ)) :
    MellinBlock false (phaseRun xs) ∧ phaseDegree (phaseRun xs) = -(xs.length : ℤ) := by
  induction xs with
  | nil => exact ⟨⟨by simp [phaseRun], rfl, rfl⟩, by simp [phaseRun, phaseDegree]⟩
  | cons t xs ih =>
    obtain ⟨⟨hs, hi, hc⟩, hd⟩ := ih
    change MellinBlock false (.mellin t.1 t.2 :: u :: .det (.mask true false) :: phaseRun xs) ∧
      _ = _
    have he : parity invBit (.det (.mask true false) :: phaseRun xs) = false := by
      change xor false (parity invBit (phaseRun xs)) = false
      rw [Bool.false_xor, hi]
    have hf : parity charBit (.det (.mask true false) :: phaseRun xs) = true := by
      change xor true (parity charBit (phaseRun xs)) = true
      rw [hc]
      rfl
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [List.forall_mem_cons]
      exact ⟨trivial, trivial, trivial, hs⟩
    · change xor false (xor false (parity invBit (.det (.mask true false) :: phaseRun xs))) = _
      rw [he]
      rfl
    · change xor false (xor true (parity charBit (.det (.mask true false) :: phaseRun xs))) = _
      rw [hf]
      rfl
    change phaseDegree (.mellin t.1 t.2 :: u :: .det (.mask true false) :: phaseRun xs) = _
    simp only [phaseDegree, he, hf, hd, List.length_cons, Nat.cast_add, Nat.cast_one]
    simp

theorem phaseRun_closed {xs : List (ℕ × ℕ)} (hx : xs ≠ []) {v : OpenPath}
    (hv : IsOrdinaryGap v) : GeneralRestartClosed (v ++ phaseRun xs) := by
  obtain ⟨hp, he⟩ := phaseRun_data xs
  exact .centered hv hp (centered_phase (by rw [he]; simpa))

theorem phaseRun_gap (a b : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    ¬ AdmissibleOpenPath (phaseRun (a :: b :: xs)) := by
  intro h
  have ht := h.2
  simp only [phaseRun, List.flatMap_cons, List.cons_append, List.nil_append,
    AdmissibleFrom] at ht
  exact ht.2.2.2.1 trivial (inPairStabGap_append inPairStabGap_confStep inPairStabGap_d0)

end Consecutive

end Paley.Arithmetic.AppendixAColumnL2
