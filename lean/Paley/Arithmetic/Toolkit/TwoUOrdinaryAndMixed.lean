/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.OrdinaryChains
import all Paley.Arithmetic.Toolkit.OrdinaryChains
import Paley.Arithmetic.MellinAndOpenWordSealing

/-!
# Adjacent conference steps and mixed ordinary paths

A change of marks reduces each nonzero interior label to the cubic Legendre kernel.
For a circulant against an ordinary gap, the ratio fibers have size at most two
unless the gap is diagonal. In that case only the ordinary trace matters.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAOrdinary

open Matrix AppendixAAdmissible AppendixAS3 AppendixASheaf AppendixAL2 AppendixAColumnL2
open MellinOnlyPathClassification Row5TwoUCollapse AppendixAMellinStep AppendixAMellinMulti
open Paley.FreeProb.Row5FromMellinOnlyOpenWord Paley.FreeProb.Row5DetRuleAndCenterComplete
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)

local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)
local notation "M" => evalOpenPath K hq
local notation "B" => openPathNormBound
local notation "χ" => fun z : K => (quadraticChar K z : ℝ)
local notation "U" => confTorusOp K

include hq in
/-- The cubic kernel in terms of the normalized Legendre trace. -/
theorem conf_d0_conf_apply (x y : Kˣ) :
    (U * maskMat K true false * U) x y =
      χ x * torusVertexV K (y * x⁻¹) / Real.sqrt q := by
  let t := y * x⁻¹
  let F := fun u : K => χ (u * (u - 1) * (u - t.val))
  have hz : (∑ u : K, F u) = ∑ u : Kˣ, F u := by
    rw [sum_units_eq_sub F]
    simp [F]
  rw [torusVertexV_eq_legendreV hq, LegendreSymPower.legendreV, hz,
    Matrix.mul_apply, Finset.sum_div, Finset.mul_sum, Finset.sum_div]
  apply Fintype.sum_equiv (Equiv.mulLeft x).symm
  intro z
  obtain ⟨u, rfl⟩ := (Equiv.mulLeft x).surjective z
  rw [Equiv.symm_apply_apply, maskMat, Matrix.mul_diagonal,
    AppendixASheaf.confTorusOp_apply hq,
    AppendixASheaf.confTorusOp_apply hq]
  simp only [show (Equiv.mulLeft x) u = x * u from rfl,
    maskVal, ite_true, Bool.false_eq_true, ite_false,
    mul_one, Units.val_mul, F, t, Units.val_inv_eq_inv_val]
  rw [Basic.quadraticChar_sub_comm hq, ← mul_sub_one,
    show (x : K) * u - y = x * (u - y * (x : K)⁻¹) by field_simp]
  simp only [map_mul, Int.cast_mul]
  field_simp
  linear_combination χ x * χ u * χ (u - 1) * χ (((u : K) * x - y) / x) *
    quadraticChar_mul_self_unit _ x.ne_zero

include hq in
theorem conf_d0_conf_diag (x : Kˣ) :
    (U * maskMat K true false * U) x x = -χ x / q := by
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  rw [conf_d0_conf_apply hq, mul_inv_cancel, torusVertexV_eq_legendreV hq,
    Units.val_one, legendreV_one, ← mul_div_assoc, div_div,
    Real.mul_self_sqrt (by positivity), mul_neg_one]

include hq in
/-- The full torus, including the singular parameter one. -/
theorem abs_conf_d0_conf_le (x y : Kˣ) :
    |(U * maskMat K true false * U) x y| ≤ 2 / Real.sqrt q := by
  let t := y * x⁻¹
  rw [conf_d0_conf_apply hq, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul]
  have hx : |χ x| = 1 := by
    rcases quadraticChar_dichotomy x.ne_zero with h | h <;> simp [h]
  rw [hx, one_mul]
  exact div_le_div_of_nonneg_right (abs_torusVertexV_le_two hq t) (by positivity)

/-- Every ratio fiber is small, with no exceptional dilations. -/
theorem abs_diagSum_ordinary_le {w : OpenPath} (hw : IsOrdinaryGap w)
    (hp : netPerm w ≠ 1) (t : Kˣ) : |∑ x, M w (t * x) x| ≤ 2 * B w := by
  let S := Finset.univ.filter fun x : Kˣ =>
    Spectral.pgl2Act (Quartet.permPGL (netPerm w)) (some x.val) = some (t * x).val
  have hs : S.card ≤ 2 := MellinOpenWord.card_perm_ratio_le_two _ hp t
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun x hx hn =>
    not_ne_iff.mp fun h => hn (Finset.mem_filter.mpr ⟨hx, support hq w hw _ _ h⟩))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ => entry hq w hw (t * x) x).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (openPathNormBound_nonneg _)

private theorem mixed {w : OpenPath} (hw : IsOrdinaryGap w)
    (ht : |openPathNormTrace K hq w| ≤ 2 * B w / Real.sqrt q)
    {f : Kˣ → ℝ} {β : ℝ} (hop : Quartet.matOpNormLe (convMat f) β) :
    |(convMat f * M w).trace / N| ≤ 3 * (β * B w) / Real.sqrt q := by
  have hb := openPathNormBound_nonneg w
  have hβ := hop.1
  by_cases hp : netPerm w = 1
  · have he : (convMat f * M w).trace = f 1 * (M w).trace := by
      rw [Matrix.trace, Matrix.trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [diag_apply, diag_apply, Matrix.mul_apply, Finset.sum_eq_single x]
      · simp [convMat_apply]
      · intro y _ hy
        apply mul_eq_zero_of_right
        by_contra h
        have e := support hq w hw y x h
        rw [hp, pgl2Act_permPGL_one, Option.some_inj] at e
        exact hy (Units.ext e.symm)
      · simp
    have hf : |f 1| ≤ β := by
      simpa [convMat_apply] using AppendixAColumnL2.abs_diag_le_of_matOpNormLe hop 1
    rw [he, mul_div_assoc, abs_mul]
    refine (mul_le_mul hf ht (abs_nonneg _) hβ).trans ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg hβ hb]
  refine (Row5ExactFrozen.abs_trace_convMat_mul_div_le _ _
    (abs_diagSum_ordinary_le hq hw hp) hop).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : 2 * Real.sqrt q ≤ 3 * Real.sqrt N := by
    rw [card_units_real hq]
    nlinarith [five_le_card hq, Real.sq_sqrt (by positivity : 0 ≤ q),
      Real.sq_sqrt (show 0 ≤ q - 1 by linarith [five_le_card hq]),
      Real.sqrt_nonneg (q - 1)]
  convert mul_le_mul_of_nonneg_left hs (mul_nonneg hβ hb) using 1 <;> ring

variable {s t : ℕ} {g h k : List DetLetter}

/-- Ordinary gaps with one positive degree or two distinct degrees. -/
inductive MixedGap : OpenPath → Prop
  | single {s : ℕ} {g h : List DetLetter} : s ≠ 0 → IsMaskPermWord g → IsMaskPermWord h →
      MixedGap (g.map .det ++ [.ordinary (s + 1)] ++ h.map .det)
  | pair {s t : ℕ} {g h k : List DetLetter} : s ≠ t → IsMaskPermWord g →
      IsMaskPermWord h → IsMaskPermWord k →
      MixedGap (g.map .det ++ twoOrdinary s t h k)

private theorem mixedGap_bound {w : OpenPath} (hw : MixedGap w) :
    IsOrdinaryGap w ∧ |openPathNormTrace K hq w| ≤ 2 * B w / Real.sqrt q := by
  cases hw with
  | @pair s t g h k hn hg hh hk =>
    refine ⟨gap_append (gap_det hg) (two_gap hh hk), ?_⟩
    have hkg : IsMaskPermWord (k ++ g) :=
      fun l hl => (List.mem_append.mp hl).elim (hk l) (hg l)
    rw [openPathNormTrace_append_comm, bound_append, openPathNormBound_map_det, one_mul,
      two_bound]
    simpa only [twoOrdinary, List.map_append, List.append_assoc] using
      abs_openPathNormTrace_two_ordinary_ne_le hq hn hh hkg
  | @single s g h hn hg hh =>
    refine ⟨gap_append (gap_append (gap_det hg) (by simp [IsOrdinaryGap])) (gap_det hh), ?_⟩
    have hhg : IsMaskPermWord (h ++ g) :=
      fun l hl => (List.mem_append.mp hl).elim (hh l) (hg l)
    have H := abs_openPathNormTrace_two_ordinary_ne_le hq hn hhg
      (show IsMaskPermWord [] by simp [IsMaskPermWord])
    have e : ordinaryOp K 1 = 1 := by simp [ordinaryOp]
    rw [List.append_assoc, openPathNormTrace_append_comm, bound_append, bound_append,
      openPathNormBound_map_det, openPathNormBound_map_det]
    simpa [twoOrdinary, List.map_append, openPathNormTrace, evalOpenPath_append,
      evalOpenPath, evalOpenLetter, e, openPathNormBound, openLetterNormBound] using H

theorem abs_openPathNormTrace_mellin_mixed_le (a b : ℕ) {w : OpenPath} (hw : MixedGap w) :
    |openPathNormTrace K hq (.mellin a b :: w)| ≤
      3 * B (.mellin a b :: w) / Real.sqrt q := by
  obtain ⟨hg, ht⟩ := mixedGap_bound hq hw
  have hop := matOpNormLe_mellinOp_uncond hq a b
  rw [mellinOp_eq_convMat_mellinKernel] at hop
  simpa [openPathNormTrace, evalOpenPath, evalOpenLetter, mellinOp_eq_convMat_mellinKernel,
    openPathNormBound, openLetterNormBound] using mixed hq hg ht hop

theorem abs_openPathNormTrace_mellin_mixed_mellin_le (a b c d : ℕ)
    {w : OpenPath} (hw : MixedGap w) :
    |openPathNormTrace K hq ([.mellin a b] ++ w ++ [.mellin c d])| ≤
      3 * B ([.mellin a b] ++ w ++ [.mellin c d]) / Real.sqrt q := by
  obtain ⟨hg, ht⟩ := mixedGap_bound hq hw
  obtain ⟨f, he, hop⟩ := exists_convMat_mellin_mul hq a b c d
  rw [openPathNormTrace, evalOpenPath_append, evalOpenPath_append, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, bound_append, bound_append, mul_comm _ (B [.mellin c d]),
    ← mul_assoc (B [.mellin c d])]
  simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one, he]
  simpa [openPathNormBound, openLetterNormBound] using mixed hq hg ht hop

theorem abs_openPathNormTrace_mellin_two_ordinary_ne_le (a b : ℕ)
    (hn : s ≠ t) (hg : IsMaskPermWord g) (hh : IsMaskPermWord h) (hk : IsMaskPermWord k) :
    |openPathNormTrace K hq (.mellin a b :: (g.map .det ++ twoOrdinary s t h k))| ≤
      3 * B (.mellin a b :: (g.map .det ++ twoOrdinary s t h k)) / Real.sqrt q :=
  abs_openPathNormTrace_mellin_mixed_le hq a b (.pair hn hg hh hk)

private theorem nf_ext {a b : DetNormalForm} (h : a.confWord = b.confWord)
    (m : a.mask = b.mask) (p : a.perm = b.perm) : a = b := by
  cases a
  cases b
  simp_all

private def core : List DetLetter := [.confStep, .mask true false, .confStep]

private theorem conjugates (a : Fin 4) (ha : a ≠ 0) :
    ∃ l r : List DetLetter, IsMaskPermWord l ∧ IsMaskPermWord r ∧
      (l ++ core ++ r).length ≤ 10 ∧
      detNormalForm (l ++ core ++ r) = ⟨[0, a], 0, 1⟩ := by
  fin_cases a
  · exact (ha rfl).elim
  · refine ⟨[.perm permRr], [.mask true false, .perm permRr], ?_, ?_, by decide, ?_⟩
    · simp [IsMaskPermWord]
    · simp [IsMaskPermWord]
    apply nf_ext <;> decide
  · refine ⟨[], [.mask true false], ?_, ?_, by decide, ?_⟩
    · simp [IsMaskPermWord]
    · simp [IsMaskPermWord]
    rfl
  · refine ⟨[.mask true false, .perm permRj, .perm permRr],
      [.mask true false, .perm permRr, .perm permRj, .mask true false], ?_, ?_,
      by decide, ?_⟩
    · simp [IsMaskPermWord]
    · simp [IsMaskPermWord]
    apply nf_ext <;> decide

private theorem core_entry {u v : OpenPath} (hu : IsOrdinaryGap u) (hv : IsOrdinaryGap v)
    (x y : Kˣ) :
    |M (u ++ core.map .det ++ v) x y| ≤ 2 * B (u ++ core.map .det ++ v) / Real.sqrt q := by
  have he : M (core.map .det) = U * maskMat K true false * U := by
    simp [core, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_assoc]
  have col : ∑ z, |M v z y| ≤ B v := by
    by_cases h : ∃ z, M v z y ≠ 0
    · obtain ⟨z, hz⟩ := h
      rw [Finset.sum_eq_single z]
      · exact entry hq v hv z y
      · intro a _ ha
        apply abs_eq_zero.mpr
        by_contra he'
        exact ha (Units.ext (Option.some_inj.mp
          ((support hq v hv a y he').symm.trans (support hq v hv z y hz))))
      · simp
    push Not at h
    simpa [h] using openPathNormBound_nonneg v
  rw [evalOpenPath_append, evalOpenPath_append, he, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ z, (B u * (2 / Real.sqrt q)) * |M v z y| := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [abs_mul, Matrix.mul_apply]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (row hq u hu x)
        (by positivity : 0 ≤ 2 / Real.sqrt q))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_conf_d0_conf_le hq a z) (abs_nonneg _)
    _ ≤ B u * (2 / Real.sqrt q) * B v := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left col
        (mul_nonneg (openPathNormBound_nonneg _) (by positivity))
    _ = _ := by rw [bound_append, bound_append, openPathNormBound_map_det]; ring

private theorem core_bound {u v : OpenPath} (hu : IsOrdinaryGap u) (hv : IsOrdinaryGap v) :
    |openPathNormTrace K hq (u ++ core.map .det ++ v)| ≤
      2 * B (u ++ core.map .det ++ v) / Real.sqrt q := by
  rw [openPathNormTrace, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : 0 < N),
    Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ => core_entry hq hu hv x x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

open AppendixACofactor

/-- The interior mask after pushing the permutation across the second step. -/
def pushedMask (l : List DetLetter) : Fin 4 :=
  xorFin4 (detNormalForm l).mask (actConf (detNormalForm l).perm 0)

/-- The adjacent pair as a deterministic block. -/
def adjacent (l : List DetLetter) : List DetLetter := .confStep :: (l ++ [.confStep])

private theorem adjacent_nf (hg : IsMaskPermWord g) :
    (detNormalForm (adjacent g)).confWord =
      if pushedMask g = 0 then [] else [0, pushedMask g] := by
  rw [adjacent, detNormalForm, detNormalForm_append]
  have e : detNormalForm [.confStep] = ⟨[0], 0, 1⟩ := rfl
  rw [e]
  simp [detNormalFormMul, detNormalFormOfLetter, normal_zero hg, reduceWord, reduceStep,
    actConf_one, xorFin4_zero_left, pushedMask, eq_comm]

private theorem replacement (hg : IsMaskPermWord g) (ha : pushedMask g ≠ 0) :
    ∃ l r : List DetLetter, IsMaskPermWord l ∧ IsMaskPermWord r ∧
      (l ++ core ++ r).length ≤ 12 ∧
      detNormalForm (l ++ core ++ r) = detNormalForm (adjacent g) := by
  obtain ⟨l, r, hl, hr, hn, he⟩ := conjugates _ ha
  let f := detNormalForm (adjacent g)
  let z := [maskLetter f.mask, DetLetter.perm f.perm]
  have hz : IsMaskPermWord z := by simp [z, maskLetter, IsMaskPermWord]
  refine ⟨l, r ++ z, hl, fun x hx => (List.mem_append.mp hx).elim (hr x) (hz x), ?_, ?_⟩
  · rw [← List.append_assoc, List.length_append]
    exact Nat.add_le_add_right hn 2
  have hm (a : Fin 4) : maskToFin4 (fin4ToMask a).1 (fin4ToMask a).2 = a := by
    revert a
    decide
  have ez : detNormalForm z = ⟨[], f.mask, f.perm⟩ := by
    simp [z, maskLetter, detNormalForm, detNormalFormMul, detNormalFormOfLetter,
      detNormalFormOne, reduceWord, actMask_zero', xorFin4_zero_right, hm]
  rw [← List.append_assoc, detNormalForm_append, he, ez]
  apply nf_ext
  · rw [adjacent_nf hg, ite_eq_right ha]
    simp [detNormalFormMul, reduceWord, reduceStep, Ne.symm ha]
  · simp [detNormalFormMul, actMask_one, xorFin4_zero_left, f]
  · simp [detNormalFormMul, f]

private theorem transfer {w z : OpenPath} {C D : ℝ}
    (he : Near (M w) (M z) (C * B w))
    (hz : |openPathNormTrace K hq z| ≤ D * B w / Real.sqrt q) :
    |openPathNormTrace K hq w| ≤ (C + D) * B w / Real.sqrt q := by
  have h := NonRetainedDetSheafPush.abs_trace_sub_le_of_near he
  have hd : |openPathNormTrace K hq w - openPathNormTrace K hq z| ≤
      C * B w / Real.sqrt q := by
    rw [openPathNormTrace, openPathNormTrace, ← sub_div, abs_div, Nat.abs_cast]
    exact (div_le_div_of_nonneg_right h (by positivity)).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans h) (by positivity)
        (sqrt_card_le_card_units hq))
  rw [add_mul, add_div]
  refine le_trans ?_ (add_le_add hd hz)
  simpa only [sub_add_cancel] using abs_add_le
    (openPathNormTrace K hq w - openPathNormTrace K hq z) (openPathNormTrace K hq z)

private theorem compare_blocks (u v : OpenPath) (he : detNormalForm h = detNormalForm g)
    (hn : h.length ≤ 12) :
    Near (M (u ++ g.map .det ++ v)) (M (u ++ h.map .det ++ v))
      ((44 * (wordComplexity (u ++ g.map .det ++ v) : ℝ) ^ 2 + 3168) *
        B (u ++ g.map .det ++ v)) := by
  have hh := near_evalDetPath_nfMat hq h
  rw [he] at hh
  have H := (near_evalDetPath_nfMat hq g).trans hh.symm
  simp only [evalOpenPath_append, bound_append, openPathNormBound_map_det, mul_one]
  refine ((H.mul_left (matOpNormLe_evalOpenPath_uncond hq u)).mul_right
    (matOpNormLe_evalOpenPath_uncond hq v)).mono ?_
  rw [mul_assoc (B u), mul_left_comm (B u)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (openPathNormBound_nonneg _)
    (openPathNormBound_nonneg _))
  have hl : (g.length : ℝ) ≤ wordComplexity (u ++ g.map .det ++ v) := by
    rw [wordComplexity_append, wordComplexity_append, wordComplexity_map_det]
    exact_mod_cast (by omega : g.length ≤ wordComplexity u + g.length + wordComplexity v)
  have hl' := pow_le_pow_left₀ (by positivity) hl 2
  have hn' : (h.length : ℝ) ^ 2 ≤ 12 ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hn 2
  linarith [sq_nonneg (g.length : ℝ)]

/-- A uniformly small kernel up to a normalized Frobenius error, for every nonzero mask. -/
theorem exists_small_kernel_twoU (hg : IsMaskPermWord g) (ha : pushedMask g ≠ 0) :
    ∃ A : Matrix Kˣ Kˣ ℝ, (∀ x y, |A x y| ≤ 2 / Real.sqrt q) ∧
      normFrob (M ((adjacent g).map .det) - A) ≤
        (44 * ((adjacent g).length : ℝ) ^ 2 + 3168) / Real.sqrt N := by
  obtain ⟨l, r, hl, hr, hn, he⟩ := replacement hg ha
  refine ⟨M ((l ++ core ++ r).map .det), fun x y => ?_, ?_⟩
  · simpa only [bound_append, openPathNormBound_map_det, mul_one, List.map_append]
      using core_entry hq (gap_det hl) (gap_det hr) x y
  · have H := compare_blocks hq [] [] he hn
    simp only [List.nil_append, List.append_nil, wordComplexity_map_det,
      openPathNormBound_map_det, mul_one] at H
    exact normFrob_le_of_remBound H

/-- Only a vanishing interior label requires a cancellation test on the shorter path. -/
def ReducedCase (u v : OpenPath) (l : List DetLetter) : Prop :=
  pushedMask l = 0 →
    IsClosedOrdinaryPath (u ++ (normalGap (detNormalForm (adjacent l))).map .det ++ v)

theorem abs_openPathNormTrace_twoU_ordinary_le {u v : OpenPath}
    (hu : IsOrdinaryGap u) (hv : IsOrdinaryGap v) (hg : IsMaskPermWord g)
    (hc : ReducedCase u v g) :
    |openPathNormTrace K hq (u ++ (adjacent g).map .det ++ v)| ≤
      (88 * (wordComplexity (u ++ (adjacent g).map .det ++ v) : ℝ) ^ 2 + 3170) *
        B (u ++ (adjacent g).map .det ++ v) / Real.sqrt q := by
  let w := u ++ (adjacent g).map .det ++ v
  let L := (wordComplexity w : ℝ)
  have hb := openPathNormBound_nonneg w
  by_cases ha : pushedMask g = 0
  · let z := u ++ (normalGap (detNormalForm (adjacent g))).map .det ++ v
    have hr : OrdinaryReduction w z :=
      .append (.append (.refl _) (.block (.refl _))) (.refl _)
    have hz := abs_openPathNormTrace_closedOrdinary_le hq (hc ha)
    have hl : (wordComplexity z : ℝ) ≤ L := by
      unfold L w z
      simp only [wordComplexity_append, wordComplexity_map_det, normalGap, adjacent_nf hg,
        ha, ↓reduceIte, List.flatMap_nil, List.nil_append]
      apply Nat.cast_le.mpr
      simp [adjacent]
    change |openPathNormTrace K hq z| ≤ _ * B z / _ at hz
    rw [reduction_bound hr] at hz
    refine (transfer hq (reduction_near hq hr) hz).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hb
    change 44 * L ^ 2 + (44 * (wordComplexity z : ℝ) ^ 2 + 2) ≤ 88 * L ^ 2 + 3170
    linarith [pow_le_pow_left₀ (by positivity) hl 2]
  obtain ⟨l, r, hl, hr, hn, he⟩ := replacement hg ha
  have ht := core_bound hq (gap_append hu (gap_det hl)) (gap_append (gap_det hr) hv)
  have hz : |openPathNormTrace K hq (u ++ (l ++ core ++ r).map .det ++ v)| ≤
      2 * B w / Real.sqrt q := by
    simpa only [w, bound_append, openPathNormBound_map_det, one_mul, mul_one,
      List.map_append, List.append_assoc] using ht
  refine (transfer hq (compare_blocks hq u v he hn) hz).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hb
  change 44 * L ^ 2 + 3168 + 2 ≤ 88 * L ^ 2 + 3170
  nlinarith [sq_nonneg L]

/-- Paths before choosing a cyclic cut. -/
inductive TwoUOrdinaryAndMixed : OpenPath → Prop
  | adjacentPair {u v : OpenPath} {l : List DetLetter} :
      IsOrdinaryGap u → IsOrdinaryGap v → IsMaskPermWord l → ReducedCase u v l →
      TwoUOrdinaryAndMixed (u ++ (adjacent l).map .det ++ v)
  | left {a b : ℕ} {w : OpenPath} :
      MixedGap w → TwoUOrdinaryAndMixed (.mellin a b :: w)
  | both {a b c d : ℕ} {w : OpenPath} :
      MixedGap w → TwoUOrdinaryAndMixed ([.mellin a b] ++ w ++ [.mellin c d])

/-- All cyclic rotations, with uniform constants. -/
theorem openWordCancellationOn_twoUOrdinaryAndMixed :
    OpenWordCancellationOn (RotClosure TwoUOrdinaryAndMixed) := by
  apply openWordCancellationOn_rotClosure
  refine ⟨3258, 256, by norm_num, by norm_num, ?_⟩
  intro w hw F _ _ _ hf _
  have aux (z : OpenPath) :
      (88 * (wordComplexity z : ℝ) ^ 2 + 3170) * B z ≤ 3258 * 256 ^ wordComplexity z := by
    let L := wordComplexity z
    have hL : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    have h₁ : (1 : ℝ) ≤ 4 ^ L := one_le_pow₀ (by norm_num)
    have h₂ : (L : ℝ) ^ 2 ≤ 4 ^ L := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      gcongr
    calc
      _ ≤ (3258 * 4 ^ L) * 64 ^ L :=
        mul_le_mul (by change 88 * (L : ℝ) ^ 2 + 3170 ≤ _; linarith)
          (openPathNormBound_le z).2 (openPathNormBound_nonneg z) (by positivity)
      _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num [L]
  have small (z : OpenPath) : 3 * B z ≤ 3258 * 256 ^ wordComplexity z := by
    refine le_trans ?_ (aux z)
    apply mul_le_mul_of_nonneg_right _ (openPathNormBound_nonneg _)
    nlinarith [sq_nonneg (wordComplexity z : ℝ)]
  cases hw with
  | adjacentPair hu hv hg hc =>
    exact (abs_openPathNormTrace_twoU_ordinary_le hf hu hv hg hc).trans
      (div_le_div_of_nonneg_right (aux _) (by positivity))
  | left hw =>
    exact (abs_openPathNormTrace_mellin_mixed_le hf _ _ hw).trans
      (div_le_div_of_nonneg_right (small _) (by positivity))
  | both hw =>
    exact (abs_openPathNormTrace_mellin_mixed_mellin_le hf _ _ _ _ hw).trans
      (div_le_div_of_nonneg_right (small _) (by positivity))

theorem adjacent_inversion_example :
    RotClosure TwoUOrdinaryAndMixed [.ordinary 2, .det .confStep, .det (.perm permRj),
      .det .confStep, .ordinary 2] :=
  RotClosure.self (.adjacentPair (u := [.ordinary 2]) (v := [.ordinary 2])
    (l := [.perm permRj]) (by simp [IsOrdinaryGap]) (by simp [IsOrdinaryGap])
    (by simp [IsMaskPermWord]) (fun h => False.elim ((by decide : pushedMask
      [.perm permRj] ≠ 0) h)))

theorem mixed_single_example :
    RotClosure TwoUOrdinaryAndMixed [.mellin 1 0, .det (.perm permRr), .ordinary 2] :=
  RotClosure.self (.left (.single (s := 1) (g := [.perm permRr]) (h := [])
    (by decide) (by simp [IsMaskPermWord]) (by simp [IsMaskPermWord])))

theorem mixed_pair_example :
    RotClosure TwoUOrdinaryAndMixed [.mellin 1 0, .ordinary 2, .det (.mask true false),
      .ordinary 3, .mellin 0 1] :=
  RotClosure.self (.both (.pair (s := 1) (t := 2) (g := []) (h := [.mask true false])
    (k := []) (by decide) (by simp [IsMaskPermWord]) (by simp [IsMaskPermWord])
    (by simp [IsMaskPermWord])))

end Paley.Arithmetic.AppendixAOrdinary
