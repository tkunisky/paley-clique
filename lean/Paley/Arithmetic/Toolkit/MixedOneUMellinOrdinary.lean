/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.TwoUOrdinaryAndMixed
import all Paley.Arithmetic.Toolkit.TwoUOrdinaryAndMixed
import all Paley.Arithmetic.Toolkit.OrdinaryChains

/-!
# One conference step between Mellin and ordinary letters

On each ratio fiber the unshifted mask gives an ordinary trace. A shifted mask
instead gives a conference transform, whose mean square suffices by Cauchy–Schwarz.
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

open Row5ResidualSingleMellin Row5AllSingleUClosed

variable {w : OpenPath} {g : List DetLetter} {b c : Bool}

private theorem extendMixed (hw : MixedGap w) (hg : IsMaskPermWord g) :
    MixedGap (w ++ g.map .det) := by
  have join {l : List DetLetter} (hl : IsMaskPermWord l) : IsMaskPermWord (l ++ g) :=
    fun x hx => (List.mem_append.mp hx).elim (hl x) (hg x)
  cases hw with
  | single hn hi hj =>
    simpa only [List.map_append, List.append_assoc] using MixedGap.single hn hi (join hj)
  | pair hn hi hj hk =>
    simpa only [twoOrdinary, List.map_append, List.append_assoc] using
      MixedGap.pair hn hi hj (join hk)

private theorem asDiagonal (hw : MixedGap w) (hp : netPerm w = 1) :
    M w = diagonal (fun x => M w x x) := by
  ext x y
  by_cases e : x = y
  · simp [e]
  rw [diagonal_apply_ne _ e]
  by_contra hn
  have he := support hq w (mixedGap_bound hq hw).1 x y hn
  rw [hp, pgl2Act_permPGL_one, Option.some_inj] at he
  exact e (Units.ext he.symm)

private def weighted (F : Kˣ → ℝ) (b : Bool) (x : Kˣ) :=
  maskVal K (!b) false x * F x

private theorem mean_bound (hw : MixedGap w) (b : Bool) :
    |(Real.sqrt q)⁻¹ * ∑ x, weighted (fun y => M w y y) b x| ≤ 2 * B w := by
  have h := (mixedGap_bound hq (extendMixed hw
    (show IsMaskPermWord [.mask (!b) false] by simp [IsMaskPermWord]))).2
  rw [bound_append, openPathNormBound_map_det, mul_one, openPathNormTrace,
    evalOpenPath_append, abs_div, Nat.abs_cast] at h
  simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
    Matrix.mul_one, maskMat, Matrix.trace, diag_apply, Matrix.mul_diagonal] at h
  simp only [weighted, mul_comm (maskVal K (!b) false _), ← div_eq_inv_mul, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hn := card_units_real_pos (K := K)
  have hq' : 0 < Real.sqrt q := by positivity
  rw [div_le_iff₀ hn, div_mul_eq_mul_div, le_div_iff₀ hq'] at h
  rw [div_le_iff₀ hq', ← mul_le_mul_iff_left₀ hq', mul_assoc, Real.mul_self_sqrt (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_left (by rw [card_units_real hq]; linarith)
    (mul_nonneg (by norm_num) (openPathNormBound_nonneg _)))

private def fiber (D F : Kˣ → ℝ) (t : Kˣ) :=
  ∑ x, D (t * x) * U (t * x) x * F x

private theorem char_bound (z : K) : |χ z| ≤ 1 :=
  Paley.FreeProb.Row5FiniteFieldChart.abs_quadraticChar_le_one z

include hq in
private theorem fiber_factor (F : Kˣ → ℝ) (b c : Bool) (t : Kˣ) :
    |fiber (maskVal K b c) F t| ≤
      |if c then (U *ᵥ weighted F b) t⁻¹ else (Real.sqrt q)⁻¹ * ∑ x, weighted F b x| := by
  let a := maskVal K b c
  have e : fiber a F t = maskVal K b false t * χ (t.val - 1) *
      (if c then χ t.val else 1) *
      (if c then (U *ᵥ weighted F b) t⁻¹ else (Real.sqrt q)⁻¹ * ∑ x, weighted F b x) := by
    unfold fiber
    cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true, mulVec, dotProduct,
      Finset.mul_sum] <;> refine Finset.sum_congr rfl fun x _ => ?_
    all_goals
      simp only [a, weighted, AppendixASheaf.confTorusOp_apply hq, Units.val_mul, maskVal,
        Bool.false_eq_true, ite_false, ite_true, Units.val_inv_eq_inv_val, ← sub_one_mul,
        show (1 : K) - t.val * x.val = t.val * (t.val⁻¹ - x.val) by
          rw [mul_sub, mul_inv_cancel₀ t.ne_zero],
        map_mul, Int.cast_mul]
      have hx := quadraticChar_mul_self_of_ne x.ne_zero
      generalize (quadraticChar K x.val : ℝ) = z at hx ⊢
      cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
        ite_true, mul_one, one_mul] <;> ring_nf
      simp [show z ^ 2 = 1 by rw [sq, hx]]
  rw [show maskVal K b c = a from rfl, e, abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  exact Row5ResidualSingleMellin.abs_mul_le_one
    (Row5ResidualSingleMellin.abs_mul_le_one
      (Row5ResidualSingleMellin.abs_maskVal_le_one _ _ _) (char_bound _))
    (by split <;> first | exact char_bound _ | simp)


private theorem fiber_error (hw : MixedGap w) {D : Kˣ → ℝ} (hd : ∀ x, |D x| ≤ 1)
    (he : ∀ x, x ≠ 1 → D x = maskVal K b c x) (t : Kˣ) :
    |fiber D (fun y => M w y y) t - fiber (maskVal K b c) (fun y => M w y y) t| ≤
      2 * (Real.sqrt q)⁻¹ * B w := by
  rw [fiber, fiber, ← Finset.sum_sub_distrib, Finset.sum_eq_single t⁻¹]
  · rw [← sub_mul, ← sub_mul, abs_mul, abs_mul]
    have h := (abs_sub (D (t * t⁻¹)) (maskVal K b c (t * t⁻¹))).trans
      (add_le_add (hd _) (Row5ResidualSingleMellin.abs_maskVal_le_one _ _ _))
    exact mul_le_mul (mul_le_mul (h.trans (by norm_num)) (abs_confTorusOp_le hq _ _)
      (abs_nonneg _) (by norm_num)) (entry hq _ (mixedGap_bound hq hw).1 _ _)
      (abs_nonneg _) (by positivity)
  · intro x _ hx
    rw [he _ (fun h => hx (inv_eq_of_mul_eq_one_right h).symm), sub_self]
  · simp

private theorem l2_dom {v u : Kˣ → ℝ} (h : ∀ x, |v x| ≤ |u x⁻¹|) :
    torusL2 v ≤ torusL2 u := by
  unfold torusL2 torusL2Sq
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ x : Kˣ, u x⁻¹ ^ 2 := Finset.sum_le_sum fun x _ => sq_le_sq.mpr (h x)
    _ = _ := Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun _ => rfl

private theorem fiber_l2 (hw : MixedGap w) {D : Kˣ → ℝ} (hd : ∀ x, |D x| ≤ 1)
    (he : ∀ x, x ≠ 1 → D x = maskVal K b c x) :
    torusL2 (fiber D (fun y => M w y y)) ≤ 3 * B w := by
  let F := fun y => M w y y
  let v := fiber (maskVal K b c) F
  have hb := openPathNormBound_nonneg w
  have hv : torusL2 v ≤ 2 * B w := by
    cases c
    · exact torusL2_le_of_abs_le fun x =>
        (fiber_factor hq F b false x).trans (mean_bound hq hw b)
    · have ht : torusL2 (weighted F b) ≤ B w := by
        apply torusL2_le_of_abs_le
        intro x
        rw [weighted, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (Row5ResidualSingleMellin.abs_maskVal_le_one _ _ _)).trans
          (entry hq _ (mixedGap_bound hq hw).1 x x)
      refine (l2_dom (u := U *ᵥ weighted F b) (fiber_factor hq F b true)).trans ?_
      exact (torusL2_mulVec_le (matOpNormLe_confTorusOp hq) _).trans (by linarith)
  have hu : torusL2 (fiber D F - v) ≤ 2 * (Real.sqrt q)⁻¹ * B w :=
    torusL2_le_of_abs_le (fiber_error hq hw hd he)
  rw [← sub_add_cancel (fiber D F) v]
  exact (torusL2_add_le _ _).trans (by
    nlinarith [mul_le_mul_of_nonneg_right (inv_sqrt_card_le_half hq) hb])

/-- The mask list may contain repeated shifted factors, including at the puncture. -/
inductive OneUMixedGap : Bool → OpenPath → Prop
  | left {w : OpenPath} {g : List DetLetter} {b c : Bool} :
      MixedGap w → netPerm w = 1 → splitMasks g = ((b, c), []) →
      OneUMixedGap c (g.map .det ++ [.det .confStep] ++ w)
  | right {w : OpenPath} {g : List DetLetter} {b c : Bool} :
      MixedGap w → netPerm w = 1 → splitMasks g = ((b, c), []) →
      OneUMixedGap c (w ++ [.det .confStep] ++ g.map .det)


private theorem fibers (hw : OneUMixedGap c w) :
    ∃ (u : OpenPath) (D : Kˣ → ℝ) (b : Bool) (e : Equiv.Perm Kˣ),
      MixedGap u ∧ B w = B u ∧ (∀ x, |D x| ≤ 1) ∧
      (∀ x, x ≠ 1 → D x = maskVal K b c x) ∧
      ∀ t, diagSum (M w) t = fiber D (fun y => M u y y) (e t) := by
  cases hw with
  | @left u g b c hu hp hg =>
    obtain ⟨D, hd, he, hm⟩ := evalOpenPath_map_splitMasks hq g
    simp only [hg, List.map_nil, evalOpenPath, Matrix.mul_one] at he hm
    refine ⟨u, D, b, Equiv.refl _, hu, ?_, hd, he, fun t => ?_⟩
    · rw [bound_append, bound_append, openPathNormBound_map_det]
      simp [openPathNormBound, openLetterNormBound]
    rw [diagSum, evalOpenPath_append, evalOpenPath_append, hm]
    conv_lhs => rw [asDiagonal hq hu hp]
    simp [fiber, evalOpenPath, evalOpenLetter, evalDetLetter]
  | @right u g b c hu hp hg =>
    obtain ⟨D, hd, he, hm⟩ := evalOpenPath_map_splitMasks hq g
    simp only [hg, List.map_nil, evalOpenPath, Matrix.mul_one] at he hm
    refine ⟨u, D, b, Equiv.inv _, hu, ?_, hd, he, fun t => ?_⟩
    · rw [bound_append, bound_append, openPathNormBound_map_det]
      simp [openPathNormBound, openLetterNormBound]
    rw [diagSum, evalOpenPath_append, evalOpenPath_append, hm]
    conv_lhs => rw [asDiagonal hq hu hp]
    apply Fintype.sum_equiv (Equiv.mulLeft t)
    intro x
    have e : U (t * x) x = U x (t * x) :=
      congrArg (fun A : Matrix Kˣ Kˣ ℝ => A x (t * x)) (confTorusOp_transpose hq)
    simp [evalOpenPath, evalOpenLetter, evalDetLetter, e, mul_comm, mul_assoc]

/-- Every dilation, with no exceptional set, for Klein product one or d₀. -/
theorem abs_diagSum_oneUMixed_le (hw : OneUMixedGap false w) (t : Kˣ) :
    |diagSum (M w) t| ≤ 2 * B w + 2 * (Real.sqrt q)⁻¹ * B w := by
  obtain ⟨u, D, b, e, hu, hb, hd, he, ha⟩ := fibers hq hw
  rw [ha, hb]
  have h := fiber_error hq hu hd he (e t)
  have h' := (fiber_factor hq (fun y => M u y y) b false (e t)).trans (mean_bound hq hu b)
  linarith [(abs_sub_abs_le_abs_sub _ _).trans h]

/-- All four Klein masks, on either side of the conference step. -/
theorem torusL2_diagSum_oneUMixed_le (hw : OneUMixedGap c w) :
    torusL2 (diagSum (M w)) ≤ 3 * B w := by
  obtain ⟨u, D, b, e, hu, hb, hd, he, ha⟩ := fibers hq hw
  rw [hb]
  refine le_trans (le_of_eq ?_) (fiber_l2 hq hu hd he)
  unfold torusL2 torusL2Sq
  congr 2
  exact Fintype.sum_equiv e _ _ fun t => by rw [ha]

private theorem conv_bound (hw : OneUMixedGap c w)
    {f : Kˣ → ℝ} {β : ℝ} (hop : Quartet.matOpNormLe (convMat f) β) :
    |(convMat f * M w).trace / N| ≤ 6 * (β * B w) / Real.sqrt q := by
  have hn := card_units_real_pos (K := K)
  have hs : Real.sqrt q ≤ 2 * Real.sqrt N := by
    rw [card_units_real hq]
    nlinarith [five_le_card hq, Real.sq_sqrt (by positivity : 0 ≤ q),
      Real.sq_sqrt (show 0 ≤ q - 1 by linarith [five_le_card hq]),
      Real.sqrt_nonneg (q - 1)]
  have hv := torusL2_diagSum_oneUMixed_le hq hw
  rw [torusL2_eq, vecNorm, dotProduct, div_le_iff₀ (by positivity)] at hv
  simp_rw [← sq] at hv
  rw [abs_div, Nat.abs_cast]
  refine (div_le_div_of_nonneg_right ((abs_trace_convMat_mul_le_l2 _ _ hop).trans
    (mul_le_mul_of_nonneg_left hv hop.1)) hn.le).trans ?_
  rw [div_le_div_iff₀ hn (by positivity)]
  have H := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hop.1)
      (mul_nonneg (openPathNormBound_nonneg w) (Real.sqrt_nonneg N)))
  nlinarith only [H, congrArg (fun x => 6 * (β * B w) * x) (Real.sq_sqrt hn.le)]

theorem abs_openPathNormTrace_mellin_oneUMixed_le {z : Bool} (a b : ℕ)
    {w : OpenPath} (hw : OneUMixedGap z w) :
    |openPathNormTrace K hq (.mellin a b :: w)| ≤
      6 * B (.mellin a b :: w) / Real.sqrt q := by
  have hop := matOpNormLe_mellinOp_uncond hq a b
  rw [mellinOp_eq_convMat_mellinKernel] at hop
  simpa [openPathNormTrace, evalOpenPath, evalOpenLetter, mellinOp_eq_convMat_mellinKernel,
    openPathNormBound, openLetterNormBound] using conv_bound hq hw hop

theorem abs_openPathNormTrace_mellin_oneUMixed_mellin_le {z : Bool} (a b c d : ℕ)
    {w : OpenPath} (hw : OneUMixedGap z w) :
    |openPathNormTrace K hq ([.mellin a b] ++ w ++ [.mellin c d])| ≤
      6 * B ([.mellin a b] ++ w ++ [.mellin c d]) / Real.sqrt q := by
  obtain ⟨f, he, hop⟩ := exists_convMat_mellin_mul hq a b c d
  rw [openPathNormTrace, evalOpenPath_append, evalOpenPath_append, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, bound_append, bound_append, mul_comm _ (B [.mellin c d]),
    ← mul_assoc (B [.mellin c d])]
  simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one, he]
  simpa [openPathNormBound, openLetterNormBound] using conv_bound hq hw hop

open AppendixACofactor

/-- Replacement in arbitrary contexts, with error charged to the original word. -/
def MixedReduction (u v : OpenPath) : Prop :=
  B v = B u ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hf : Fintype.card F % 4 = 1), Near (evalOpenPath F hf u) (evalOpenPath F hf v)
      (374 * (wordComplexity u : ℝ) ^ 2 * B u)

variable {u v x y : OpenPath} {h : List DetLetter} {n : ℕ}

theorem MixedReduction.of_ordinary (hr : OrdinaryReduction u v) : MixedReduction u v := by
  refine ⟨reduction_bound hr, fun F _ _ _ hf => (reduction_near hf hr).mono ?_⟩
  gcongr
  · exact openPathNormBound_nonneg _
  · norm_num

theorem MixedReduction.refl (u : OpenPath) : MixedReduction u u :=
  .of_ordinary (.refl _)

theorem MixedReduction.append (hu : MixedReduction u v) (hx : MixedReduction x y) :
    MixedReduction (u ++ x) (v ++ y) := by
  refine ⟨by rw [bound_append, bound_append, hu.1, hx.1], ?_⟩
  intro F _ _ _ hf
  rw [evalOpenPath_append, evalOpenPath_append, wordComplexity_append, bound_append]
  refine (((hu.2 F hf).mul_right (matOpNormLe_evalOpenPath_uncond hf x)).trans
    ((hx.2 F hf).mul_left (matOpNormLe_evalOpenPath_uncond hf v))).mono ?_
  rw [hu.1, Nat.cast_add]
  have := openPathNormBound_nonneg u
  have := openPathNormBound_nonneg x
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- In normalized trace the cost of moving permutations is of order 1/q. -/
theorem MixedReduction.abs_trace_sub_le (hr : MixedReduction u v) :
    |openPathNormTrace K hq u - openPathNormTrace K hq v| ≤
      374 * (wordComplexity u : ℝ) ^ 2 * B u / (q - 1) := by
  rw [openPathNormTrace, openPathNormTrace, ← sub_div, abs_div, Nat.abs_cast,
    ← card_units_real hq]
  exact div_le_div_of_nonneg_right
    (NonRetainedDetSheafPush.abs_trace_sub_le_of_near (hr.2 K hq)) (by positivity)

/-- After any number of rewrites, choose a short spelling of the resulting block. -/
theorem MixedReduction.short {l : List DetLetter} (hs : CollapseSteps n g h)
    (hc : confCount h = 1) (he : detNormalForm l = detNormalForm h) (hl : l.length ≤ 4) :
    MixedReduction (g.map .det) (l.map .det) := by
  have hn : 1 ≤ g.length := by
    obtain ⟨a, ha⟩ := normal_single hc
    have H := length_confWord_le g
    rw [detNormalForm_eq_of_collapseSteps hs, ha] at H
    cases g with
    | nil => contradiction
    | cons => simp
  refine ⟨by simp only [openPathNormBound_map_det], ?_⟩
  intro F _ _ _ hf
  have H := near_evalDetPath_nfMat hf l
  rw [he, ← detNormalForm_eq_of_collapseSteps hs] at H
  rw [wordComplexity_map_det, openPathNormBound_map_det, mul_one]
  refine ((near_evalDetPath_nfMat hf g).trans H.symm).mono ?_
  have h₁ : (1 : ℝ) ≤ (g.length : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
  have h₂ : (l.length : ℝ) ^ 2 ≤ 4 ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hl 2
  linarith

/-- A collapsed block without conference steps preserves its net permutation. -/
theorem MixedReduction.zero (hs : CollapseSteps n g h) (hh : IsMaskPermWord h) :
    ∃ l : List DetLetter, MixedReduction (g.map .det) (l.map .det) ∧ IsMaskPermWord l ∧
      netPerm (l.map .det) = netPerm (g.map .det) := by
  refine ⟨_, .of_ordinary (.block hs), normal_mask hh, ?_⟩
  rw [← perm_det g, detNormalForm_eq_of_collapseSteps hs]
  simp [normalGap, normal_zero hh, netPerm, maskLetter]

private theorem decode (a : Fin 4) : maskToFin4 (fin4ToMask a).1 (fin4ToMask a).2 = a := by
  revert a
  decide

/-- Push every permutation to the right of the surviving conference step. -/
theorem MixedReduction.confLeft (hs : CollapseSteps n g h) (hc : confCount h = 1) :
    ∃ (l : List DetLetter) (a : Fin 4), IsMaskPermWord l ∧
      netPerm (l.map .det) = netPerm (g.map .det) ∧
      MixedReduction (g.map .det) ([.det (maskLetter a)] ++ [.det .confStep] ++ l.map .det) := by
  obtain ⟨a, ha⟩ := normal_single hc
  let f := detNormalForm h
  let l := [maskLetter (xorFin4 a f.mask), DetLetter.perm f.perm]
  refine ⟨l, a, by simp [l, maskLetter, IsMaskPermWord], ?_, ?_⟩
  · rw [← perm_det g, detNormalForm_eq_of_collapseSteps hs]
    simp [l, netPerm, maskLetter, f]
  apply MixedReduction.short (l := maskLetter a :: .confStep :: l) hs hc _ (by rfl)
  apply nf_ext <;>
    simp [l, maskLetter, detNormalForm, detNormalFormMul, detNormalFormOfLetter,
      detNormalFormOne, reduceWord, reduceStep, actMask_zero', xorFin4_zero_right, decode,
      actConf_one, actMask_one, xorFin4_zero_left, ← xorFin4_assoc, xorFin4_self, f, ha]

/-- Push every permutation to the left. The final mask is pulled back by the permutation. -/
theorem MixedReduction.confRight (hs : CollapseSteps n g h) (hc : confCount h = 1) :
    ∃ (l : List DetLetter) (a : Fin 4), IsMaskPermWord l ∧
      netPerm (l.map .det) = netPerm (g.map .det) ∧
      MixedReduction (g.map .det) (l.map .det ++ [.det .confStep] ++ [.det (maskLetter a)]) := by
  obtain ⟨a, ha⟩ := normal_single hc
  let f := detNormalForm h
  let m := xorFin4 a (actConf f.perm 0)
  let z := actMask f.perm⁻¹ (xorFin4 m f.mask)
  let l := [maskLetter m, DetLetter.perm f.perm]
  refine ⟨l, z, by simp [l, maskLetter, IsMaskPermWord], ?_, ?_⟩
  · rw [← perm_det g, detNormalForm_eq_of_collapseSteps hs]
    simp [l, netPerm, maskLetter, f]
  have hm : xorFin4 m (actConf f.perm 0) = a := by
    rw [show m = _ from rfl, xorFin4_assoc, xorFin4_self, xorFin4_zero_right]
  have hz : xorFin4 m (actMask f.perm z) = f.mask := by
    simp [z, ← actMask_mul, actMask_one, ← xorFin4_assoc, xorFin4_self, xorFin4_zero_left]
  apply MixedReduction.short (l := l ++ [.confStep, maskLetter z]) hs hc _ (by rfl)
  change detNormalForm _ = f
  change f.confWord = [a] at ha
  apply nf_ext <;>
    simp [l, maskLetter, detNormalForm, detNormalFormMul, detNormalFormOfLetter,
      detNormalFormOne, reduceWord, reduceStep, actMask_zero', xorFin4_zero_right, decode,
      actConf_one, actMask_one, xorFin4_zero_left, hm, hz, ha]

/-- Gaps reduced by deterministic rewrites, including the zero-step case. -/
def ReducedMixedGap (w : OpenPath) : Prop :=
  ∃ v, MixedReduction w v ∧ (MixedGap v ∨ ∃ z, OneUMixedGap z v)

theorem ReducedMixedGap.zero (hr : MixedReduction w u) (hu : MixedGap u) :
    ReducedMixedGap w := ⟨u, hr, .inl hu⟩

theorem ReducedMixedGap.one (hw : OneUMixedGap c w) :
    ReducedMixedGap w := ⟨w, .refl _, .inr ⟨c, hw⟩⟩

/-- All six permutations can be moved onto the ordinary side. -/
theorem ReducedMixedGap.right (hr : MixedReduction w u) (hu : MixedGap u)
    (hs : CollapseSteps n g h) (hc : confCount h = 1)
    (hp : netPerm u * netPerm (g.map .det) = 1) :
    ReducedMixedGap (w ++ g.map .det) := by
  obtain ⟨l, a, hl, he, ha⟩ := MixedReduction.confRight hs hc
  refine ⟨_, hr.append ha, .inr ⟨(fin4ToMask a).2, ?_⟩⟩
  have ht : netPerm (u ++ l.map .det) = 1 := by
    rw [← he] at hp
    simpa [netPerm] using hp
  have hm : splitMasks [maskLetter a] =
      (((fin4ToMask a).1, (fin4ToMask a).2), []) := by simp [splitMasks, maskLetter]
  simpa only [List.append_assoc, List.map_cons, List.map_nil] using
    OneUMixedGap.right (extendMixed hu hl) ht hm

theorem ReducedMixedGap.left (hr : MixedReduction w u) (hu : MixedGap u)
    (hs : CollapseSteps n g h) (hc : confCount h = 1)
    (hp : netPerm (g.map .det) * netPerm u = 1) :
    ReducedMixedGap (g.map .det ++ w) := by
  obtain ⟨l, a, hl, he, ha⟩ := MixedReduction.confLeft hs hc
  refine ⟨_, ha.append hr, .inr ⟨(fin4ToMask a).2, ?_⟩⟩
  have ht : netPerm (l.map .det ++ u) = 1 := by
    rw [← he] at hp
    simpa [netPerm] using hp
  have hm : splitMasks [maskLetter a] =
      (((fin4ToMask a).1, (fin4ToMask a).2), []) := by simp [splitMasks, maskLetter]
  have join {k : List DetLetter} (hk : IsMaskPermWord k) : IsMaskPermWord (l ++ k) :=
    fun x hx => (List.mem_append.mp hx).elim (hl x) (hk x)
  have hmixed : MixedGap (l.map .det ++ u) := by
    cases hu with
    | single hn hi hj =>
      simpa only [List.map_append, List.append_assoc] using MixedGap.single hn (join hi) hj
    | pair hn hi hj hk =>
      simpa only [List.map_append, List.append_assoc] using MixedGap.pair hn (join hi) hj hk
  simpa only [List.append_assoc, List.map_cons, List.map_nil] using
    OneUMixedGap.left hmixed ht hm

/-- The two possible Mellin placements. -/
inductive MixedPlacement (P : OpenPath → Prop) : OpenPath → Prop
  | single {a b : ℕ} {w : OpenPath} : P w → MixedPlacement P (.mellin a b :: w)
  | pair {a b c d : ℕ} {w : OpenPath} :
      P w → MixedPlacement P ([.mellin a b] ++ w ++ [.mellin c d])

/-- Terminal paths allow either kind of gap. -/
def MixedTerminal := MixedPlacement fun v => MixedGap v ∨ ∃ z, OneUMixedGap z v

private theorem terminalMixed (hw : MixedTerminal w) :
    |openPathNormTrace K hq w| ≤ 6 * B w / Real.sqrt q := by
  have aux (z : OpenPath) : 3 * B z / Real.sqrt q ≤ 6 * B z / Real.sqrt q := by
    gcongr
    · exact openPathNormBound_nonneg _
    · norm_num
  cases hw with
  | single hw =>
    rcases hw with hw | ⟨_, hw⟩
    · exact (abs_openPathNormTrace_mellin_mixed_le hq _ _ hw).trans (aux _)
    · exact abs_openPathNormTrace_mellin_oneUMixed_le hq _ _ hw
  | pair hw =>
    rcases hw with hw | ⟨_, hw⟩
    · exact (abs_openPathNormTrace_mellin_mixed_mellin_le hq _ _ _ _ hw).trans (aux _)
    · exact abs_openPathNormTrace_mellin_oneUMixed_mellin_le hq _ _ _ _ hw

private theorem rotatedMixed (hw : RotClosure MixedTerminal w) :
    |openPathNormTrace K hq w| ≤ 6 * B w / Real.sqrt q := by
  obtain ⟨u, v, rfl, ht⟩ := hw
  rw [openPathNormTrace_append_comm, bound_append, mul_comm (B u), ← bound_append]
  exact terminalMixed hq ht

/-- Direct transfer for any collapse length, with no constraint on the output length. -/
theorem abs_openPathNormTrace_mixed_collapse_le (hs : CollapseSteps n g h)
    (u v : OpenPath) (ht : RotClosure MixedTerminal (u ++ h.map .det ++ v)) :
    |openPathNormTrace K hq (u ++ g.map .det ++ v)| ≤
      3 * n * B u * B v / (q - 1) + 6 * B (u ++ h.map .det ++ v) / Real.sqrt q := by
  refine le_trans ?_ (add_le_add (abs_openPathNormTrace_sub_le_of_collapseSteps hq hs u v)
    (rotatedMixed hq ht))
  have tri (a b : ℝ) : |a| ≤ |a - b| + |b| := by
    simpa only [sub_add_cancel] using abs_add_le (a - b) b
  exact tri _ _

/-- Allow independent cyclic cuts before and after the deterministic reductions. -/
def ClosedMixedPath : OpenPath → Prop :=
  RotClosure fun w => ∃ v, MixedReduction w v ∧ RotClosure MixedTerminal v

theorem closedMixedPath_of_placement (hw : MixedPlacement ReducedMixedGap w) :
    ClosedMixedPath w := by
  apply RotClosure.self
  cases hw with
  | @single a b w hw =>
    obtain ⟨v, hr, hv⟩ := hw
    exact ⟨_, (MixedReduction.refl [.mellin a b]).append hr,
      RotClosure.self (MixedPlacement.single hv)⟩
  | @pair a b c d w hw =>
    obtain ⟨v, hr, hv⟩ := hw
    exact ⟨_, ((MixedReduction.refl [.mellin a b]).append hr).append
      (.refl [.mellin c d]), RotClosure.self (MixedPlacement.pair hv)⟩

theorem abs_openPathNormTrace_closedMixed_le (hw : ClosedMixedPath w) :
    |openPathNormTrace K hq w| ≤
      (374 * (wordComplexity w : ℝ) ^ 2 + 6) * B w / Real.sqrt q := by
  obtain ⟨a, b, rfl, v, hr, ht⟩ := hw
  rw [openPathNormTrace_append_comm, wordComplexity_append_comm, bound_append,
    mul_comm (B a), ← bound_append]
  have hb := rotatedMixed hq ht
  rw [hr.1] at hb
  exact transfer hq (hr.2 K hq) hb

theorem openWordCancellationOn_closedMixed : OpenWordCancellationOn ClosedMixedPath := by
  refine ⟨380, 256, by norm_num, by norm_num, ?_⟩
  intro w hw F _ _ _ hq _
  refine (abs_openPathNormTrace_closedMixed_le hq hw).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  let L := wordComplexity w
  have hL : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have h₁ : (1 : ℝ) ≤ 4 ^ L := one_le_pow₀ (by norm_num)
  have h₂ : (L : ℝ) ^ 2 ≤ 4 ^ L := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    gcongr
  calc
    _ ≤ (380 * 4 ^ L) * 64 ^ L :=
      mul_le_mul (by change 374 * (L : ℝ) ^ 2 + 6 ≤ _; linarith)
        (openPathNormBound_le w).2 (openPathNormBound_nonneg w) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num [L]

end Paley.Arithmetic.AppendixAOrdinary
