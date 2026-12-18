/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows7To12ModelComparisons
public import Paley.FreeProb.Rows7And10CertifiedScalarBridge
import all Paley.FreeProb.Rows7And10CertifiedScalarBridge
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Tree.WeightedInverseIntegralCert
import all Paley.Tree.CliqueStateFaces
import Mathlib.Tactic

/-!
# Source estimates for Rows 7–12

The two outer conditions for Row 9 hold on the entire semicircle.
The four conference involutions give the lower estimate for Row 12.
Its upper estimate on the chart follows from the inner inequality of Row 11.
The same inequality gives the scalar sign bounds for Rows 7 and 10.
The weighted version gives Row 8.

The path normal forms give scalar compression for polynomials in the
conference and marked letters. Orthogonal projection extends the identity
to the inverse of a nonsingular precision. Regularization then reduces
the projected inequality to a variational bound on finite words.

`bounds_of_moment` leaves one open inequality for the six clique bounds.
`bounds_of_tree_trials` gives a sufficient comparison to the certified tree.
The physical marked moments still need to be controlled in that comparison.
`joint_iff_of_finite` records the additional demands of the two auxiliary edges.

## Integrating the weighted test

Use the actual vertex coordinate on each interpolation cell.
After clearing the positive denominator, bound each residual by the sum of
the absolute values of its nonconstant coefficients.
The resulting quartics can be integrated using the first five moments.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Rows7To12UnconditionalComparisonPush

open Paley.Tree Paley.Quartet MeasureTheory
open Matrix hiding single
open scoped RealInnerProductSpace Matrix Matrix.Norms.Elementwise

section Weighted

open WeightedInverse
open WeightedInverse renaming weighted → test9

private def first : Poly := [424513, 45691, 7589, 1343, -466]
private def cross : Poly := [20336, 30170, 1344, 158, 504]
private def negCross : Poly := [-19919, -30785, -1178, 93, -485]
private def last : Poly := [156419, 2597, 1913, 159, 39]

private def axis (i : Fin 11) (k n : ℤ) : Chart :=
  let a := weightedData.t i.castSucc
  let b := weightedData.t i.succ
  let h := 2 * n * weightedData.D
  ⟨[h], [2 * n * a + (2 * k + 1) * (b - a), b - a], [h ^ 3]⟩

private def horner (h : ℤ) (v : Poly) : Poly → Poly
  | [] => []
  | a :: p => plus [a * h ^ (p.length + 1)] (prod v (horner h v p))

private lemma eval_horner (h : ℤ) (u : Poly) {x v : ℝ}
    (hu : ev x u = v * h) (p : Poly) :
    ev x (horner h u p) = ev v p * (h : ℝ) ^ p.length := by
  induction p with
  | nil => simp [horner, ev]
  | cons a p ih =>
    rw [horner, ev_plus, ev_const, ev_prod, ih, hu, ev, List.length_cons, pow_succ]
    push_cast
    ring

private def checkCell (i : Fin 11) (k n : ℤ) (j : Entry) (sign : ℤ) (p : Poly) : Bool :=
  let c := axis i k n
  let h := 2 * n * weightedData.D
  let r := ratio cubic i j c
  decide (0 < lower r.2 ∧
    0 < lower (plus (prod (horner h c.V p) r.2) (times (-sign * 100000 * h ^ p.length) r.1)))

private def checks (j : Entry) (sign : ℤ) (p : Poly) : Prop :=
  ∀ i : Fin 11, if i = 5 then ∀ k : Fin 4, checkCell i k.val 4 j sign p = true
    else checkCell i 0 1 j sign p = true

section

set_option maxRecDepth 8000

private lemma first_check : checks .aa 1 first := by unfold checks; decide +kernel
private lemma cross_check : checks .ab 1 cross := by unfold checks; decide +kernel
private lemma negCross_check : checks .ab (-1) negCross := by unfold checks; decide +kernel
private lemma last_check : checks .bb 1 last := by unfold checks; decide +kernel

end

private lemma lower_sound {p : Poly} (hp : 0 < lower p) {x : ℝ} (hx : |x| ≤ 1) :
    0 < ev x p :=
  lt_of_lt_of_le (Int.cast_pos.mpr hp) (ev_lower hx _)

private lemma check_sound {i : Fin 11} {k n : ℤ} {j : Entry} {sign : ℤ} {p : Poly}
    (hn : 0 < n) (hc : checkCell i k n j sign p = true) {x v : ℝ}
    (hx : |x| ≤ 1) (hv : v ∈ Set.Icc (-2 : ℝ) 2)
    (hi : v ∈ Set.Icc (weightedData.knots i.castSucc) (weightedData.knots i.succ))
    (he : ev x (axis i k n).V = v * ((2 * n * weightedData.D : ℤ) : ℝ)) :
    0 < test9.det v ∧ (sign : ℝ) * integrand test9 j v ≤ ev v p / 100000 := by
  let c := axis i k n
  let h := 2 * n * weightedData.D
  have hy : ev x c.Y = (h : ℝ) := ev_const x h
  have hw : ev x c.W = 1 * ev x c.Y ^ 3 := by
    rw [hy, one_mul, ← Int.cast_pow]
    exact ev_const x _
  have hu : ev x c.V = v * ev x c.Y := by rw [hy]; exact he
  obtain ⟨hd, hm⟩ := ratio_eq (i := i) cubic_valid j c hi (test9.face.pos v hv) hu hw
  have hh : (0 : ℝ) < h := by
    have hD : 0 < weightedData.D := cubic_valid.hD
    exact Int.cast_pos.mpr (show 0 < 2 * n * weightedData.D by positivity)
  obtain ⟨h₁, h₂⟩ := of_decide_eq_true hc
  have hdpos := lower_sound h₁ hx
  change 0 < ev x (ratio cubic i j c).2 at hdpos
  have hd' := hdpos
  rw [hd, hy] at hd'
  have hdet := pos_of_mul_pos_right hd' (mul_nonneg (pow_nonneg hh.le _) (sq_nonneg _))
  refine ⟨hdet, ?_⟩
  have eq : integrand test9 j v =
      ev x (ratio cubic i j c).1 / ev x (ratio cubic i j c).2 := by
    rw [hm, hd, mul_one, mul_div_mul_left, integrand]
    rw [hy]
    exact left_ne_zero_of_mul hd'.ne'
  have hg := lower_sound h₂ hx
  change 0 < ev x (plus (prod (horner h c.V p) (ratio cubic i j c).2)
    (times (-sign * 100000 * h ^ p.length) (ratio cubic i j c).1)) at hg
  rw [ev_plus, ev_prod, eval_horner h _ he, ev_times] at hg
  push_cast at hg
  rw [eq, ← mul_div_assoc, div_le_div_iff₀ hdpos (by norm_num)]
  apply le_of_mul_le_mul_left _ (pow_pos hh p.length)
  linarith only [hg]

private lemma quarter {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    ∃ k : Fin 4, |8 * s - (2 * (k.val : ℝ) + 1)| ≤ 1 := by
  rcases le_total s (1 / 4) with h | h
  · exact ⟨0, by norm_num [abs_le]; constructor <;> linarith⟩
  rcases le_total s (1 / 2) with h' | h'
  · exact ⟨1, by norm_num [abs_le]; constructor <;> linarith⟩
  rcases le_total s (3 / 4) with h'' | h''
  · exact ⟨2, by norm_num [abs_le]; constructor <;> linarith⟩
  exact ⟨3, by norm_num [abs_le]; constructor <;> linarith⟩

private lemma checked {j : Entry} {sign : ℤ} {p : Poly} (hc : checks j sign p)
    {v : ℝ} (hv : v ∈ Set.Icc (-2 : ℝ) 2) :
    0 < test9.det v ∧ (sign : ℝ) * integrand test9 j v ≤ ev v p / 100000 := by
  obtain ⟨i, s, hs, hu, he⟩ := weighted_grid.cell hv
  have hi : v ∈ Set.Icc (weightedData.knots i.castSucc) (weightedData.knots i.succ) := by
    have ht := weighted_grid.mono (Fin.castSucc_lt_succ (i := i))
    rw [he]
    constructor <;> nlinarith
  specialize hc i
  obtain ⟨k, n, hn, h, hx⟩ : ∃ k n : ℤ, 0 < n ∧ checkCell i k n j sign p = true ∧
      |2 * (n : ℝ) * s - (2 * (k : ℝ) + 1)| ≤ 1 := by
    split at hc
    · obtain ⟨k, hk⟩ := quarter hs hu
      exact ⟨k.val, 4, by decide, hc k, by push_cast; norm_num; exact hk⟩
    · exact ⟨0, 1, by decide, hc, by norm_num [abs_le]; constructor <;> linarith⟩
  apply check_sound hn h hx hv hi
  have hd : (0 : ℝ) < weightedData.D := Int.cast_pos.mpr cubic_valid.hD
  rw [he]
  simp only [axis, ev, FaceData.knots]
  push_cast
  field_simp
  ring

/-- This includes the whole central interval between the two cubic branches. -/
theorem weighted_full_posDef {v : ℝ} (hv : v ∈ Set.Icc (-2 : ℝ) 2) :
    (test9.Q v).PosDef :=
  (positive cubic_valid.hd (checked first_check hv).1).2.2.2

private def meanPoly (k : ℕ) : Poly → ℤ
  | [] => 0
  | a :: p => a * (if k % 2 = 0 then (Quartet.catalan (k / 2) : ℤ) else 0) +
    meanPoly (k + 1) p

private lemma meanPoly_eq (k : ℕ) (p : Poly) :
    (∫ v in (-2 : ℝ)..2, v ^ k * ev v p * semicircleDensity v) = (meanPoly k p : ℝ) := by
  induction p generalizing k with
  | nil => simp [ev, meanPoly]
  | cons a p ih =>
    have hm : (∫ v in (-2 : ℝ)..2, v ^ k * semicircleDensity v) =
        if k % 2 = 0 then (Quartet.catalan (k / 2) : ℝ) else 0 := by
      split
      · have he := integral_semicircle_pow_even (k / 2)
        rwa [show 2 * (k / 2) = k by omega] at he
      · rw [show k = 2 * (k / 2) + 1 by omega]
        exact integral_semicircle_pow_odd _
    have he (v : ℝ) : v ^ k * ev v (a :: p) * semicircleDensity v =
        a * (v ^ k * semicircleDensity v) + v ^ (k + 1) * ev v p * semicircleDensity v := by
      rw [ev, pow_succ]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, hm, ih, meanPoly]
    · split <;> push_cast <;> rfl
    · exact (continuous_const.mul
        ((continuous_pow _).mul continuous_semicircleDensity)).intervalIntegrable _ _
    · exact (((continuous_pow _).mul (ev_cont _)).mul
        continuous_semicircleDensity).intervalIntegrable _ _

private def meanEntry (j : Entry) :=
  ∫ v in (-2 : ℝ)..2, integrand test9 j v * semicircleDensity v

private lemma entry_le {j : Entry} {sign : ℤ} {p : Poly} {z : ℤ}
    (h : checks j sign p) (hz : meanPoly 0 p = z) :
    (sign : ℝ) * meanEntry j ≤ (z : ℝ) / 100000 := by
  rw [meanEntry, ← intervalIntegral.integral_const_mul, ← hz, ← meanPoly_eq,
    ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · have hc := integrand_cont (p := test9) j continuousOn_id (fun _ h => h)
      (fun _ hv => (checked h hv).1)
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    exact continuousOn_const.mul (hc.mul continuous_semicircleDensity.continuousOn)
  · exact ((((continuous_pow _).mul (ev_cont _)).mul
      continuous_semicircleDensity).div_const _).intervalIntegrable _ _
  · intro v hv
    rw [pow_zero, one_mul, ← mul_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (checked h hv).2 (semicircleDensity_nonneg _)

private lemma trace_eq :
    semicircleTrace (fun v => (test9.Q v)⁻¹) =
      !![meanEntry .aa, meanEntry .ab; meanEntry .ab, meanEntry .bb] := by
  have hc := inv_cont (p := test9) continuousOn_id (fun _ h => h)
    (fun _ hv => (checked first_check hv).1)
  have hi : ContinuousOn (fun v => semicircleDensity v • (test9.Q v)⁻¹)
      (Set.uIcc (-2 : ℝ) 2) := by
    rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    exact continuous_semicircleDensity.continuousOn.smul hc
  ext i j
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    { Matrix.entryLinearMap ℝ ℝ i j with
      cont := (continuous_apply j).comp (continuous_apply i) }
  change L (∫ v in (-2 : ℝ)..2, semicircleDensity v • (test9.Q v)⁻¹) = _
  refine (L.intervalIntegral_comp_comm hi.intervalIntegrable).symm.trans ?_
  change (∫ v in (-2 : ℝ)..2, semicircleDensity v * (test9.Q v)⁻¹ i j) = _
  simp_rw [mul_comm (semicircleDensity _), Test.Q_inv]
  fin_cases i <;> fin_cases j <;> rfl

private lemma margin {a b d : ℝ} (ha : 0.066 < a) (hb : |b| < 0.038) (hd : 0.024 < d) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  have hp : 0 < a := by linarith
  apply pair_pos hp
  have he := pow_le_pow_left₀ (abs_nonneg _) hb.le 2
  rw [sq_abs] at he
  linarith only [ha, mul_lt_mul_of_pos_left hd hp, he]

/-- The inverse test for the Row 9 parameters and the actual vertex law. -/
theorem weighted_semicircle_posDef :
    (test9.M - semicircleTrace (fun v => (test9.Q v)⁻¹)).PosDef := by
  rw [trace_eq]
  have eq : test9.M - !![meanEntry .aa, meanEntry .ab; meanEntry .ab, meanEntry .bb] =
      !![test9.M 0 0 - meanEntry .aa, test9.M 0 1 - meanEntry .ab;
         test9.M 0 1 - meanEntry .ab, test9.M 1 1 - meanEntry .bb] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [eq]
  apply margin
  · have hm : 4.37877 < test9.M 0 0 := by
      norm_num [test9, WeightedInverse.moment, VertexFiber.m0, VertexFiber.eta]
    linarith only [hm, entry_le first_check (z := 431170) (by decide +kernel)]
  · have hm : 0.25771 < test9.M 0 1 ∧ test9.M 0 1 < 0.25772 := by
      norm_num [test9, WeightedInverse.moment, VertexFiber.m0, VertexFiber.m1, VertexFiber.gam,
        VertexFiber.eta]
    rw [abs_lt]
    constructor <;> linarith only [hm.1, hm.2, entry_le cross_check (z := 22688)
      (by decide +kernel), entry_le negCross_check (z := -22067) (by decide +kernel)]
  · have hm : 1.60872 < test9.M 1 1 := by
      norm_num [test9, WeightedInverse.moment, VertexFiber.m0, VertexFiber.m1, VertexFiber.m2,
        VertexFiber.gam,
        VertexFiber.eta]
    linarith only [hm, entry_le last_check (z := 158410) (by decide +kernel)]

end Weighted

open Rows7To12FromOpenWordCascadePush Rows7To12ModelComparisonsPush
open Paley.Arithmetic hiding Tail
open AppendixAAdmissible AppendixACofactor MonodromyRecord Row5PureCovariantMarginalClosure
attribute [local instance] Rows7To12ModelComparisonsPush.instPrime
open Row5DetAndAltOpenPaths Row5PunctureAndRuleCombinatorics Row5DetRuleAndCenterComplete
open Row5SineDiagonalization AmalgamatedCentering ChartToOpenPathComparison
open Filter Topology

variable (ho : Rows6To23.OpenWordCancellationStmt)

theorem row9Comparison_of_pair
    (h : FaceTestBound ho WeightedTree.b' WeightedInverse.weighted) : Row9Comparison :=
  face_of_pair ho _ _ weighted_moment_posDef
    (WeightedInverse.weighted_pointwise (u := 0) (s := 1) ⟨le_rfl, zero_le_one⟩ (.inr rfl)).1
    (fun z => weighted_full_posDef z.property) weighted_semicircle_posDef h

theorem row9_of_inner (h : FaceTestBound ho WeightedTree.b' WeightedInverse.weighted) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  row9 ho (row9Comparison_of_pair ho h)

/-! ## The projection onto words starting in the vertex factor -/

abbrev dets (g : List DetLetter) : OpenPath := g.map .det

private lemma path_id : path ho [] = 1 := by
  rw [path, op, ← map_one (rep ho)]
  apply congrArg (rep ho)
  apply Subtype.ext
  funext n
  exact ev_single [] n

private lemma det_eq {f g : List DetLetter} (he : detNormalForm f = detNormalForm g) :
    path ho (dets f) = path ho (dets g) := by
  apply op_eq ho (A := fun n => nfMat (FieldAt n) (detNormalForm g))
    (R := 22 * (f.length : ℝ) ^ 2) (S := 22 * (g.length : ℝ) ^ 2)
  · intro n
    rw [ev_single, ← he]
    exact (near_evalDetPath_nfMat (card_zmod_mod_four _ (good n)) f).symm
  · intro n
    rw [ev_single]
    exact (near_evalDetPath_nfMat (card_zmod_mod_four _ (good n)) g).symm

private lemma path_sum {w : OpenPath} {S : Finset Pair} {u : Pair → OpenPath}
    {R : ℝ} (h : ∀ n, let e := evalOpenPath (FieldAt n) (card_zmod_mod_four _ (good n))
      Near (e w) (∑ i ∈ S, e (u i)) R) : path ho w = ∑ i ∈ S, path ho (u i) := by
  let L := ∑ i ∈ S, elt (single (u i))
  have he (n : ℕ) : L.val n = ∑ i ∈ S, ev (single (u i)) n := by
    change words.val (∑ i ∈ S, elt (single (u i))) n = _
    rw [map_sum, Finset.sum_apply]
    rfl
  obtain ⟨l, hl⟩ := all_words L
  have hm : path ho w = op ho l := by
    refine op_eq ho (A := fun n => ev l n) (R := R) (S := 0) ?_
      (fun _ => by rw [sub_self]; exact remBound_zero)
    intro n
    rw [show ev l n = L.val n by rw [hl]; rfl, he, ev_single]
    simp_rw [ev_single]
    exact (h n).symm
  rw [hm, op, ← hl]
  exact map_sum (rep ho) _ _

private lemma path_branch {w : OpenPath} {S : Finset Pair} {u : Pair → OpenPath}
    (h : Branch w S u) : path ho w = ∑ i ∈ S, path ho (u i) :=
  path_sum ho (R := 48 * 3 ^ size w * weight w) fun n =>
    h.2.2 _ (card_zmod_mod_four _ (good n))

private lemma ket_span (F : Op ho)
    (h : ∀ w, AdmissibleFrom none [] w → F (ket ho w) = 0) (x : Space ho) : F x = 0 := by
  have hk (w : OpenPath) : F (ket ho w) = 0 := by
    obtain ⟨m, hm⟩ := exists_centering w
    induction hm with
    | det g =>
      apply h
      rw [← List.append_nil (g.map OpenLetter.det), admissibleFrom_append_det]
      trivial
    | reduced ha => exact h _ ha.2
    | sum hb _ ih =>
      rw [ket, path_branch ho hb, _root_.sum_apply, map_sum]
      exact Finset.sum_eq_zero ih
  refine (dense ho).induction_on x (isClosed_eq (by fun_prop) continuous_const) ?_
  intro a
  obtain ⟨L, rfl⟩ := all_words a
  rw [← mul_one (elt L), ← op_vec]
  induction L with
  | nil =>
    have hz : elt [] = 0 := Subtype.ext (funext fun n =>
      evalCombo_nil (hq := card_zmod_mod_four _ (good n)))
    simp [op, hz]
  | cons t l ih =>
    have hc : op ho (t :: l) = t.1 • path ho t.2 + op ho l := by
      rw [path, ← op_scale, ← op_append]
      simp [scaleCombo, single]
    rw [hc, _root_.add_apply, _root_.smul_apply, map_add, map_smul, ih, add_zero]
    exact (congrArg (t.1 • ·) (hk _)).trans (smul_zero _)

private lemma tail_fixed {w : OpenPath} (h : Tail w) : away ho (ket ho w) = ket ho w :=
  (tails ho).starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w, h, rfl⟩))

private lemma tails_zero {w : OpenPath} (h : Tail w) : starts ho (ket ho w) = 0 := by
  simp [starts, tail_fixed ho h]

private lemma split_head (w : OpenPath) (g : List DetLetter) (ha : AdmissibleFrom none g w)
    (hn : ¬AdmissibleFrom (some true) g w) :
    ∃ f d v, dets g ++ w = dets f ++ .ordinary d :: v ∧ inMaskPermGap f ∧ 2 ≤ d ∧ Tail v := by
  induction w generalizing g with
  | nil => exact (hn trivial).elim
  | cons a w ih =>
    cases a with
    | det l =>
      simpa [dets] using ih (g ++ [l]) ha hn
    | ordinary d =>
      exact ⟨g, d, w, rfl, by by_contra h; exact hn ⟨ha.1, fun _ => h, ha.2.2⟩,
        ha.1, ha.2.2⟩
    | mellin a b => exact (hn ⟨ha.1, by simp, ha.2.2⟩).elim

private lemma mask_tail {w : OpenPath} {g : List DetLetter} (hg : inMaskPermGap g)
    (hw : Tail w) : Tail (dets g ++ w) := by
  have hh (f : List DetLetter) (h : AdmissibleFrom (some true) f w) :
      AdmissibleFrom (some true) (g ++ f) w := by
    clear hw
    induction w generalizing f with
    | nil => trivial
    | cons a w ih =>
      cases a with
      | det l =>
        rw [AdmissibleFrom, List.append_assoc]
        exact ih _ h
      | ordinary d =>
        refine ⟨h.1, fun _ hgf => h.2.1 rfl ?_, h.2.2⟩
        have hh := inMaskPermGap_append ((inMaskPermGap_detPathAdj_iff _).mpr hg) hgf
        rwa [inMaskPermGap, detNormalForm_append, detNormalForm_append, detNormalForm_detPathAdj,
          ← detNormalFormMul_assoc, detNormalFormMul_inv_left,
          detNormalFormMul_one_left _ (detNormalForm_reduced _)] at hh
      | mellin a b => exact ⟨h.1, by simp, h.2.2⟩
  rw [Tail, dets, admissibleFrom_append_det, List.nil_append]
  simpa using hh [] hw

private lemma prepend (g : OpenPath) (w : OpenPath) :
    path ho g (ket ho w) = ket ho (g ++ w) := by
  rw [ket, ket, path_append, mul_apply_eq_comp]

private lemma head_fixed {w : OpenPath} {g : List DetLetter} {d : ℕ}
    (hg : inMaskPermGap g) (hd : 2 ≤ d) (hw : Tail w) :
    starts ho (ket ho (dets g ++ .ordinary d :: w)) =
      ket ho (dets g ++ .ordinary d :: w) := by
  suffices away ho (ket ho (dets g ++ .ordinary d :: w)) = 0 by
    simp [starts, this]
  apply ext_inner_left ℝ
  intro x
  rw [← (away_proj ho).symm, inner_zero_right, real_inner_comm]
  apply on_tails ho (innerₗ (Space ho) _) (continuous_const.inner continuous_id) _ x
  intro u hu
  change ⟪ket ho (dets g ++ .ordinary d :: w), ket ho u⟫ = 0
  rw [← prepend, path_dual, prepend, dets, OpenPath.adj_map_det, real_inner_comm]
  have ht := mask_tail ((inMaskPermGap_detPathAdj_iff _).mpr hg) hu
  have h := ordinary_compression ho hd (ket ho (dets (detPathAdj g) ++ u)) (ket ho w)
  rw [tail_fixed ho ht, tail_fixed ho hw, ordinary, prepend] at h
  exact h

/-- Every nonempty reduced conference word sends the range of the
vertex projection into the subspace of admissible tails. -/
theorem shift_starts {f : List DetLetter} (hf : isOutsideMaskPermGap f) (x : Space ho) :
    starts ho (path ho (dets f) (starts ho x)) = 0 := by
  apply ket_span ho (starts ho * path ho (dets f) * starts ho)
  intro w ha
  simp only [mul_apply_eq_comp]
  by_cases hw : Tail w
  · rw [tails_zero ho hw, map_zero, map_zero]
  obtain ⟨g, d, v, he, hg, hd, hv⟩ := split_head w [] ha hw
  rw [show w = _ from he, head_fixed ho hg hd hv, prepend, ← List.append_assoc]
  apply tails_zero
  rw [dets, dets, ← List.map_append, Tail, admissibleFrom_append_det, List.nil_append]
  refine ⟨hd, fun _ h => hf ?_, hv⟩
  have hh := inMaskPermGap_append h ((inMaskPermGap_detPathAdj_iff _).mpr hg)
  rwa [inMaskPermGap, List.append_assoc, detNormalForm_append,
    detNormalForm_append_detPathAdj, detNormalFormMul_one_right _ (detNormalForm_reduced _)] at hh

/-! ## The four conference involutions -/

private def maskPath : Fin 4 → List DetLetter :=
  ![[], [.mask false true], [.mask true false], [.mask true true]]

private def stepPath (i : Fin 4) : List DetLetter :=
  maskPath i ++ [.confStep] ++ maskPath i

private def steps : List (Fin 4) → List DetLetter
  | [] => []
  | i :: w => stepPath i ++ steps w

private def S (i : Fin 4) := path ho (dets (stepPath i))

private def walk (w : List (Fin 4)) := path ho (dets (steps w))

private lemma walk_empty : walk ho [] = 1 := path_id ho

private lemma walk_cons (i : Fin 4) (w : List (Fin 4)) :
    walk ho (i :: w) = S ho i * walk ho w := by
  rw [walk, steps, dets, List.map_append, path_append]
  rfl

private lemma step_nf (i : Fin 4) :
    detNormalForm (stepPath i) = ⟨[i], 0, 1⟩ := by
  fin_cases i <;> rfl

private lemma walk_nf {w : List (Fin 4)} (h : Arithmetic.ReducedWord w) :
    detNormalForm (steps w) = ⟨w, 0, 1⟩ := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [steps, detNormalForm_append, step_nf, ih h.2]
    have he : (fun x : Fin 4 => x) = id := rfl
    simp only [detNormalFormMul, actConf_one, xorFin4_zero_left, actMask_one, he,
      List.map_id, List.singleton_append, one_mul, reduceWord_eq_of_reduced h]

private lemma S_sq (i : Fin 4) : S ho i * S ho i = 1 := by
  rw [S, ← path_append, dets, ← List.map_append, ← path_id ho]
  apply det_eq ho (g := [])
  rw [detNormalForm_append, step_nf]
  simp [detNormalFormMul, detNormalForm, detNormalFormOne, actConf_one,
    actMask_one, xorFin4_zero_left, reduceWord, reduceStep]

private lemma S_symm (i : Fin 4) : SymOp (S ho i) := by
  intro x y
  rw [S, path_dual]
  have he : (dets (stepPath i)).adj = dets (stepPath i) := by fin_cases i <;> rfl
  rw [he]

private lemma S_norm (i : Fin 4) (x : Space ho) : ‖S ho i x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, S_symm ho i, ← mul_apply_eq_comp, S_sq, one_apply_eq_self]

private lemma walk_norm (w : List (Fin 4)) (x : Space ho) : ‖walk ho w x‖ = ‖x‖ := by
  induction w with
  | nil => rw [walk_empty, one_apply_eq_self]
  | cons i w ih => rw [walk_cons, mul_apply_eq_comp, S_norm, ih]

private lemma walk_zero {i : Fin 4} {w : List (Fin 4)} (hw : Arithmetic.ReducedWord (i :: w))
    (x : Space ho) : starts ho (walk ho (i :: w) (starts ho x)) = 0 := by
  apply shift_starts
  rw [isOutsideMaskPermGap, walk_nf hw]
  exact List.cons_ne_nil _ _

private def T : Op ho := (1 / 4 : ℝ) • ∑ i, S ho i

private lemma T_symm : SymOp (T ho) := by
  intro x y
  simp only [T, _root_.smul_apply, _root_.sum_apply, real_inner_smul_left,
    real_inner_smul_right, sum_inner, inner_sum, S_symm ho _ _ _]

private def maskOp (i : Fin 4) := path ho (dets (maskPath i))

private lemma mask_sum : chart ho = (1 / 4 : ℝ) • ∑ i, maskOp ho i := by
  rw [Fin.sum_univ_four, chart, dPlusCombo]
  have eq (r : ℝ) (w : OpenPath) (l : OpenCombo) :
      op ho ((r, w) :: l) = r • path ho w + op ho l := by
    rw [path, ← op_scale, ← op_append]
    simp [scaleCombo, single]
  have hz : op ho [] = 0 := by
    have he : elt [] = 0 := Subtype.ext (funext fun n =>
      evalCombo_nil (hq := card_zmod_mod_four _ (good n)))
    simp [op, he]
  simp only [eq, hz, add_zero, smul_add]
  change (1 / 4 : ℝ) • maskOp ho 0 + ((1 / 4 : ℝ) • maskOp ho 2 +
    ((1 / 4 : ℝ) • maskOp ho 1 + (1 / 4 : ℝ) • maskOp ho 3)) = _
  abel

private lemma mask_chart (i : Fin 4) : maskOp ho i * chart ho = chart ho := by
  have he (j : Fin 4) : maskOp ho i * maskOp ho j = maskOp ho (xorFin4 i j) := by
    rw [maskOp, maskOp, maskOp, ← path_append, dets, dets, ← List.map_append]
    apply det_eq
    fin_cases i <;> fin_cases j <;> rfl
  rw [mask_sum, mul_smul_comm, Finset.mul_sum]
  apply congrArg ((1 / 4 : ℝ) • ·)
  simp_rw [he]
  exact Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp (xorFin4_injective i))
    _ _ (fun _ => rfl)

private lemma T_chart (x : Space ho) (hx : chart ho x = x) : T ho x = X ho x := by
  have he (i : Fin 4) : S ho i x = maskOp ho i (path ho [.det .confStep] x) := by
    have hu : maskOp ho i x = x := by
      conv_lhs => rw [← hx, ← mul_apply_eq_comp, mask_chart, hx]
    rw [S, stepPath, dets, List.map_append, List.map_append, path_append, path_append,
      mul_apply_eq_comp, mul_apply_eq_comp]
    change maskOp ho i (path ho [.det .confStep] (maskOp ho i x)) = _
    rw [hu]
  rw [X, localXCombo, op_mul, op_mul]
  change T ho x = (chart ho * path ho [.det .confStep] * chart ho) x
  rw [mul_apply_eq_comp, hx, mul_apply_eq_comp, mask_sum, T]
  simp only [_root_.smul_apply, _root_.sum_apply, he]

/-! ## A resolvent calculation on the four-regular tree

On a nonempty word the two coordinates satisfy the homogeneous equations
for the real and imaginary parts of the resolvent at the imaginary unit.
The error in the branch equation is at most three quarters of the largest
error at its children. Boundedness therefore forces equality.
-/

private def q : ℝ := (Real.sqrt 7 - 2) / 3

private lemma q_pos : 0 < q := by
  unfold q
  linarith [lowerEdge_Rminus_bounds.1]

private lemma q_eq : (4 + 3 * q) * q = 1 := by
  unfold q
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]

private abbrev W := List (Fin 4)

private def BranchEq (a b : W → ℝ) :=
  ∀ i w, Arithmetic.ReducedWord (i :: w) →
    4 * a (i :: w) + ∑ j : Fin 4, b (j :: i :: w) = 0

private lemma branch_step {a b : W → ℝ} (ha : BranchEq a b)
    (hback : ∀ i w, b (i :: i :: w) = b w)
    {r : ℝ} (h : ∀ i w, Arithmetic.ReducedWord (i :: w) →
      |b (i :: w) - q * a w| ≤ r)
    (i : Fin 4) (w : W) (hw : Arithmetic.ReducedWord (i :: w)) :
    |a (i :: w) + q * b w| ≤ 3 / 4 * r := by
  let J := Finset.univ.erase i
  have hc : J.card = 3 := by simp [J]
  have hh := ha i w hw
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hback] at hh
  have he : (4 + 3 * q) * (a (i :: w) + q * b w) =
      -(∑ j ∈ J, (b (j :: i :: w) - q * a (i :: w))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul]
    change 4 * a _ + (b w + ∑ j ∈ J, b (j :: i :: w)) = 0 at hh
    push_cast
    linear_combination hh + b w * q_eq
  have hl := Finset.abs_sum_le_sum_abs
    (fun j => b (j :: i :: w) - q * a (i :: w)) J
  have ht : ∑ j ∈ J, |b (j :: i :: w) - q * a (i :: w)| ≤ ∑ _j ∈ J, r := by
    refine Finset.sum_le_sum fun j hj => h _ _ ⟨?_, hw⟩
    simpa using (Finset.mem_erase.mp hj).1.symm
  rw [Finset.sum_const, hc, nsmul_eq_mul] at ht
  have hb := hl.trans ht
  rw [← abs_neg, ← he, abs_mul, abs_of_pos (by have := q_pos; positivity : 0 < 4 + 3 * q)] at hb
  push_cast at hb
  nlinarith only [hb, mul_nonneg q_pos.le (abs_nonneg (a (i :: w) + q * b w))]

private lemma branch_exact {a b : W → ℝ} (ha : BranchEq a b) (hb : BranchEq b (-a))
    (h₁ : ∀ i w, a (i :: i :: w) = a w) (h₂ : ∀ i w, b (i :: i :: w) = b w)
    (c : ℝ) (h : ∀ w, |a w| ≤ c ∧ |b w| ≤ c)
    (i : Fin 4) (w : W) (hw : Arithmetic.ReducedWord (i :: w)) :
    a (i :: w) = -q * b w ∧ b (i :: w) = q * a w := by
  let r (n : ℕ) := (3 / 4 : ℝ) ^ n * (c + q * c)
  have aux (n : ℕ) : ∀ j u, Arithmetic.ReducedWord (j :: u) →
      |a (j :: u) + q * b u| ≤ r n ∧ |b (j :: u) - q * a u| ≤ r n := by
    induction n with
    | zero =>
      intro j u _
      simp only [r, pow_zero, one_mul]
      constructor
      · refine (abs_add_le ..).trans (add_le_add (h _).1 ?_)
        rw [abs_mul, abs_of_pos q_pos]
        exact mul_le_mul_of_nonneg_left (h _).2 q_pos.le
      · refine (abs_sub ..).trans (add_le_add (h _).2 ?_)
        rw [abs_mul, abs_of_pos q_pos]
        exact mul_le_mul_of_nonneg_left (h _).1 q_pos.le
    | succ n ih =>
      intro j u hu
      rw [show r (n + 1) = 3 / 4 * r n by unfold r; rw [pow_succ']; ring]
      refine ⟨branch_step ha h₂ (fun l t ht => (ih l t ht).2) j u hu, ?_⟩
      have hp : ∀ l t, Arithmetic.ReducedWord (l :: t) →
          |(-a) (l :: t) - q * b t| ≤ r n := by
        intro l t ht
        rw [Pi.neg_apply, ← neg_add', abs_neg]
        exact (ih _ _ ht).1
      simpa only [Pi.neg_apply, mul_neg, ← sub_eq_add_neg] using
        branch_step hb (by simp [h₁]) hp j u hu
  have ht : Tendsto r atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num)).mul_const (c + q * c)
  have he := abs_nonpos_iff.mp (ge_of_tendsto ht (Eventually.of_forall fun n => (aux n i w hw).1))
  have hf := abs_nonpos_iff.mp (ge_of_tendsto ht (Eventually.of_forall fun n => (aux n i w hw).2))
  exact ⟨by linarith, sub_eq_zero.mp hf⟩

private def coeff (x y : Space ho) (w : W) := ⟪walk ho w (starts ho x), y⟫

private lemma coeff_back (x y : Space ho) (i : Fin 4) (w : W) :
    coeff ho x y (i :: i :: w) = coeff ho x y w := by
  rw [coeff, walk_cons, walk_cons, ← mul_assoc, S_sq, one_mul]
  rfl

private lemma coeff_bound (x y : Space ho) (w : W) :
    |coeff ho x y w| ≤ ‖starts ho x‖ * ‖y‖ := by
  simpa only [coeff, walk_norm] using abs_real_inner_le_norm (walk ho w (starts ho x)) y

private lemma coeff_sum (x y : Space ho) (w : W) :
    ∑ i : Fin 4, coeff ho x y (i :: w) = 4 * coeff ho x (T ho y) w := by
  simp only [coeff, walk_cons, mul_apply_eq_comp, S_symm ho _ _ _, T, _root_.smul_apply,
    _root_.sum_apply, real_inner_smul_right, inner_sum]
  ring

private lemma coeff_eq (x : Space ho) {y z u : Space ho}
    (hy : y + T ho z = u) (hu : starts ho u = u) :
    BranchEq (coeff ho x y) (coeff ho x z) := by
  intro i w hw
  rw [coeff_sum, ← mul_add, coeff, coeff, ← inner_add_right, hy, ← hu,
    ← (starts_proj ho).symm, walk_zero ho hw, inner_zero_left, mul_zero]

private lemma root_eq (x : Space ho) {y z u v : Space ho}
    (hy : y + T ho z = u) (hz : z - T ho y = v)
    (hu : starts ho u = u) (hv : starts ho v = v) :
    (1 + q) * ⟪starts ho x, y⟫ = ⟪starts ho x, u⟫ ∧
      (1 + q) * ⟪starts ho x, z⟫ = ⟪starts ho x, v⟫ := by
  have hb : BranchEq (coeff ho x z) (-coeff ho x y) := by
    rw [show -coeff ho x y = coeff ho x (-y) by ext; simp [coeff]]
    exact coeff_eq ho x (by rw [map_neg, ← sub_eq_add_neg, hz]) hv
  have h := branch_exact (coeff_eq ho x hy hu) hb (coeff_back ho x y) (coeff_back ho x z)
    (‖starts ho x‖ * (‖y‖ + ‖z‖)) (fun w =>
      ⟨(coeff_bound ho x y w).trans (by gcongr; exact le_add_of_nonneg_right (norm_nonneg _)),
       (coeff_bound ho x z w).trans (by gcongr; exact le_add_of_nonneg_left (norm_nonneg _))⟩)
  have h₁ := coeff_sum ho x y []
  have h₂ := coeff_sum ho x z []
  rw [Finset.sum_congr rfl (fun i _ => (h i [] (by simp [Arithmetic.ReducedWord])).1)] at h₁
  rw [Finset.sum_congr rfl (fun i _ => (h i [] (by simp [Arithmetic.ReducedWord])).2)] at h₂
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, coeff, walk_empty, one_apply_eq_self] at h₁ h₂
  rw [← hy, ← hz, inner_add_right, inner_sub_right]
  constructor <;> linarith only [h₁, h₂]

private lemma solve (u v : Space ho) :
    ∃ y z, y + T ho z = u ∧ z - T ho y = v := by
  let A := 1 + T ho * T ho
  have ha : OpCoercive A 1 := by
    intro x
    rw [one_mul, show A = 1 + T ho * T ho from rfl, _root_.add_apply, one_apply_eq_self,
      mul_apply_eq_comp,
      inner_add_right, ← T_symm ho]
    exact le_add_of_nonneg_right real_inner_self_nonneg
  let y := Ring.inverse A (u - T ho v)
  have hy : A y = u - T ho v := op_inverse_apply (ha.isUnit zero_lt_one) _
  change y + T ho (T ho y) = _ at hy
  refine ⟨y, v + T ho y, ?_, add_sub_cancel_right ..⟩
  rw [map_add, add_comm (T ho v), ← add_assoc, hy, sub_add_cancel]

private lemma lower_form (x : Space ho) :
    (1 + q) * ⟪x, starts ho x⟫ + (3 + Real.sqrt 7) * ⟪T ho x, starts ho (T ho x)⟫ ≤
      ⟪x, x⟫ + ⟪T ho x, T ho x⟫ := by
  let u := (1 + q) • starts ho x
  let v := (3 + Real.sqrt 7) • starts ho (T ho x)
  obtain ⟨y, z, hy, hz⟩ := solve ho u (-v)
  have hu : starts ho u = u := by simp [u, (starts_proj ho).idem]
  have hv : starts ho (-v) = -v := by simp [v, (starts_proj ho).idem]
  have h₁ := (root_eq ho x hy hz hu hv).1
  have h₂ := (root_eq ho (T ho x) hy hz hu hv).2
  have hp (a : Space ho) : ⟪starts ho a, starts ho a⟫ = ⟪a, starts ho a⟫ := by
    rw [(starts_proj ho).symm, (starts_proj ho).idem]
  have he : ⟪starts ho x, y⟫ = ⟪x, starts ho x⟫ := by
    apply mul_left_cancel₀ (show 1 + q ≠ 0 by have := q_pos; positivity)
    rw [h₁, show u = (1 + q) • starts ho x from rfl, real_inner_smul_right, hp]
  have hf : ⟪starts ho (T ho x), T ho y⟫ = ⟪T ho x, starts ho (T ho x)⟫ := by
    rw [show z = -v + T ho y from sub_eq_iff_eq_add.mp hz, inner_add_right,
      inner_neg_right, show v = (3 + Real.sqrt 7) • starts ho (T ho x) from rfl,
      real_inner_smul_right, hp] at h₂
    apply mul_left_cancel₀ (show 1 + q ≠ 0 by have := q_pos; positivity)
    have hs : q * (3 + Real.sqrt 7) = 1 + q := by
      unfold q
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    linear_combination h₂ + ⟪T ho x, starts ho (T ho x)⟫ * hs
  have hi : y + T ho (T ho y) = u + T ho v := by
    rw [show z = -v + T ho y from sub_eq_iff_eq_add.mp hz, map_add, map_neg] at hy
    rw [← hy]
    abel
  have hs (a : Space ho) : ⟪a, y⟫ + ⟪T ho a, T ho y⟫ =
      ⟪a, u⟫ + ⟪T ho a, v⟫ := by
    rw [T_symm ho, ← inner_add_right, hi, inner_add_right, T_symm ho]
  have ha := hs x
  have hb := hs y
  simp only [u, v, real_inner_smul_right] at ha hb
  rw [real_inner_comm (starts ho x) y, real_inner_comm (starts ho (T ho x)) (T ho y),
    he, hf] at hb
  have hsq (a b : Space ho) : 0 ≤ ⟪a, a⟫ - 2 * ⟪a, b⟫ + ⟪b, b⟫ := by
    have h := real_inner_self_nonneg (x := a - b)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm a b] at h
    linarith only [h]
  linarith only [ha, hb, hsq x y, hsq (T ho x) (T ho y)]

private lemma starts_nonneg (x : Space ho) : 0 ≤ ⟪x, starts ho x⟫ := by
  have h := real_inner_self_nonneg (x := starts ho x)
  rwa [(starts_proj ho).symm, (starts_proj ho).idem] at h

/-- The lower edge in the physical chart with the exact tree constants. -/
theorem lower_on_chart (x : Space ho) (hx : chart ho x = x) :
    ((1 + Real.sqrt 7) / 3) * ⟪x, starts ho x⟫ +
      (3 + Real.sqrt 7) * ⟪X ho x, starts ho (X ho x)⟫ ≤ ⟪x, minus ho x⟫ := by
  have h := lower_form ho x
  rw [T_chart ho x hx, show 1 + q = (1 + Real.sqrt 7) / 3 by unfold q; ring] at h
  rw [minus, _root_.add_apply, one_apply_eq_self, mul_apply_eq_comp, inner_add_right,
    ← X_symm ho]
  exact h

/-- The first projection applied to the two sources $I,X$. -/
def compressed (R : PairMat) : Op ho :=
  R 0 0 • starts ho + R 0 1 • (starts ho * X ho) +
    R 1 0 • (X ho * starts ho) + R 1 1 • (X ho * starts ho * X ho)

theorem compressed_form (R : PairMat) (x y : Space ho) :
    ⟪x, compressed ho R y⟫ =
      ⟪sourceCol (X ho) x, matrixLift R (diagAct (starts ho) (sourceCol (X ho) y))⟫ := by
  simp [compressed, PiLp.inner_apply, matrixLift, sourceCol, diagAct, Fin.sum_univ_two,
    inner_add_right, real_inner_smul_right, X_symm ho _ _]
  ring

theorem minus_bound (x : Space ho) (hx : chart ho x = x) :
    ⟪x, compressed ho twoCopiesRminus x⟫ ≤ ⟪x, minus ho x⟫ := by
  refine le_trans ?_ (lower_on_chart ho x hx)
  simp only [compressed, twoCopiesRminus, of_apply, cons_val', cons_val_zero, cons_val_one,
    zero_smul, add_zero, _root_.add_apply, _root_.smul_apply, mul_apply_eq_comp,
    inner_add_right, real_inner_smul_right, ← X_symm ho x]
  exact add_le_add
    (mul_le_mul_of_nonneg_right lowerEdge_Rminus_bounds.1.le (starts_nonneg ho _))
    (mul_le_mul_of_nonneg_right lowerEdge_Rminus_bounds.2.le (starts_nonneg ho _))

private lemma V_chart (f : VertexAlgebra) : chart ho * V ho f = V ho f * chart ho := by
  obtain ⟨g, x, hx, _, ht⟩ := spec ho f
  refine (isClosed_eq (f := fun A : Op ho => (chart ho).comp A) (g := fun A => A.comp (chart ho))
    (continuous_const.clm_comp continuous_id)
    (continuous_id.clm_comp continuous_const)).mem_of_tendsto ht (Eventually.of_forall fun i => ?_)
  change chart ho * rep ho (x i) = rep ho (x i) * chart ho
  rw [chart, op, ← map_mul, ← map_mul]
  apply congrArg (rep ho)
  apply Subtype.ext
  funext n
  simp only [Subalgebra.coe_mul, Pi.mul_apply, elt, ev, evalCombo_dPlusCombo, hx i n,
    Matrix.diagonal_mul_diagonal, mul_comm]

theorem lift_chart (x : Space ho) (i : Fin 2) : chart ho (lift ho x i) = lift ho x i := by
  change chart ho (V ho _ (chart ho x)) = V ho _ (chart ho x)
  rw [← mul_apply_eq_comp, V_chart, mul_apply_eq_comp, (chart_projection ho).idem]

private lemma X_bound : ‖X ho‖ ≤ 1 := by
  apply (symbol_view ho 0 .edge).bound
  intro p _ hp
  simpa [poly, PolyWord.toChartWord] using matOpNormLe_localX (card_zmod_mod_four p hp)

private lemma plus_rounding (x : Space ho) :
    ⟪x, facePrecision WeightedInverse.semiweight (X ho) (B ho Degree8.b') x⟫ ≤
      ⟪x, plus ho Degree8.b' x⟫ := by
  have h := (real_inner_le_norm x (X ho x)).trans
    (mul_le_mul_of_nonneg_left (contraction ho (X_bound ho) x) (norm_nonneg x))
  rw [← sq, ← real_inner_self_eq_norm_sq] at h
  simp only [facePrecision, plus, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
    inner_sub_right, real_inner_smul_right, WeightedInverse.semiweight]
  norm_num [Degree8.z', Degree8.lam', fiveCertZ, fiveCertLam]
  rw [real_inner_self_eq_norm_sq] at h
  linarith only [h, sq_nonneg ‖x‖]

private lemma compressed_le {M N : PairMat} (h : (M - N).PosSemidef) (x : Space ho) :
    ⟪x, compressed ho N x⟫ ≤ ⟪x, compressed ho M x⟫ := by
  rw [compressed_form, compressed_form]
  let v := sourceCol (X ho) x
  have he (R : PairMat) :
      ⟪v, matrixLift R (diagAct (starts ho) v)⟫ =
        ⟪diagAct (starts ho) v, matrixLift R (diagAct (starts ho) v)⟫ := by
    rw [diagAct_symm (starts_proj ho).symm, matrixLift_comm, diagAct_idem (starts_proj ho)]
  rw [he, he]
  exact matrixLift_le h _

theorem plus_bound (h : FaceTestBound ho Degree8.b' WeightedInverse.semiweight)
    (x : Space ho) :
    ⟪x, compressed ho fiveCertRplus x⟫ ≤ ⟪x, plus ho Degree8.b' x⟫ := by
  refine (compressed_le ho fiveCertRplus_lt_exact.posSemidef x).trans ?_
  rw [compressed_form]
  have he : fiveCertM = WeightedInverse.semiweight.M := by
    norm_num [fiveCertM, WeightedInverse.semiweight, WeightedInverse.moment,
      Degree8.m0, Degree8.m1, Degree8.m2, Degree8.gam, Degree8.eta]
  rw [he]
  exact (h x).trans (plus_rounding ho x)

private lemma tensor_form (R M : PairMat) (y : Double ho) :
    ⟪sources ho y, matrixLift (twoCopiesTensor R M) (diagAct (starts ho) (sources ho y))⟫ =
      ⟪y, matrixLift M (diagAct (compressed ho R) y)⟫ := by
  simp [PiLp.inner_apply, matrixLift, diagAct, sources, twoCopiesTensor, twoCopiesBlock,
    Fin.sum_univ_four, Fin.sum_univ_two, inner_add_right, real_inner_smul_right,
    compressed_form, sourceCol]
  ring

private lemma minus_tensor (y : Double ho) (hy : ∀ i, chart ho (y i) = y i) :
    ⟪y, matrixLift fiveCertN (diagAct (compressed ho twoCopiesRminus) y)⟫ ≤
      ⟪y, matrixLift fiveCertN (diagAct (minus ho) y)⟫ := by
  have h (x : Space ho) :
      ⟪x, (chart ho * compressed ho twoCopiesRminus * chart ho) x⟫ ≤
        ⟪x, (chart ho * minus ho * chart ho) x⟫ := by
    simp only [mul_apply_eq_comp, ← chart_symm ho x]
    exact minus_bound ho _ ((chart_projection ho).idem x)
  have hm := matrixLift_mono fiveCert_weights_posDef.2.posSemidef h y
  simpa only [PiLp.inner_apply, matrixLift, diagAct, inner_sum, real_inner_smul_right,
    mul_apply_eq_comp, ← chart_symm ho _ _, hy] using hm

/-- The two-copy estimate is only needed on the chart. The positive
part uses exactly the same two sources as the Row 11 face test. -/
theorem two_on_chart (h : FaceTestBound ho Degree8.b' WeightedInverse.semiweight)
    (y : Double ho) (hy : ∀ i, chart ho (y i) = y i) :
    ⟪sources ho y, matrixLift fiveCertR (diagAct (starts ho) (sources ho y))⟫ ≤
      ⟪y, precision12 ho Degree8.b' y⟫ := by
  have he (A B : Four) (v : Column 4 (Space ho)) :
      matrixLift (A + B) v = matrixLift A v + matrixLift B v := by
    ext i
    simp [matrixLift, add_smul, Finset.sum_add_distrib]
  rw [fiveCertR, twoCopiesR, he, inner_add_right, tensor_form, tensor_form, precision12,
    inner_add_right]
  exact add_le_add (matrixLift_mono fiveCert_weights_posDef.1.posSemidef (plus_bound ho h) y)
    (minus_tensor ho y hy)

theorem row12Comparison_of_row11_inner
    (h : FaceTestBound ho Degree8.b' WeightedInverse.semiweight) : Row12Comparison := by
  refine (copies_iff ho).mpr ⟨Degree8.b', fun x => ?_⟩
  exact (outer12 ho _).trans (two_on_chart ho h (lift ho x) (lift_chart ho x))

theorem row12_of_row11_inner (h : FaceTestBound ho Degree8.b' WeightedInverse.semiweight) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12 ho (row12Comparison_of_row11_inner ho h)

/-! ## Return from the primed parameters to the sign tests -/

open Rows6And8And10ChartBridge Row10AndRow7OpenWordBridge
open Rows7And10CertifiedScalarBridgePush

private def change (g t : ℝ) : PairMat := !![1, 0; g / 2, t]

private def costMatrix (r z l e : ℝ) : PairMat :=
  !![e - r * z - (r - 1) / 4, l / 2; l / 2, r - 1]

private lemma source_change (g t : ℝ) (x : Space ho) (hx : chart ho x = x) :
    sourceCol (D ho g t) x = matrixLift (change g t) (sourceCol (X ho) x) := by
  ext i
  fin_cases i <;> simp [matrixLift, change, sourceCol, D, hx, Fin.sum_univ_two]

private lemma mark_form (b : ℝ) (x : Space ho) (hx : chart ho x = x) :
    ⟪x, B ho b x⟫ = (1 - b) * (⟪X ho x, X ho x⟫ - ⟪x, x⟫ / 4) +
      b * ⟪x, op ho opB1Combo x⟫ := by
  rw [B, mark, op_append, op_scale, op_scale, plain, op_append, op_mul, op_scale]
  change ⟪x, ((1 - b) • (X ho * X ho + (-(1 / 4 : ℝ)) • chart ho) +
    b • op ho opB1Combo) x⟫ = _
  simp only [_root_.add_apply, _root_.smul_apply, mul_apply_eq_comp, hx,
    inner_add_right, real_inner_smul_right, ← X_symm ho x (X ho x)]
  ring

private lemma cost_form (p : WeightedInverse.Test) (b r l e : ℝ) (x : Space ho)
    (hx : chart ho x = x) :
    let v := sourceCol (X ho) x
    ⟪x, (B ho (r * b) + l • X ho) x⟫ +
        ⟪v, matrixLift (costMatrix r p.z (r * p.lam - l) e) v⟫ +
        r * ⟪x, facePrecision p (X ho) (B ho b) x⟫ = e * ‖x‖ ^ 2 := by
  simp only [facePrecision, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    one_apply_eq_self, inner_add_right, inner_sub_right, real_inner_smul_right,
    mark_form ho _ x hx, ← real_inner_self_eq_norm_sq]
  simp [matrixLift, costMatrix, sourceCol, PiLp.inner_apply, Fin.sum_univ_two, inner_add_right,
    real_inner_smul_right, X_symm ho _ _]
  ring

private lemma from_face {p : WeightedInverse.Test} {b r : ℝ} (l g t e : ℝ)
    (M : PairMat) (hr : 0 ≤ r) (hm : M.PosDef)
    (hc : (change g t)ᴴ * (swapPair * M * swapPair) * change g t =
      costMatrix r p.z (r * p.lam - l) e)
    (hi : (change g t)ᴴ * M⁻¹ * change g t = r • p.M⁻¹)
    (h : FaceTestBound ho b p) : PairTest ho (r * b) l g t e := by
  refine ⟨M, hm, fun x hx => ?_⟩
  dsimp only
  rw [source_change ho g t x hx, matrixLift_comm, matrixLift_adjoint,
    ← matrixLift_mul, ← matrixLift_mul, hc, matrixLift_adjoint,
    ← matrixLift_mul, ← matrixLift_mul, hi]
  have hs (y : Column 2 (Space ho)) : matrixLift (r • p.M⁻¹) y = r • matrixLift p.M⁻¹ y := by
    ext i
    simp [matrixLift, smul_smul]
  rw [hs, real_inner_smul_right]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h x) hr)).trans_eq
    (cost_form ho p b r l e x hx)

private lemma pair_base {b l g t e : ℝ} (h : PairTest ho b l g t e)
    (x : Space ho) (hx : chart ho x = x) :
    ⟪x, (B ho b + l • X ho) x⟫ ≤ e * ‖x‖ ^ 2 := by
  obtain ⟨M, hm, ha⟩ := h
  let v := sourceCol (D ho g t) x
  have hs : swapPairᴴ = swapPair := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swapPair]
  have hp := matrixLift_pos hm.posSemidef (matrixLift swapPair v)
  rw [matrixLift_adjoint, ← matrixLift_mul, ← matrixLift_mul, hs] at hp
  have hq := matrixLift_pos hm.inv.posSemidef (diagAct (starts ho) v)
  rw [diagAct_symm (starts_proj ho).symm, matrixLift_comm, diagAct_idem (starts_proj ho)] at hq
  exact (le_add_of_nonneg_right hp).trans ((le_add_of_nonneg_right hq).trans (ha x hx))

private lemma sign_scaled {b l g t e : ℝ} (h : PairTest ho b l g t e)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    SignComparison b l (s * g) (s * t) e := by
  apply sign_of_edge ho
  intro y
  have hx : chart ho (sign ho y) = sign ho y := DFunLike.congr_fun (sign_corner ho) y
  have hl := ((sign_iff ho b l g t e).mp (sign_of_pair ho h)) y
  have hb := (pair_base ho h _ hx).trans (mul_le_mul (le_max_right _ _)
    (pow_le_pow_left₀ (norm_nonneg _) (contraction ho (sign_norm ho) y) 2)
    (sq_nonneg _) (le_max_left ..))
  have he : D ho (s * g) (s * t) = s • D ho g t := by
    rw [D, D, smul_add, smul_smul, smul_smul, mul_div_assoc]
  rw [signed, mul_apply_eq_comp, mul_apply_eq_comp, ← sign_symm ho, forcing_eq] at hl ⊢
  rw [he, mul_smul_comm, smul_mul_assoc, ← smul_add]
  simp only [_root_.add_apply, _root_.smul_apply, inner_add_right, real_inner_smul_right] at hl hb ⊢
  linarith only [mul_le_mul_of_nonneg_left hl hs,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht)]

open WeightedInverse (semiweight)

theorem row10_pair_of_inner (h : FaceTestBound ho Degree8.b' semiweight) :
    PairTest ho row10B row10Lam row10Gam row10Eta Degree8.z := by
  have hb : row10B = (Degree8.r : ℝ) * Degree8.b' := by
    norm_num [row10B, Degree8.b', Degree8.r, Degree8.eta, Degree8.m0]
  rw [hb]
  refine from_face ho _ _ _ _
    !![Degree8.m0, Degree8.m1; Degree8.m1, Degree8.m2] ?_ ?_ ?_ ?_ h
  · norm_num [Degree8.r, Degree8.eta, Degree8.m0]
  · apply WeightedInverse.pair_pos <;> norm_num [Degree8.m0, Degree8.m1, Degree8.m2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [costMatrix, change, swapPair, Matrix.mul_apply, Fin.sum_univ_two, row10Lam,
        row10Gam, row10Eta, Degree8.r, Degree8.z, semiweight, Degree8.z', Degree8.lam',
        Degree8.eta, Degree8.m0, Degree8.m1, Degree8.m2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [change, Matrix.mul_apply, Fin.sum_univ_two, WeightedInverse.inv_pair,
        row10Gam, row10Eta, Degree8.r, semiweight, WeightedInverse.moment,
        Degree8.gam, Degree8.eta, Degree8.m0, Degree8.m1, Degree8.m2]

theorem row8_pair_of_inner (h : FaceTestBound ho WeightedTree.b' WeightedInverse.weighted) :
    PairTest ho row8B row8Lam VertexFiber.gam VertexFiber.eta VertexFiber.z := by
  let r := 1 + VertexFiber.eta ^ 2 * VertexFiber.m0
  have hb : row8B = r * WeightedTree.b' := by
    norm_num [r, row8B, WeightedTree.b', VertexFiber.eta, VertexFiber.m0]
  rw [hb]
  refine from_face ho _ _ _ _
    !![VertexFiber.m0, VertexFiber.m1; VertexFiber.m1, VertexFiber.m2] ?_ ?_ ?_ ?_ h
  · norm_num [r, VertexFiber.eta, VertexFiber.m0]
  · apply WeightedInverse.pair_pos <;>
      norm_num [VertexFiber.m0, VertexFiber.m1, VertexFiber.m2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [costMatrix, change, swapPair, Matrix.mul_apply, Fin.sum_univ_two, r, row8Lam,
        VertexFiber.z, WeightedInverse.weighted, VertexFiber.gam, VertexFiber.eta,
        VertexFiber.m0, VertexFiber.m1, VertexFiber.m2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [change, Matrix.mul_apply, Fin.sum_univ_two, WeightedInverse.inv_pair,
        r, WeightedInverse.weighted, WeightedInverse.moment, VertexFiber.gam, VertexFiber.eta,
        VertexFiber.m0, VertexFiber.m1, VertexFiber.m2]

theorem row7_scalar_of_inner (h : FaceTestBound ho Degree8.b' semiweight) :
    Row7ScalarComparison := by
  have hs := sign_scaled ho (row10_pair_of_inner ho h)
    (s := (1497 / 1000)⁻¹) (by norm_num) (by norm_num)
  norm_num [Row7ScalarComparison, row7Params, row10B, row10Gam, row10Eta, row10Lam] at hs ⊢
  exact hs

theorem row8Comparison_of_inner
    (h : FaceTestBound ho WeightedTree.b' WeightedInverse.weighted) : Row8Comparison := by
  have hs := sign_scaled ho (row8_pair_of_inner ho h)
    (s := (14862 / 10000)⁻¹) (by norm_num) (by norm_num)
  norm_num [Row8Comparison, row8Gam, row8Eta, VertexFiber.gam, VertexFiber.eta] at hs ⊢
  exact hs

theorem row10_scalar_of_inner (h : FaceTestBound ho Degree8.b' semiweight) :
    Row10ScalarComparison := by
  apply signComparison_mono (sign_of_pair ho (row10_pair_of_inner ho h))
  norm_num [Degree8.z, row10Edge]

/-! ## Compression of arbitrary polynomials in the two physical letters

The permutation at the end of a reduced path matters. The marked
letter is a sum of conjugates. Each conjugate has total permutation one.
-/

open Row5MellinCommutationCollapsePush

private abbrev Perm := Equiv.Perm (Fin 3)

private abbrev pm (g : List DetLetter) := (detNormalForm g).perm

private def melPath (p : Pair) : OpenPath := [.mellin p.1 p.2]

private inductive Line : Perm → OpenPath → Prop
  | det (g : List DetLetter) : Line (pm g) (dets g)
  | insert (g : List DetLetter) (p : Pair) {π : Perm} {v : OpenPath}
      (hp : 0 < p.1 + p.2) (hv : Line π v) (ha : AdmissibleFrom (some false) [] v) :
      Line (pm g * π) (dets g ++ melPath p ++ v)

private lemma pm_append (g f : List DetLetter) : pm (g ++ f) = pm g * pm f := by
  rw [pm, detNormalForm_append]
  rfl

private lemma Line.left {π : Perm} {w : OpenPath} (hw : Line π w) (g : List DetLetter) :
    Line (pm g * π) (dets g ++ w) := by
  cases hw with
  | det f => simpa only [pm_append, dets, List.map_append] using Line.det (g ++ f)
  | insert f p hp hv ha =>
    simpa only [pm_append, dets, List.map_append, List.append_assoc, mul_assoc] using
      Line.insert (g ++ f) p hp hv ha

private lemma Line.valid {π : Perm} {w : OpenPath} (hw : Line π w) :
    AdmissibleFrom none [] w := by
  cases hw with
  | det f =>
    rw [← List.append_nil (dets f), dets, admissibleFrom_append_det]
    trivial
  | insert f p hp hv ha =>
    rw [List.append_assoc, dets, admissibleFrom_append_det]
    exact ⟨hp, by simp, ha⟩

private def lines (π : Perm) : Submodule ℝ (Op ho) :=
  Submodule.span ℝ (path ho '' {w | Line π w})

private lemma line_mem {π : Perm} {w : OpenPath} (h : Line π w) : path ho w ∈ lines ho π :=
  Submodule.subset_span ⟨w, h, rfl⟩

private lemma trivial_mel : path ho (melPath (0, 0)) = 1 := by
  rw [← path_id ho]
  apply op_eq ho (A := fun _ => 1) (R := 0) (S := 0)
  · intro n
    rw [ev_single, melPath, evalOpenPath_singleton]
    exact Near.of_eq (zero_op (card_zmod_mod_four _ (good n))).symm
  · intro n
    rw [ev_single]
    exact Near.of_eq rfl

private lemma mel_slide {g : List DetLetter} (hg : inPairStabGap g) (p : Pair) :
    ∃ r : Pair, path ho (dets g) * path ho (melPath p) =
      path ho (melPath r) * path ho (dets g) := by
  obtain ⟨r, _, _, h⟩ := slide_mel g hg p
  refine ⟨r, ?_⟩
  rw [← path_append, ← path_append]
  apply op_eq ho (A := fun n => ev (single (melPath r ++ dets g)) n)
    (R := debt g * dim p) (S := 0)
  · intro n
    rw [ev_single, ev_single, evalOpenPath_append, evalOpenPath_append, melPath, melPath,
      evalOpenPath_singleton, evalOpenPath_singleton]
    exact (h _ (card_zmod_mod_four _ (good n))).symm
  · intro n
    rw [sub_self]
    exact remBound_zero

private lemma mel_fuse (p r : Pair) : path ho (melPath p) * path ho (melPath r) =
    ∑ i ∈ degrees p r, path ho (melPath i) := by
  rw [← path_append]
  apply path_sum ho (R := 0)
  intro n
  dsimp only
  simp only [evalOpenPath_append, melPath, evalOpenPath_singleton]
  exact Near.of_eq (fuse (o := false) (p := p) (r := r) (by simp [fits]) (by simp [fits])
    (card_zmod_mod_four _ (good n)))

private lemma mel_mem {π : Perm} {w : OpenPath} (hw : Line π w)
    (ha : AdmissibleFrom (some false) [] w) (p : Pair) :
    path ho (melPath p) * path ho w ∈ lines ho π := by
  by_cases h : 0 < p.1 + p.2
  · rw [← path_append]
    simpa only [show pm [] = 1 from rfl, one_mul, show dets [] = [] from rfl, List.nil_append]
      using line_mem ho (Line.insert [] p h hw ha)
  · rw [show p = (0, 0) by ext <;> simp <;> omega, trivial_mel, one_mul]
    exact line_mem ho hw

private lemma mel_gap {w : OpenPath} {g : List DetLetter} (hg : inPairStabGap g)
    (hw : AdmissibleFrom (some false) [] w) : AdmissibleFrom (some false) g w := by
  have hh (f : List DetLetter) (h : AdmissibleFrom (some false) f w) :
      AdmissibleFrom (some false) (g ++ f) w := by
    clear hw
    induction w generalizing f with
    | nil => trivial
    | cons a w ih =>
      cases a with
      | det l =>
        rw [AdmissibleFrom, List.append_assoc]
        exact ih _ h
      | ordinary d => exact ⟨h.1, by simp, h.2.2⟩
      | mellin a b =>
        refine ⟨h.1, fun _ hgf => h.2.1 rfl ?_, h.2.2⟩
        have hh := inPairStabGap_append ((inPairStabGap_detPathAdj_iff _).mpr hg) hgf
        rwa [inPairStabGap, detNormalForm_append, detNormalForm_append, detNormalForm_detPathAdj,
          ← detNormalFormMul_assoc, detNormalFormMul_inv_left,
          detNormalFormMul_one_left _ (detNormalForm_reduced _)] at hh
  simpa using hh [] hw

private lemma line_mel {π : Perm} {w : OpenPath} (hw : Line π w) (p : Pair) :
    path ho (melPath p) * path ho w ∈ lines ho π := by
  cases hw with
  | det g =>
    apply mel_mem ho (.det g)
    rw [← List.append_nil (dets g), dets, admissibleFrom_append_det]
    trivial
  | @insert g r σ v hr hv ha =>
    by_cases hg : inPairStabGap g
    · obtain ⟨s, he⟩ := mel_slide ho hg r
      rw [path_append, path_append, he, ← mul_assoc, ← mul_assoc, mel_fuse,
        Finset.sum_mul, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [mul_assoc, ← path_append]
      apply mel_mem ho (hv.left g)
      rw [dets, admissibleFrom_append_det, List.nil_append]
      exact mel_gap hg ha
    · apply mel_mem ho (.insert g r hr hv ha)
      rw [List.append_assoc, dets, admissibleFrom_append_det, List.nil_append]
      exact ⟨hr, fun _ => hg, ha⟩

private def Respects (L : Op ho) (τ : Perm) : Prop :=
  ∀ σ, ∀ R ∈ lines ho σ, L * R ∈ lines ho (τ * σ)

private lemma preserves (L : Op ho) (τ : Perm)
    (h : ∀ σ w, Line σ w → L * path ho w ∈ lines ho (τ * σ)) : Respects ho L τ := by
  intro σ R hr
  induction hr using Submodule.span_induction with
  | mem R hr =>
    obtain ⟨w, hw, rfl⟩ := hr
    exact h _ _ hw
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul a _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ a ha

private lemma respects_det (g : List DetLetter) : Respects ho (path ho (dets g)) (pm g) :=
  preserves ho _ _ fun _ _ h => by rw [← path_append]; exact line_mem ho (h.left g)

private lemma respects_mel (p : Pair) : Respects ho (path ho (melPath p)) 1 :=
  preserves ho _ _ fun _ _ h => by rw [one_mul]; exact line_mel ho h p

variable {ho}

private lemma Respects.prod {L R : Op ho} {σ τ : Perm}
    (h : Respects ho L σ) (g : Respects ho R τ) : Respects ho (L * R) (σ * τ) := by
  intro π U hu
  rw [mul_assoc, mul_assoc]
  exact h _ _ (g _ _ hu)

private lemma Respects.mul {L R : Op ho}
    (h : Respects ho L 1) (g : Respects ho R 1) : Respects ho (L * R) 1 :=
  one_mul (1 : Perm) ▸ h.prod g

private lemma Respects.add {L R : Op ho}
    (h : Respects ho L 1) (g : Respects ho R 1) : Respects ho (L + R) 1 := by
  intro π U hu
  rw [add_mul]
  exact Submodule.add_mem _ (h _ _ hu) (g _ _ hu)

private lemma Respects.scale {L : Op ho} (h : Respects ho L 1) (r : ℝ) :
    Respects ho (r • L) 1 := by
  intro π U hu
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ r (h _ _ hu)

variable (ho)

private lemma respects_chart : Respects ho (chart ho) 1 := by
  have h (i : Fin 4) : Respects ho (maskOp ho i) 1 := by
    have he : pm (maskPath i) = 1 := by fin_cases i <;> rfl
    exact he ▸ respects_det ho (maskPath i)
  rw [mask_sum, Fin.sum_univ_four]
  exact (((h 0).add (h 1) |>.add (h 2)).add (h 3)).scale _

private lemma respects_X : Respects ho (X ho) 1 := by
  rw [X, localXCombo, op_mul, op_mul]
  exact ((respects_chart ho).mul (respects_det ho [.confStep])).mul (respects_chart ho)

private lemma respects_phi : Respects ho (op ho (phiCombo 1 0)) 1 := by
  have eq (r : ℝ) (w : OpenPath) (l : OpenCombo) :
      op ho ((r, w) :: l) = r • path ho w + op ho l := by
    rw [path, ← op_scale, ← op_append]
    simp [scaleCombo, single]
  have hz : op ho [] = 0 := by
    have he : elt [] = 0 := Subtype.ext (funext fun n =>
      evalCombo_nil (hq := card_zmod_mod_four _ (good n)))
    simp [op, he]
  simp only [phiCombo, eq, hz, add_zero]
  exact ((respects_mel ho (1, 0)).scale _).add ((respects_mel ho (0, 1)).scale _)

private lemma respects_term (σ : Perm) : Respects ho (op ho (signedTermCombo σ)) 1 := by
  have h (π : Perm) : Respects ho (op ho (permCombo π)) π := by
    have he : pm [.perm π] = π := by
      change π * 1 = π
      rw [mul_one]
    exact he ▸ respects_det ho [.perm π]
  rw [signedTermCombo, op_scale, op_mul, op_mul]
  have hh := ((h σ⁻¹).prod (respects_phi ho)).prod (h σ)
  rw [mul_one, inv_mul_cancel] at hh
  exact hh.scale _

private lemma respects_B (b : ℝ) : Respects ho (B ho b) 1 := by
  rw [B, mark, op_append, op_scale, op_scale, plain, op_append, op_mul, op_scale,
    opB1Combo, op_mul, op_mul, opB1TorusCombo, op_append, op_append]
  have hc := respects_chart ho
  have hx := respects_X ho
  have ht := respects_term ho
  exact (((hx.mul hx).add (hc.scale _)).scale _).add
    (((hc.mul (((ht _).add (ht _)).add (ht _))).mul hc).scale _)

private lemma tail_end {π : Perm} {w : OpenPath} (hw : Line π w) :
    (trailingState (some false) [] w).1 = some false := by
  have hd (g f : List DetLetter) : (trailingState (some false) f (dets g)).1 = some false := by
    induction g generalizing f with
    | nil => rfl
    | cons a g ih => exact ih (f ++ [a])
  induction hw with
  | det g => exact hd _ _
  | insert g p hp hv ha ih =>
    rw [trailingState_append, trailingState_append]
    exact ih

private lemma shift_mellin (g : List DetLetter) (p : Pair) {π : Perm} {v : OpenPath}
    (hp : 0 < p.1 + p.2) (hv : Line π v) (ha : AdmissibleFrom (some false) [] v)
    (x : Space ho) :
    starts ho (path ho (dets g ++ melPath p ++ v) (starts ho x)) = 0 := by
  apply ket_span ho (starts ho * path ho (dets g ++ melPath p ++ v) * starts ho)
  intro w hw
  simp only [mul_apply_eq_comp]
  by_cases ht : Tail w
  · rw [tails_zero ho ht, map_zero, map_zero]
  obtain ⟨f, d, u, he, hf, hd, hu⟩ := split_head w [] hw ht
  rw [show w = _ from he, head_fixed ho hf hd hu, prepend]
  apply tails_zero
  rw [Tail, List.append_assoc, List.append_assoc, dets, admissibleFrom_append_det]
  refine ⟨hp, by simp, ?_⟩
  change AdmissibleFrom (some false) [] (v ++ (dets f ++ .ordinary d :: u))
  rw [admissibleFrom_append, tail_end hv, dets, admissibleFrom_append_det]
  exact ⟨ha, hd, by simp, hu⟩

private lemma vac_zero (w : OpenPath)
    (hh : ∀ i j, modelTrace ((dets (maskPath i)).adj ++ w ++ dets (maskPath j)) = 0) :
    ⟪chartVac ho, path ho w (chartVac ho)⟫ = 0 := by
  have hz (i j : Fin 4) :
      ⟪maskOp ho i (vacuum ho), path ho w (maskOp ho j (vacuum ho))⟫ = 0 :=
    (path_gram ho _ _ _).trans (hh i j)
  simp only [chartVac, mask_sum, _root_.smul_apply, _root_.sum_apply,
    map_smul, map_sum, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum, hz,
    Finset.sum_const_zero, mul_zero]

private lemma mask_mem (i : Fin 4) : inMaskPermGap (maskPath i) := by fin_cases i <;> rfl

private lemma no_mask_prod {g f : List DetLetter} (hg : isOutsideMaskPermGap g)
    (hf : inMaskPermGap f) : isOutsideMaskPermGap (g ++ f) := by
  intro h
  have hh := inMaskPermGap_append h ((inMaskPermGap_detPathAdj_iff _).mpr hf)
  apply hg
  rwa [inMaskPermGap, List.append_assoc, detNormalForm_append,
    detNormalForm_append_detPathAdj, detNormalFormMul_one_right _ (detNormalForm_reduced _)] at hh

private lemma vac_det_zero {g : List DetLetter} (hg : isOutsideMaskPermGap g) :
    ⟪chartVac ho, path ho (dets g) (chartVac ho)⟫ = 0 := by
  apply vac_zero
  intro i j
  rw [dets, OpenPath.adj_map_det, dets, dets, ← List.map_append, ← List.map_append,
    modelTrace_det ho, detMean, ite_eq_right]
  intro h
  have hm := inMaskPermGap_append (mask_mem i) (show inMaskPermGap _ from h.1)
  apply no_mask_prod hg (mask_mem j)
  rw [inMaskPermGap, List.append_assoc, ← List.append_assoc, detNormalForm_append,
    detNormalForm_append_detPathAdj, detNormalFormMul_one_left _ (detNormalForm_reduced _)] at hm
  exact hm

private lemma vac_mellin_zero (g : List DetLetter) (p : Pair) {π : Perm} {v : OpenPath}
    (hp : 0 < p.1 + p.2) (hv : Line π v) (ha : AdmissibleFrom (some false) [] v) :
    ⟪chartVac ho, path ho (dets g ++ melPath p ++ v) (chartVac ho)⟫ = 0 := by
  apply vac_zero
  intro i j
  rw [dets, OpenPath.adj_map_det]
  apply modelTrace_admissible ho
  apply admissibleOpenPath_append_det_right
  apply admissibleOpenPath_append_det_left
  exact ⟨⟨.mellin p.1 p.2, by simp [melPath], rfl⟩, (Line.insert g p hp hv ha).valid⟩

private lemma line_scalar {π : Perm} {w : OpenPath} (hw : Line π w) (he : π = 1)
    (x y : Space ho) (hx : starts ho x = x) (hy : starts ho y = y) (hcy : chart ho y = y) :
    ⟪x, path ho w y⟫ = ⟪x, y⟫ * ⟪chartVac ho, path ho w (chartVac ho)⟫ := by
  have hz (hh : ∀ z, starts ho (path ho w (starts ho z)) = 0)
      (hv : ⟪chartVac ho, path ho w (chartVac ho)⟫ = 0) :
      ⟪x, path ho w y⟫ = ⟪x, y⟫ * ⟪chartVac ho, path ho w (chartVac ho)⟫ := by
    rw [hv, mul_zero, ← hx, ← hy, (starts_proj ho).symm, hh, inner_zero_right]
  cases hw with
  | insert g p hp hv ha =>
    exact hz (shift_mellin ho g p hp hv ha) (vac_mellin_zero ho g p hp hv ha)
  | det g =>
    by_cases hg : (detNormalForm g).confWord = []
    · have hn (i : Fin 4) : detNormalForm (maskPath i) = ⟨[], i, 1⟩ := by fin_cases i <;> rfl
      have hh : path ho (dets g) = maskOp ho (detNormalForm g).mask := by
        apply det_eq
        rw [hn, ← hg, ← he]
      have hc : chart ho (chartVac ho) = chartVac ho := by
        rw [chartVac, map_smul, ← mul_apply_eq_comp, chart_idem]
      have hm (z : Space ho) (hc : chart ho z = z) : path ho (dets g) z = z := by
        rw [hh, ← hc, ← mul_apply_eq_comp, mask_chart]
      rw [hm y hcy, hm _ hc, chartVac_unit, mul_one]
    · exact hz (shift_starts ho hg) (vac_det_zero ho hg)

private lemma scalar {L : Op ho} (h : Respects ho L 1) (x y : Space ho)
    (hx : starts ho x = x) (hy : starts ho y = y) (hcy : chart ho y = y) :
    ⟪x, L y⟫ = ⟪x, y⟫ * ⟪chartVac ho, L (chartVac ho)⟫ := by
  have hi : (1 : Op ho) ∈ lines ho 1 := by rw [← path_id]; exact line_mem ho (.det [])
  have hl := h 1 _ hi
  rw [mul_one, mul_one] at hl
  clear h
  induction hl using Submodule.span_induction with
  | mem R hr =>
    obtain ⟨w, hw, rfl⟩ := hr
    exact line_scalar ho hw rfl x y hx hy hcy
  | zero => simp
  | add _ _ _ _ ha hb => simp only [_root_.add_apply, inner_add_right, ha, hb, mul_add]
  | smul r _ _ ha =>
    simp only [_root_.smul_apply, real_inner_smul_right, ha]
    ring

/-! ## Passing from polynomial moments to an inverse

The joint kernel of the moment functionals is closed and invariant.
Symmetry makes its orthogonal complement invariant as well.
This avoids any bound on the convergence rate of a polynomial expansion.
-/

private lemma inverse_moments {A : Op ho} (hs : SymOp A) (hu : IsUnit A)
    (u v : Double ho) (h : ∀ n : ℕ, ⟪u, diagAct (A ^ n) v⟫ = 0) :
    ⟪u, diagAct (Ring.inverse A) v⟫ = 0 := by
  let f (n : ℕ) : Double ho →ₗ[ℝ] ℝ :=
    { toFun := fun x => ⟪u, diagAct (A ^ n) x⟫
      map_add' := by
        intro x y
        simp [PiLp.inner_apply, diagAct, inner_add_right, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp [PiLp.inner_apply, diagAct, real_inner_smul_right, mul_add] }
  let K := ⨅ n, LinearMap.ker (f n)
  have hk (x : Double ho) : x ∈ K ↔ ∀ n : ℕ, ⟪u, diagAct (A ^ n) x⟫ = 0 :=
    Submodule.mem_iInf _
  have hcl : IsClosed (K : Set (Double ho)) := by
    change IsClosed (↑(⨅ n, LinearMap.ker (f n)) : Set (Double ho))
    rw [Submodule.coe_iInf]
    refine isClosed_iInter fun n => isClosed_eq ?_ continuous_const
    change Continuous fun x : Double ho => ⟪u, diagAct (A ^ n) x⟫
    simp only [PiLp.inner_apply, diagAct]
    fun_prop
  let : CompleteSpace K := hcl.completeSpace_coe
  have hi (x : Double ho) (hx : x ∈ K) : diagAct A x ∈ K := by
    apply (hk _).mpr
    intro n
    have hh := (hk _).mp hx (n + 1)
    rw [pow_succ] at hh
    exact hh
  let y := diagAct (Ring.inverse A) v
  have hy : diagAct A y = v := by
    ext i
    exact op_inverse_apply hu _
  have he : diagAct A y = diagAct A (K.starProjection y) := by
    have ht := K.sub_mem (show diagAct A y ∈ K from hy ▸ (hk v).mpr h)
      (hi _ (K.starProjection_apply_mem y))
    let z := diagAct A y - diagAct A (K.starProjection y)
    have hz : ⟪z, z⟫ = 0 := by
      have he : z = diagAct A (y - K.starProjection y) := by
        ext i
        simp [diagAct, z]
      conv_lhs => lhs; rw [he]
      rw [diagAct_symm hs]
      exact Submodule.starProjection_inner_eq_zero _ _ (hi z ht)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  have he' : y = K.starProjection y := by
    ext i
    have hi : Function.Injective A := by
      apply Function.LeftInverse.injective (g := ⇑(Ring.inverse A))
      intro x
      rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu, one_apply_eq_self]
    exact hi (congrArg (fun w : Double ho => w i) he)
  have hh := (hk y).mp (K.starProjection_eq_self_iff.mp he'.symm) 0
  rw [pow_zero] at hh
  exact hh

private lemma respects_one : Respects ho 1 1 := by
  intro σ R hr
  rwa [one_mul, one_mul]

private lemma respects_pow {A : Op ho} (ha : Respects ho A 1) (n : ℕ) :
    Respects ho (A ^ n) 1 := by
  induction n with
  | zero => rw [pow_zero]; exact respects_one ho
  | succ n ih => rw [pow_succ]; exact ih.mul ha

private lemma inv_scalar {L R A : Op ho} (hl : Respects ho L 1) (hr : Respects ho R 1)
    (ha : Respects ho A 1) (hs : SymOp A) (hu : IsUnit A) (hL : SymOp L)
    (x y : Space ho) (hx : starts ho x = x) (hy : starts ho y = y) (hcy : chart ho y = y) :
    ⟪L x, Ring.inverse A (R y)⟫ =
      ⟪x, y⟫ * ⟪L (chartVac ho), Ring.inverse A (R (chartVac ho))⟫ := by
  let u : Double ho := WithLp.toLp 2 ![L x, (-⟪x, y⟫) • L (chartVac ho)]
  let v : Double ho := WithLp.toLp 2 ![R y, R (chartVac ho)]
  have he (U : Op ho) : ⟪u, diagAct U v⟫ = 0 ↔
      ⟪L x, U (R y)⟫ = ⟪x, y⟫ * ⟪L (chartVac ho), U (R (chartVac ho))⟫ := by
    simp [PiLp.inner_apply, diagAct, Fin.sum_univ_two, u, v, real_inner_smul_left,
      ← sub_eq_add_neg, sub_eq_zero]
  apply (he _).mp
  apply inverse_moments ho hs hu
  intro n
  rw [he, hL, hL (chartVac ho)]
  exact scalar ho ((hl.mul (respects_pow ho ha n)).mul hr) x y hx hy hcy

abbrev precision (b : ℝ) (p : WeightedInverse.Test) : Op ho :=
  facePrecision p (X ho) (B ho b)

private lemma precision_symm (b : ℝ) (p : WeightedInverse.Test) :
    SymOp (precision ho b p) := by
  intro x y
  simp only [precision, facePrecision, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    B_symm ho b _ _, X_symm ho _ _]

private lemma respects_precision (b : ℝ) (p : WeightedInverse.Test) :
    Respects ho (precision ho b p) 1 := by
  rw [precision, facePrecision, sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ (B ho b),
    ← neg_one_smul ℝ (p.lam • X ho)]
  exact (((respects_one ho).scale _).add ((respects_B ho b).scale _)).add
    (((respects_X ho).scale _).scale _)

/-- Matrix of the two sources at a unit vector. -/
def moments {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U R : H →L[ℝ] H) (v : H) : PairMat :=
  !![⟪v, R v⟫, ⟪v, R (U v)⟫; ⟪U v, R v⟫, ⟪U v, R (U v)⟫]

/-- Only the vacuum and its image under the conference letter enter here. -/
def vacuumMatrix (b : ℝ) (p : WeightedInverse.Test) : PairMat :=
  moments (X ho) (Ring.inverse (precision ho b p)) (chartVac ho)

/-- The vacuum resolvent gives the exact inverse form on the vertex subspace. -/
theorem compression {b : ℝ} {p : WeightedInverse.Test}
    (hu : IsUnit (precision ho b p)) (w : Double ho)
    (hw : ∀ i, starts ho (w i) = w i) (hc : ∀ i, chart ho (w i) = w i) :
    ⟪sourceRow (X ho) w, Ring.inverse (precision ho b p) (sourceRow (X ho) w)⟫ =
      ⟪w, matrixLift (vacuumMatrix ho b p) w⟫ := by
  have h {L R : Op ho} (hl : Respects ho L 1) (hr : Respects ho R 1)
      (hL : SymOp L) (i j : Fin 2) :=
    inv_scalar ho hl hr (respects_precision ho b p) (precision_symm ho b p) hu hL
      _ _ (hw i) (hw j) (hc j)
  have h1 := respects_one ho
  have hX := respects_X ho
  have hs : SymOp (1 : Op ho) := fun _ _ => rfl
  have h00 := h h1 h1 hs 0 0
  have h01 := h h1 hX hs 0 1
  have h10 := h hX h1 (X_symm ho) 1 0
  have h11 := h hX hX (X_symm ho) 1 1
  simp only [one_apply_eq_self] at h00 h01 h10
  simp [PiLp.inner_apply, sourceRow, map_add, inner_add_left, inner_add_right, matrixLift,
    Fin.sum_univ_two, real_inner_smul_right, vacuumMatrix, moments, h00, h01, h10, h11]
  ring

private lemma starts_chart (x : Space ho) :
    starts ho (chart ho x) = chart ho (starts ho x) := by
  apply sub_eq_zero.mp
  apply ket_span ho (starts ho * chart ho - chart ho * starts ho)
  intro w hw
  rw [_root_.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, mask_sum, _root_.smul_apply,
    _root_.smul_apply, _root_.sum_apply, _root_.sum_apply, map_smul, map_sum, sub_eq_zero]
  apply congrArg ((1 / 4 : ℝ) • ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ht : Tail w
  · rw [tails_zero ho ht, map_zero, maskOp, prepend]
    exact tails_zero ho (mask_tail (mask_mem i) ht)
  obtain ⟨g, d, v, he, hg, hd, hv⟩ := split_head w [] hw ht
  rw [show w = _ from he, head_fixed ho hg hd hv, maskOp, prepend, ← List.append_assoc,
    dets, dets, ← List.map_append]
  exact head_fixed ho (inMaskPermGap_append (mask_mem i) hg) hd hv

def outside (p : WeightedInverse.Test) : PairMat := !![p.z⁻¹, 0; 0, 0]

private lemma outside_inv {b : ℝ} {p : WeightedInverse.Test} (hu : IsUnit (precision ho b p))
    (hz : p.z ≠ 0) {x : Space ho} (hx : chart ho x = 0) :
    Ring.inverse (precision ho b p) x = p.z⁻¹ • x := by
  have hx' : X ho * chart ho = X ho := chart_right ho (represents_poly 0 .edge)
  have hb : B ho b * chart ho = B ho b := chart_right ho (represents_poly b .marked₀)
  have he : precision ho b p (p.z⁻¹ • x) = x := by
    have hu : B ho b x = 0 := by rw [← hb, mul_apply_eq_comp, hx, map_zero]
    have hv : X ho x = 0 := by rw [← hx', mul_apply_eq_comp, hx, map_zero]
    simp [precision, facePrecision, hu, hv, smul_smul, hz]
  conv_lhs => arg 2; rw [← he]
  rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu, one_apply_eq_self]

private lemma inner_bound {b : ℝ} {p : WeightedInverse.Test}
    (hu : IsUnit (precision ho b p)) (hz : p.z ≠ 0) (ht : (p.M - outside p).PosSemidef)
    (hm : (p.M - vacuumMatrix ho b p).PosSemidef)
    (v : Double ho) (hv : ∀ i, starts ho (v i) = v i) :
    ⟪sourceRow (X ho) v, Ring.inverse (precision ho b p) (sourceRow (X ho) v)⟫ ≤
      ⟪v, matrixLift p.M v⟫ := by
  let w := diagAct (chart ho) v
  let t := v - w
  let R := Ring.inverse (precision ho b p)
  have hw (i) : chart ho (w i) = w i := (chart_projection ho).idem _
  have hst (i) : starts ho (w i) = w i := (starts_chart ho _).trans (congrArg _ (hv i))
  have ho' (i) : chart ho (t i) = 0 := by
    change chart ho (v i - w i) = 0
    rw [map_sub, hw, sub_eq_zero]
    rfl
  have orth (i j) : ⟪w i, t j⟫ = 0 := by
    rw [← hw i, chart_symm, ho', inner_zero_right]
  have hxt : X ho (t 1) = 0 := by
    have he : X ho * chart ho = X ho := chart_right ho (represents_poly 0 .edge)
    rw [← he, mul_apply_eq_comp, ho', map_zero]
  have hxs : ⟪X ho (w 1), t 0⟫ = 0 := by
    have he : chart ho * X ho = X ho := chart_left ho (represents_poly 0 .edge)
    rw [← he, mul_apply_eq_comp, chart_symm, ho', inner_zero_right]
  have hs : SymOp R := op_inverse_symm (precision_symm ho b p) (op_inverse_apply hu)
  have he : v = w + t := (add_sub_cancel _ _).symm
  have hu' : sourceRow (X ho) v = sourceRow (X ho) w + t 0 := by
    rw [he]
    simp [sourceRow, hxt, add_right_comm]
  have hcr : ⟪sourceRow (X ho) w, R (t 0)⟫ = 0 := by
    rw [show R (t 0) = _ from outside_inv ho hu hz (ho' 0), real_inner_smul_right, sourceRow,
      inner_add_left, orth, hxs, add_zero, mul_zero]
  have ht' : ⟪t 0, R (t 0)⟫ = ⟪t, matrixLift (outside p) t⟫ := by
    rw [show R (t 0) = _ from outside_inv ho hu hz (ho' 0)]
    simp [matrixLift, PiLp.inner_apply, Fin.sum_univ_two, outside]
  have hm' : ⟪v, matrixLift p.M v⟫ = ⟪w, matrixLift p.M w⟫ + ⟪t, matrixLift p.M t⟫ := by
    rw [he]
    have h (i j) : ⟪t i, w j⟫ = 0 := by rw [real_inner_comm, orth]
    simp [PiLp.inner_apply, matrixLift, Fin.sum_univ_two, smul_add, inner_add_left,
      inner_add_right, real_inner_smul_right, orth, h]
  change ⟪_, R _⟫ ≤ _
  rw [hu', map_add, inner_add_left, inner_add_right, inner_add_right, hcr,
    real_inner_comm (R (sourceRow (X ho) w)) (t 0), hs, hcr, ht', zero_add, add_zero, hm',
    show ⟪sourceRow (X ho) w, R (sourceRow (X ho) w)⟫ = _ from compression ho hu w hst hw]
  exact add_le_add (matrixLift_le hm w) (matrixLift_le ht t)

theorem face_of_vacuum {b : ℝ} {p : WeightedInverse.Test} (hp : p.M.PosDef)
    (hz : p.z ≠ 0) (ht : (p.M - outside p).PosSemidef) {c : ℝ} (hc : 0 < c)
    (ha : OpCoercive (precision ho b p) c) (hm : (p.M - vacuumMatrix ho b p).PosSemidef) :
    FaceTestBound ho b p :=
  first_projection_bound (starts_proj ho) hp (precision_symm ho b p)
    (ha.posOp hc.le) (op_inverse_apply (ha.isUnit hc)) (source_adjoint (X_symm ho))
    (fun _ => inner_bound ho (ha.isUnit hc) hz ht hm _ (fun _ => (starts_proj ho).idem _))

/-! ## A finite variational inequality

The variables are two real numbers and a finite real combination of paths.
All traces are computed by the centering rules. The inequality includes
positivity by taking both coefficients zero.
-/

def dual (L : OpenCombo) : OpenCombo := L.map fun t => (t.1, t.2.adj)

def pairing (L N : OpenCombo) : ℝ := evalLin modelTrace (comboMul (dual L) N)

def energy (b : ℝ) (p : WeightedInverse.Test) (L : OpenCombo) : ℝ :=
  p.z * pairing L L - pairing L (comboMul (mark b) L) -
    p.lam * pairing L (comboMul localXCombo L)

def gain (b : ℝ) (p : WeightedInverse.Test) (L : OpenCombo) (a d : ℝ) : ℝ :=
  4 * (a * pairing dPlusCombo L + d * pairing localXCombo L) - energy b p L

def budget (M : PairMat) (a d : ℝ) : ℝ :=
  a * (M 0 0 * a + M 0 1 * d) + d * (M 1 0 * a + M 1 1 * d)

def FiniteBound (b : ℝ) (p : WeightedInverse.Test) : Prop :=
  ∀ (L : OpenCombo) (a d : ℝ), gain b p L a d ≤ budget p.M a d

private lemma dual_op (L : OpenCombo) (x y : Space ho) :
    ⟪op ho L x, y⟫ = ⟪x, op ho (dual L) y⟫ := by
  have eq (r : ℝ) (w : OpenPath) (l : OpenCombo) :
      op ho ((r, w) :: l) = r • path ho w + op ho l := by
    rw [path, ← op_scale, ← op_append]
    simp [scaleCombo, single]
  induction L with
  | nil =>
    have he : elt [] = 0 := Subtype.ext (funext fun n =>
      evalCombo_nil (hq := card_zmod_mod_four _ (good n)))
    simp [dual, op, he]
  | cons t l ih =>
    change _ = ⟪x, op ho ((t.1, t.2.adj) :: dual l) y⟫
    rw [eq, eq, _root_.add_apply, _root_.add_apply, inner_add_left, inner_add_right,
      _root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right,
      ih, path_dual]

theorem pairing_eq (L N : OpenCombo) :
    pairing L N = ⟪op ho L (vacuum ho), op ho N (vacuum ho)⟫ := by
  rw [dual_op, ← mul_apply_eq_comp, pairing, ← vacuum_trace ho, op_mul]

private def probe (a d : ℝ) : Space ho := a • chartVac ho + d • X ho (chartVac ho)

private lemma gain_eq (b : ℝ) (p : WeightedInverse.Test) (L : OpenCombo) (a d : ℝ) :
    gain b p L a d = 2 * ⟪probe ho a d, op ho L (vacuum ho)⟫ -
      ⟪op ho L (vacuum ho), precision ho b p (op ho L (vacuum ho))⟫ := by
  have hx : X ho * chart ho = X ho := chart_right ho (represents_poly 0 .edge)
  have he : X ho (chartVac ho) = (2 : ℝ) • X ho (vacuum ho) := by
    rw [chartVac, map_smul, ← mul_apply_eq_comp, hx]
  rw [probe, he]
  simp only [gain, energy, pairing_eq ho, op_mul, mul_apply_eq_comp, chartVac,
    precision, facePrecision, chart, X, B, _root_.sub_apply, one_apply_eq_self,
    _root_.smul_apply, inner_add_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

private lemma extend_bound {b : ℝ} {p : WeightedInverse.Test} (h : FiniteBound b p)
    (a d : ℝ) (x : Space ho) :
    2 * ⟪probe ho a d, x⟫ - ⟪x, precision ho b p x⟫ ≤ budget p.M a d := by
  refine (dense ho).induction_on x (isClosed_le (by fun_prop) continuous_const) ?_
  intro y
  obtain ⟨L, rfl⟩ := all_words y
  have he := h L a d
  rw [gain_eq ho, vacuum, op_vec, mul_one] at he
  exact he

private lemma vac_psd {b : ℝ} {p : WeightedInverse.Test} (hu : IsUnit (precision ho b p))
    (hp : p.M.PosDef) (h : ∀ a d,
      ⟪probe ho a d, Ring.inverse (precision ho b p) (probe ho a d)⟫ ≤ budget p.M a d) :
    (p.M - vacuumMatrix ho b p).PosSemidef := by
  have hs : SymOp ⇑(Ring.inverse (precision ho b p)) :=
    op_inverse_symm (precision_symm ho b p) (op_inverse_apply hu)
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply hp.isHermitian.sub
    rw [isHermitian_iff_isSymm]
    ext i j
    have he (x y : Space ho) : ⟪x, Ring.inverse (precision ho b p) y⟫ =
        ⟪y, Ring.inverse (precision ho b p) x⟫ := (hs x y).symm.trans (real_inner_comm _ _)
    fin_cases i <;> fin_cases j
    · rfl
    · exact he (X ho (chartVac ho)) (chartVac ho)
    · exact he (chartVac ho) (X ho (chartVac ho))
    · rfl
  intro v
  have hh := h (v 0) (v 1)
  simp only [probe, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, budget] at hh
  simp [vacuumMatrix, moments, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  linarith only [hh]

private lemma weaken_outside {p : WeightedInverse.Test} (hz : 0 < p.z)
    (ht : (p.M - outside p).PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (p.M - outside {p with z := p.z + ε}).PosSemidef := by
  have hd : (outside p - outside {p with z := p.z + ε}).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · rw [isHermitian_iff_isSymm]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [outside]
    intro v
    have hc := sub_nonneg.mpr (one_div_le_one_div_of_le hz (le_add_of_nonneg_right hε.le))
    simp only [one_div] at hc
    simp [outside, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith only [mul_nonneg hc (sq_nonneg (v 0))]
  simpa only [sub_add_sub_cancel] using ht.add hd

/-- No strict gap in the inner precision is assumed. Regularize it at
positive epsilon and then take the limit in the quadratic form. -/
theorem face_of_finite {b : ℝ} {p : WeightedInverse.Test} (hp : p.M.PosDef) (hz : 0 < p.z)
    (ht : (p.M - outside p).PosSemidef) (h : FiniteBound b p) : FaceTestBound ho b p := by
  intro x
  dsimp only
  apply sub_nonpos.mp
  refine remove_error (b := ⟪x, x⟫) fun ε hε => ?_
  let q : WeightedInverse.Test := {p with z := p.z + ε}
  have he (y : Space ho) : ⟪y, precision ho b q y⟫ =
      ⟪y, precision ho b p y⟫ + ε * ⟪y, y⟫ := by
    simp only [q, precision, facePrecision, _root_.sub_apply, _root_.smul_apply,
      one_apply_eq_self, inner_sub_right, real_inner_smul_right]
    ring
  have hc : OpCoercive (precision ho b q) ε := by
    intro y
    rw [he]
    have hh := extend_bound ho h 0 0 y
    apply le_add_of_nonneg_left
    simpa [probe, budget] using hh
  have hu := hc.isUnit hε
  have hm : (q.M - vacuumMatrix ho b q).PosSemidef := by
    apply vac_psd ho hu hp
    intro a d
    let y := Ring.inverse (precision ho b q) (probe ho a d)
    have hj : precision ho b q y = probe ho a d := op_inverse_apply hu _
    have hk := he y
    rw [hj, real_inner_comm (probe ho a d) y] at hk
    change ⟪probe ho a d, y⟫ ≤ budget p.M a d
    linarith only [extend_bound ho h a d y, hk,
      mul_nonneg hε.le (show 0 ≤ ⟪y, y⟫ from real_inner_self_nonneg)]
  have hf := face_of_vacuum ho (p := q) hp (add_pos hz hε).ne'
    (weaken_outside hz ht hε) hε hc hm x
  apply sub_le_iff_le_add'.mpr
  exact hf.trans_eq (he x)

private lemma outside_ok (p : WeightedInverse.Test) (e : p.M 1 0 = p.M 0 1)
    (ha : 0 < p.M 0 0 - p.z⁻¹)
    (hd : 0 < (p.M 0 0 - p.z⁻¹) * p.M 1 1 - p.M 0 1 ^ 2) :
    (p.M - outside p).PosSemidef := by
  have he : p.M - outside p =
      !![p.M 0 0 - p.z⁻¹, p.M 0 1; p.M 0 1, p.M 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [outside, e]
  rw [he]
  exact (WeightedInverse.pair_pos ha hd).posSemidef

theorem weighted_of_finite (h : FiniteBound WeightedTree.b' WeightedInverse.weighted) :
    FaceTestBound ho WeightedTree.b' WeightedInverse.weighted := by
  refine face_of_finite ho weighted_moment_posDef (by norm_num [WeightedInverse.weighted])
    (outside_ok _ rfl ?_ ?_) h <;>
    norm_num [WeightedInverse.weighted, WeightedInverse.moment, VertexFiber.gam, VertexFiber.eta,
      VertexFiber.m0, VertexFiber.m1, VertexFiber.m2]

theorem semiweight_of_finite (h : FiniteBound Degree8.b' semiweight) :
    FaceTestBound ho Degree8.b' semiweight := by
  refine face_of_finite ho semiweight_moment_posDef (by norm_num [semiweight, Degree8.z'])
    (outside_ok _ rfl ?_ ?_) h <;>
    norm_num [semiweight, WeightedInverse.moment, Degree8.z', Degree8.gam, Degree8.eta,
      Degree8.m0, Degree8.m1, Degree8.m2]

/-! ## The two certified tree forms -/

open Realization (Xlift productVacuum cubicLaw)

def treeValue {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (R : Realization.H μ →L[ℝ] Realization.H μ) (a d : ℝ) :=
  let Ω := productVacuum μ
  let u := a • Ω + d • Xlift μ Ω
  ⟪u, R u⟫

set_option maxRecDepth 4096 in
private lemma tree_budget {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : Realization.H μ →L[ℝ] Realization.H μ} {M : PairMat}
    (h : ∀ v : Column 2 (Realization.H μ), let w := diagAct (Realization.P₁ μ) v
      ⟪sourceRow (Xlift μ) w, R (sourceRow (Xlift μ) w)⟫ ≤ ⟪w, matrixLift M w⟫)
    (a d : ℝ) : treeValue R a d ≤ budget M a d := by
  let v : Column 2 (Realization.H μ) :=
    WithLp.toLp 2 ![a • productVacuum μ, d • productVacuum μ]
  have hv : diagAct (Realization.P₁ μ) v = v := by
    ext i
    fin_cases i <;> simp [v, diagAct, (Realization.productVacuum_fixed μ).1]
  have he : ⟪v, matrixLift M v⟫ = budget M a d := by
    have hf : ‖productVacuum μ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, Realization.productVacuum_unit]
    simp [v, PiLp.inner_apply, matrixLift, budget, Fin.sum_univ_two, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hf]
    ring
  have hh := h v
  dsimp only at hh
  rw [hv, he] at hh
  simpa only [sourceRow, treeValue, v, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_smul] using hh

theorem weighted_tree_budget (a d : ℝ) :
    treeValue Realization.weightedInv a d ≤ budget WeightedInverse.weighted.M a d :=
  tree_budget Realization.weighted_hinner_unconditional a d

theorem semiweight_tree_budget (a d : ℝ) :
    treeValue Realization.semiweightInv a d ≤ budget semiweight.M a d :=
  tree_budget Realization.semiweight_hinner_unconditional a d

include ho in
theorem row9_of_tree
    (h : ∀ L a d, gain WeightedTree.b' WeightedInverse.weighted L a d ≤
      treeValue Realization.weightedInv a d) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  row9_of_inner ho (weighted_of_finite ho fun L a d =>
    (h L a d).trans (weighted_tree_budget a d))

/-- The remaining two stronger sign comparisons use the actual auxiliary edges. -/
theorem joint_iff_of_finite
    (hw : FiniteBound WeightedTree.b' WeightedInverse.weighted)
    (hs : FiniteBound Degree8.b' semiweight) :
    (∃ b, jointEdge ho b = 0) ↔ Row7Comparison ∧ Row10Comparison := by
  rw [comparisons_iff]
  refine ⟨fun h => ⟨h.1, h.2.2.2.1⟩, fun h => ?_⟩
  have h9 := weighted_of_finite ho hw
  have h11 := semiweight_of_finite ho hs
  exact ⟨h.1, row8Comparison_of_inner ho h9, row9Comparison_of_pair ho h9, h.2,
    row11Comparison_of_pair ho h11, row12Comparison_of_row11_inner ho h11⟩

/-! ## Frozen statements

The last inequality also implies the first five by monotonicity.
For the direct proofs Rows 8 and 9 use the weighted test. Rows 7 and 10
use the scalar sign comparisons from the semicircle test.
-/

abbrev Bounds : Prop :=
  paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) ∧
  paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
  paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) ∧
  paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) ∧
  paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) ∧
  paleyCliqueConst < ((5 / 8 : ℝ) : EReal)

include ho in
theorem direct_bounds (hw : FiniteBound WeightedTree.b' WeightedInverse.weighted)
    (hs : FiniteBound Degree8.b' semiweight) : Bounds := by
  have h9 := weighted_of_finite ho hw
  have h11 := semiweight_of_finite ho hs
  exact ⟨row7_of_scalar ho (row7_scalar_of_inner ho h11),
    row8 ho (row8Comparison_of_inner ho h9), row9_of_inner ho h9,
    row10_of_scalar ho (row10_scalar_of_inner ho h11),
    row11 ho (row11Comparison_of_pair ho h11), row12_of_row11_inner ho h11⟩

include ho in
theorem bounds_of_finite (h : FiniteBound Degree8.b' semiweight) : Bounds := by
  have he := row12_of_row11_inner ho (semiweight_of_finite ho h)
  exact ⟨he.trans (EReal.coe_lt_coe_iff.mpr (by norm_num)),
    he.trans (EReal.coe_lt_coe_iff.mpr (by norm_num)),
    he.trans (EReal.coe_lt_coe_iff.mpr (by norm_num)),
    he.trans (EReal.coe_lt_coe_iff.mpr (by norm_num)),
    he.trans (EReal.coe_lt_coe_iff.mpr (by norm_num)), he⟩

include ho in
theorem bounds_of_tree (h : ∀ L a d, gain Degree8.b' semiweight L a d ≤
    treeValue Realization.semiweightInv a d) : Bounds :=
  bounds_of_finite ho fun L a d => (h L a d).trans (semiweight_tree_budget a d)

/-! ## Reduction to powers of one letter

Test the precision on the two sources, the ambient vacuum and their
successive images under the precision. The ambient vacuum allows
positivity to pass to the full space by the tracial norm estimate.
-/

def pencilWord (b : ℝ) (p : WeightedInverse.Test) : OpenCombo :=
  scaleCombo p.z (single []) ++ scaleCombo (-1) (mark b) ++ scaleCombo (-p.lam) localXCombo

inductive Trial (b : ℝ) (p : WeightedInverse.Test) : OpenCombo → Prop
  | unit : Trial b p (single [])
  | chart : Trial b p dPlusCombo
  | edge : Trial b p localXCombo
  | add {L N} : Trial b p L → Trial b p N → Trial b p (L ++ N)
  | scale (r : ℝ) {L} : Trial b p L → Trial b p (scaleCombo r L)
  | step {L} : Trial b p L → Trial b p (comboMul (pencilWord b p) L)

private lemma pencil_eq (b : ℝ) (p : WeightedInverse.Test) :
    op ho (pencilWord b p) = precision ho b p := by
  have he : op ho (single []) = 1 := path_id ho
  rw [pencilWord, op_append, op_append, op_scale, op_scale, op_scale, he, neg_one_smul,
    neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]
  rfl

private def cyclic (b : ℝ) (p : WeightedInverse.Test) : Submodule ℝ (Space ho) where
  carrier := {x | ∃ L, Trial b p L ∧ op ho L (vacuum ho) = x}
  zero_mem' := ⟨_, .scale 0 .unit, by rw [op_scale, zero_smul, _root_.zero_apply]⟩
  add_mem' := by
    rintro _ _ ⟨L, hl, rfl⟩ ⟨N, hn, rfl⟩
    exact ⟨_, hl.add hn, by rw [op_append, _root_.add_apply]⟩
  smul_mem' := by
    rintro r _ ⟨L, hl, rfl⟩
    exact ⟨_, hl.scale r, by rw [op_scale, _root_.smul_apply]⟩

private lemma cyclic_invariant (b : ℝ) (p : WeightedInverse.Test)
    (x : Space ho) (hx : x ∈ cyclic ho b p) : precision ho b p x ∈ cyclic ho b p := by
  obtain ⟨L, hl, rfl⟩ := hx
  exact ⟨_, hl.step, by rw [op_mul, pencil_eq, mul_apply_eq_comp]⟩

private lemma probe_mem (b : ℝ) (p : WeightedInverse.Test) (a d : ℝ) :
    probe ho a d ∈ cyclic ho b p := by
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ a (Submodule.smul_mem _ (2 : ℝ) ⟨_, .chart, rfl⟩)
  · have he : X ho * chart ho = X ho := chart_right ho (represents_poly 0 .edge)
    rw [chartVac, map_smul, ← mul_apply_eq_comp, he]
    exact Submodule.smul_mem _ d (Submodule.smul_mem _ (2 : ℝ) ⟨_, .edge, rfl⟩)

private lemma tracial_norm {T : Op ho} {r : ℝ} {K : Submodule ℝ (Space ho)}
    (hr : 0 < r) (hs : SymOp T) (hp : PosOp T) (hT : ∃ L, T = op ho L)
    (hv : vacuum ho ∈ K) (hi : ∀ x ∈ K, T x ∈ K)
    (hu : ∀ x ∈ K, ⟪x, T x⟫ ≤ r * ⟪x, x⟫) (x : Space ho) :
    ‖T x‖ ≤ r * ‖x‖ := by
  have hn (y : Space ho) (hy : y ∈ K) : ‖T y‖ ≤ r * ‖y‖ := by
    have h := hp (T y - r • y)
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, ← hs y (T y)] at h
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    apply le_of_mul_le_mul_left _ hr
    linarith only [h, hu (T y) (hi y hy), mul_le_mul_of_nonneg_left (hu y hy) (sq_nonneg r)]
  have hv' (n : ℕ) : (T ^ n) (vacuum ho) ∈ K ∧
      ‖(T ^ n) (vacuum ho)‖ ≤ r ^ n * ‖vacuum ho‖ := by
    induction n with
    | zero => simp [hv]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact ⟨hi _ ih.1, (hn _ ih.1).trans (mul_le_mul_of_nonneg_left ih.2 hr.le)⟩
  refine (dense ho).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a
  obtain ⟨c, hc⟩ := uniform (rev a)
  refine eventual_bound ho hs hr.le _ (c * ‖vacuum ho‖) (Eventually.of_forall fun n => ?_)
  obtain ⟨L, rfl⟩ := hT
  have hw (z : words) : (op ho L ^ n) (vec ho z) = vec ho (elt L ^ n * z) := by
    rw [op, ← map_pow]
    exact act_vec ho _ _
  have hh := (hv' n).2
  rw [vacuum, hw, mul_one] at hh
  have heq (z : words) : rev (z * a) = rev a * rev z := by
    apply Subtype.ext
    funext i
    exact transpose_mul _ _
  rw [hw, ← rev_norm, heq, mul_assoc, mul_comm ‖vacuum ho‖]
  refine (Rows7To12ModelComparisonsPush.mul_le ho _ _ hc).trans ?_
  rw [rev_norm]
  exact mul_le_mul_of_nonneg_left hh (hc 0).1

private lemma cyclic_pos {b : ℝ} {p : WeightedInverse.Test}
    (h : ∀ x ∈ cyclic ho b p, 0 ≤ ⟪x, precision ho b p x⟫) : PosOp (precision ho b p) := by
  let A := precision ho b p
  let r := ‖A‖ + 1
  let T : Op ho := r • 1 - A
  have hr : 0 < r := by unfold r; positivity
  have ht (x : Space ho) : ⟪x, T x⟫ = r * ⟪x, x⟫ - ⟪x, A x⟫ := by
    unfold T
    rw [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
      inner_sub_right, real_inner_smul_right]
  have hs : SymOp T := by
    intro x y
    simp only [T, A, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      precision_symm ho b p _ _]
  have hp : PosOp T := by
    intro x
    rw [ht, sub_nonneg, real_inner_self_eq_norm_sq]
    have he := (real_inner_le_norm x (A x)).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x))
    unfold r
    linarith only [he, sq_nonneg ‖x‖]
  have he : ∃ L, T = op ho L := by
    refine ⟨scaleCombo r (single []) ++ scaleCombo (-1) (pencilWord b p), ?_⟩
    rw [op_append, op_scale, op_scale, pencil_eq, show op ho (single []) = 1 from path_id ho,
      neg_one_smul, ← sub_eq_add_neg]
  have hv : vacuum ho ∈ cyclic ho b p :=
    ⟨_, .unit, by rw [show op ho (single []) = 1 from path_id ho, one_apply_eq_self]⟩
  have hi (x) (hx : x ∈ cyclic ho b p) : T x ∈ cyclic ho b p :=
    Submodule.sub_mem _ (Submodule.smul_mem _ r hx) (cyclic_invariant ho b p _ hx)
  have hu (x) (hx : x ∈ cyclic ho b p) : ⟪x, T x⟫ ≤ r * ⟪x, x⟫ := by
    rw [ht]
    exact sub_le_self _ (h x hx)
  intro x
  have hx := (real_inner_le_norm x (T x)).trans (mul_le_mul_of_nonneg_left
    (tracial_norm ho hr hs hp he hv hi hu x) (norm_nonneg x))
  rw [ht, real_inner_self_eq_norm_sq] at hx
  change 0 ≤ ⟪x, A x⟫
  linarith only [hx]

include ho in
/-- Positivity and both source bounds only need to hold on the indicated
polynomials. This statement uses the tracial representation in the forward
direction from the smaller set of tests to the full one. -/
theorem finite_iff_trials (b : ℝ) (p : WeightedInverse.Test) :
    FiniteBound b p ↔ ∀ L, Trial b p L → ∀ a d, gain b p L a d ≤ budget p.M a d := by
  refine ⟨fun h L _ => h L, fun h L a d => ?_⟩
  let A := precision ho b p
  let S := cyclic ho b p
  let K := S.topologicalClosure
  let x := op ho L (vacuum ho)
  let u := probe ho a d
  have hh (y : Space ho) (hy : y ∈ S) (s t : ℝ) :
      2 * ⟪probe ho s t, y⟫ - ⟪y, A y⟫ ≤ budget p.M s t := by
    obtain ⟨N, hn, rfl⟩ := hy
    have hh := h N hn s t
    rw [gain_eq ho] at hh
    exact hh
  have hp : PosOp A := cyclic_pos ho fun y hy => by
    simpa [probe, budget] using hh y hy 0 0
  have ha : Set.MapsTo A (S : Set (Space ho)) S := fun y hy => cyclic_invariant ho b p y hy
  have hk : Set.MapsTo A (K : Set (Space ho)) K := ha.closure A.continuous
  have he (y : Space ho) (hy : y ∈ K) :
      2 * ⟪u, y⟫ - ⟪y, A y⟫ ≤ budget p.M a d :=
    closure_minimal (t := {v | 2 * ⟪u, v⟫ - ⟪v, A v⟫ ≤ budget p.M a d})
      (fun v hv => hh v hv a d) (isClosed_le (by fun_prop) continuous_const) hy
  let _ : CompleteSpace K := S.isClosed_topologicalClosure.completeSpace_coe
  let y := K.starProjection x
  have hy : y ∈ K := K.starProjection_apply_mem x
  have hz (w : Space ho) (hw : w ∈ K) : ⟪x - y, w⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ hw
  have h1 := hz u (S.le_topologicalClosure (probe_mem ho b p a d))
  have h2 := hz (A y) (hk hy)
  have h3 := hp (x - y)
  rw [inner_sub_left, real_inner_comm u x, real_inner_comm u y] at h1
  rw [inner_sub_left] at h2
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    ← precision_symm ho b p y x, real_inner_comm x (A y)] at h3
  rw [gain_eq ho]
  change 2 * ⟪u, x⟫ - ⟪x, A x⟫ ≤ budget p.M a d
  linarith only [he y hy, h1, h2, h3]

include ho in
theorem bounds_of_trials
    (h : ∀ L, Trial Degree8.b' semiweight L → ∀ a d,
      gain Degree8.b' semiweight L a d ≤ budget semiweight.M a d) : Bounds :=
  bounds_of_finite ho ((finite_iff_trials ho _ _).mpr h)

include ho in
theorem bounds_of_tree_trials
    (h : ∀ L, Trial Degree8.b' semiweight L → ∀ a d,
      gain Degree8.b' semiweight L a d ≤ treeValue Realization.semiweightInv a d) : Bounds :=
  bounds_of_trials ho fun L hl a d => (h L hl a d).trans (semiweight_tree_budget a d)

/-! ## Eliminate both source coefficients -/

private lemma optimize {M : PairMat} (hm : M.PosDef) (x y E : ℝ) :
    (∀ a d, 4 * (a * x + d * y) - E ≤ budget M a d) ↔
      4 * budget M⁻¹ x y ≤ E := by
  let v : Fin 2 → ℝ := ![x, y]
  let w := M⁻¹ *ᵥ v
  have hw : M *ᵥ w = v := by
    rw [show w = M⁻¹ *ᵥ v from rfl, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp hm.isUnit), one_mulVec]
  have hs : M 1 0 = M 0 1 := by
    simpa using congrArg (fun N => N 0 1) hm.isHermitian.eq
  have he : budget M⁻¹ x y = x * w 0 + y * w 1 := by
    simp [w, v, mulVec, dotProduct, budget, Fin.sum_univ_two]
  have hx : M 0 0 * w 0 + M 0 1 * w 1 = x := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two, v] using congrFun hw 0
  have hy : M 1 0 * w 0 + M 1 1 * w 1 = y := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two, v] using congrFun hw 1
  have hid (a d : ℝ) :
      budget M a d - (4 * (a * x + d * y) - E) =
        budget M (a - 2 * w 0) (d - 2 * w 1) + (E - 4 * budget M⁻¹ x y) := by
    rw [he, ← hx, ← hy]
    simp only [budget, hs]
    ring
  constructor
  · intro h
    have ht := sub_nonneg.mpr (h (2 * w 0) (2 * w 1))
    rw [hid, sub_self, sub_self, show budget M 0 0 = 0 by simp [budget], zero_add] at ht
    exact sub_nonneg.mp ht
  · intro h a d
    have hn (r s : ℝ) : 0 ≤ budget M r s := by
      simpa [budget, mulVec, dotProduct, Fin.sum_univ_two] using
        hm.posSemidef.dotProduct_mulVec_nonneg ![r, s]
    rw [← sub_nonneg, hid]
    exact add_nonneg (hn _ _) (sub_nonneg.mpr h)

/-- A scalar inequality in the trace of finite words, independent of the
Hilbert space and of the choice of a cancellation proof. -/
def MomentBound (b : ℝ) (p : WeightedInverse.Test) : Prop :=
  ∀ L, Trial b p L →
    4 * budget p.M⁻¹ (pairing dPlusCombo L) (pairing localXCombo L) ≤ energy b p L

include ho in
theorem finite_iff_moment (b : ℝ) (p : WeightedInverse.Test) (hp : p.M.PosDef) :
    FiniteBound b p ↔ MomentBound b p := by
  rw [finite_iff_trials ho]
  exact forall_congr' fun _ => forall_congr' fun _ => optimize hp _ _ _

include ho in
theorem row9_of_moment (h : MomentBound WeightedTree.b' WeightedInverse.weighted) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  row9_of_inner ho (weighted_of_finite ho
    ((finite_iff_moment ho _ _ weighted_moment_posDef).mpr h))

include ho in
theorem bounds_of_moment (h : MomentBound Degree8.b' semiweight) : Bounds :=
  bounds_of_finite ho ((finite_iff_moment ho _ _ semiweight_moment_posDef).mpr h)

end Paley.FreeProb.Rows7To12UnconditionalComparisonPush

end
