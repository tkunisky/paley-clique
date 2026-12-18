/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows9And11And12HigherMomentTail
public import Paley.FreeProb.Rows9And11FiniteFieldSpectralMomentBridge
public import Paley.Arithmetic.Row5CycleWitnessAndBalancedCovClosure
public import Paley.Tree.OuterFiberGramCert
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
# Centering mixed torus words for the six clique bounds

A deterministic gap can be retained for one kind of insertion and rejected for
the other. We therefore work before compression to the sine corner. Each fusion
preserves the sum of representation dimensions. Only the remaining open words
require cancellation. Single nonconstant Mellin insertions are already
admissible, so no separate marginal hypothesis is needed.

`path_bound` controls the error for a word. The passage to polynomials in
`moment_comparison` gives one exponential base for all positive orders.
`openComboShiftMoments_of_openWord` preserves the original sign lift budgets.
For continuous weights the polynomial majorant is fixed before taking powers.

The remaining hypotheses compare the scalar trace with a spectral edge.
The tree certificates bound auxiliary operators. Identifying or dominating
the mixed moments by those operators is still required. In particular,
`FormComparison` isolates a sufficient comparison on the vectors generated
by powers, and `TwoCopyData` specifies the compression identities for Row 12.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Rows7To12FromOpenWordCascadePush

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 Row5PureCovariantMarginalClosure
open Row5MellinCommutationCollapsePush Row5CycleWitnessAndBalancedCovClosure
open Row5PunctureAndRuleCombinatorics Row5DetRuleAndCenterComplete
open Row5RuleAndCenterClosing Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering NonRetainedDetSheafPush TwistedNonRetainedClosing
open Finset Polynomial.Chebyshev

private abbrev ds (g : List DetLetter) := g.map OpenLetter.det
abbrev weight := openPathNormBound

def cost : OpenLetter → ℕ
  | .det _ => 1
  | .ordinary d => d - 1 + 9
  | .mellin a b => a + b + 9

def size (w : OpenPath) := (w.map cost).sum

private theorem size_add (x y : OpenPath) : size (x ++ y) = size x + size y := by
  simp [size]

private theorem size_cons (s : OpenLetter) (x : OpenPath) :
    size (s :: x) = cost s + size x := rfl

private theorem size_ds (g : List DetLetter) : size (ds g) = g.length := by
  induction g <;> simp_all [ds, cost, size, Nat.add_comm]

private theorem size_bound (w : OpenPath) : wordComplexity w ≤ size w := by
  induction w with
  | nil => exact le_rfl
  | cons s w ih =>
    refine Nat.add_le_add ?_ ih
    cases s <;> simp only [OpenLetter.complexity, cost] <;> (try split_ifs) <;> omega

private theorem wt_add (x y : OpenPath) : weight (x ++ y) = weight x * weight y := by
  simp [weight, openPathNormBound]

private theorem wt_ds (g : List DetLetter) : weight (ds g) = 1 :=
  openPathNormBound_map_det g

private theorem wt_cons (s : OpenLetter) (x : OpenPath) :
    weight (s :: x) = openLetterNormBound s * weight x := rfl

private theorem wt_one (x : OpenPath) : 1 ≤ weight x := by
  induction x with
  | nil => exact le_rfl
  | cons s x ih =>
    apply one_le_mul_of_one_le_of_one_le _ ih
    cases s with
    | mellin => exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)
    | _ => simp [openLetterNormBound]

private def dim (p : Pair) : ℝ := (p.1 + 1 : ℝ) * (p.2 + 1 : ℝ)

private theorem sum_dim (a b : ℕ) :
    ∑ i ∈ range (min a b + 1), (((a + b - 2 * i : ℕ) : ℝ) + 1) =
      (a + 1 : ℝ) * (b + 1 : ℝ) := by
  have h := congrArg (Polynomial.eval (1 : ℝ)) (chebyshevU_mul_eq_sum a b)
  simpa [Polynomial.eval_finsetSum] using h.symm

private theorem sum_pair (p r : Pair) {A : Type} [AddCommMonoid A] (f : Pair → A) :
    ∑ s ∈ degrees p r, f s =
      ∑ i ∈ range (min p.1 r.1 + 1), ∑ j ∈ range (min p.2 r.2 + 1),
        f (p.1 + r.1 - 2 * i, p.2 + r.2 - 2 * j) := by
  classical
  rw [degrees, List.sum_toFinset f (couple_nodup p r)]
  have flat {α : Type} (l : List α) (g : α → List Pair) :
      ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
    induction l <;> simp_all
  have ran (n : ℕ) (h : ℕ → A) : ((List.range n).map h).sum = ∑ i ∈ range n, h i := by
    induction n <;> simp_all [List.range_succ, sum_range_succ]
  simp only [couple, flat, ran, List.map_map, Function.comp_def]

private theorem conserve (p r : Pair) : ∑ s ∈ degrees p r, dim s = dim p * dim r := by
  rw [sum_pair]
  simp only [dim, ← mul_sum, sum_dim, ← sum_mul]
  ring

private theorem degree_le {p r s : Pair} (h : s ∈ degrees p r) :
    s.1 ≤ p.1 + r.1 ∧ s.2 ≤ p.2 + r.2 := by
  simp only [degrees, List.mem_toFinset, couple, List.mem_flatMap, List.mem_map] at h
  obtain ⟨i, _, j, _, rfl⟩ := h
  exact ⟨Nat.sub_le .., Nat.sub_le ..⟩

section Transport

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1)

local notation "E" => evalOpenPath F hq
local notation "O" => ordinaryOp F
local notation "R" => permTorusMat F

include hq

private theorem invert (z : Fˣ) :
    torusVertexV F z⁻¹ = (quadraticChar F (z : F) : ℝ) * torusVertexV F z := by
  rw [AppendixASheaf.torusVertexV_eq_legendreV hq,
    AppendixASheaf.torusVertexV_eq_legendreV hq, LegendreSymPower.legendreV,
    LegendreSymPower.legendreV, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight₀ z.val z.ne_zero) _ _ fun t => ?_
  simp only [Equiv.mulRight₀_apply, Units.val_inv_eq_inv_val]
  have he : t * z.val * (t * z.val - 1) * (t * z.val - z.val) =
      z.val ^ 2 * z.val * (t * (t - 1) * (t - z.val⁻¹)) := by field_simp
  rw [he, map_mul _ (z.val ^ 2 * z.val), map_mul _ (z.val ^ 2),
    quadraticChar_sq_one' z.ne_zero, one_mul, ← Int.cast_mul, ← mul_assoc,
    ← map_mul, ← sq, quadraticChar_sq_one' z.ne_zero, one_mul]

private theorem twist (n : ℕ) (x : Fˣ) :
    (U ℝ n).eval (torusVertexV F x⁻¹ / 2) =
      (U ℝ n).eval (torusVertexV F x / 2) * maskVal F (decide (Odd n)) false x := by
  rw [invert hq, mul_div_assoc, maskVal]
  have e : (quadraticChar F (x : F) : ℝ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one x.ne_zero
  rcases sq_eq_one_iff.mp e with he | he
  · rw [he]; simp
  · rw [he, neg_one_mul, U_eval_neg, Int.cast_negOnePow_natCast]
    rcases Nat.even_or_odd n with hn | hn
    · simp [hn.neg_one_pow, Nat.not_odd_iff_even.mpr hn]
    · simp [hn.neg_one_pow, hn]

private theorem inv_slide (n : ℕ) :
    R permJ * O (n + 1) =
      O (n + 1) * (maskMat F (decide (Odd n)) false * R permJ) := by
  ext x y
  rw [permJ_mul_apply, ordinaryOp, Matrix.diagonal_mul, maskMat, Matrix.diagonal_mul,
    permTorusMat_permJ_apply, Matrix.diagonal_apply, Nat.add_sub_cancel, twist hq]
  simp only [inv_eq_iff_eq_inv]
  split <;> simp

private theorem sub_slide (n : ℕ) : R permR * O n = O n * R permR := by
  ext x y
  rw [ordinaryOp, Matrix.mul_diagonal, Matrix.diagonal_mul, permTorusMat_permR_apply]
  split_ifs with h
  · rw [AppendixASheaf.torusVertexV_eq_legendreV hq,
      AppendixASheaf.torusVertexV_eq_legendreV hq, h, AppendixAS3.legendreV_one_sub hq,
      one_mul, mul_one]
  · simp

end Transport

private def Slide (π : Equiv.Perm (Fin 3)) (n l : ℕ) (c : ℝ) : Prop :=
  ∃ g : List DetLetter, g.length ≤ l ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      Near (permTorusMat F π * ordinaryOp F (n + 1))
        (ordinaryOp F (n + 1) * evalOpenPath F hq (ds g)) (c * (n + 1 : ℝ))

private theorem norm_ds {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (g : List DetLetter) :
    Quartet.matOpNormLe (evalOpenPath F hq (ds g)) 1 := by
  simpa only [← show weight (ds g) = 1 from wt_ds g] using
    matOpNormLe_evalOpenPath_uncond hq (ds g)

private theorem slide_mul {π σ : Equiv.Perm (Fin 3)} {n l m : ℕ} {c d : ℝ}
    (hπ : Slide π n l c) (hσ : Slide σ n m d) : Slide (π * σ) n (l + m) (2 + d + c) := by
  obtain ⟨g, hg, h⟩ := hπ
  obtain ⟨f, hf, k⟩ := hσ
  refine ⟨g ++ f, by simp only [List.length_append]; omega, fun F _ _ _ hq => ?_⟩
  have e : Near (permTorusMat F (π * σ)) (permTorusMat F π * permTorusMat F σ) 2 := by
    rw [Near, permTorusMat_mul_permTorusMat, sub_sub_cancel]
    exact remBound_permRem π σ
  have ho : Quartet.matOpNormLe (ordinaryOp F (n + 1)) (n + 1 : ℝ) := by
    simpa using matOpNormLe_ordinaryOp (AppendixAL2.abs_torusVertexV_le_two hq) (n + 1)
  have ha := (k F hq).mul_left_one (matOpNormLe_permTorusMat F π)
  have hb := (h F hq).mul_right_one (norm_ds hq f)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at ha
  rw [ds, List.map_append, evalOpenPath_append, ← Matrix.mul_assoc,
    add_mul, add_mul]
  exact ((e.mul_right ho).trans ha).trans hb

private theorem perm_slide (π : Equiv.Perm (Fin 3)) (n : ℕ) : Slide π n 6 4 := by
  have j : Slide permJ n 2 0 := by
    refine ⟨[.mask (decide (Odd n)) false, .perm permJ], le_rfl, fun F _ _ _ hq => ?_⟩
    simp only [ds, List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
      Matrix.mul_one, zero_mul]
    exact Near.of_eq (inv_slide hq n)
  have r : Slide permR n 2 0 := by
    refine ⟨[.perm permR], by decide, fun F _ _ _ hq => ?_⟩
    simp only [ds, List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
      Matrix.mul_one, zero_mul]
    exact Near.of_eq (sub_slide hq _)
  have one : Slide 1 n 2 0 := by
    refine ⟨[], by decide, fun F _ _ _ hq => ?_⟩
    simp only [ds, List.map_nil, evalOpenPath_nil, permTorusMat_one, Matrix.one_mul,
      Matrix.mul_one, zero_mul]
    exact Near.of_eq rfl
  have make {σ} (h : Slide σ n (2 + 2 + 2) (2 + 0 + (2 + 0 + 0))) : Slide σ n 6 4 := by
    norm_num at h
    exact h
  rcases perm_fin_three_cases π with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using make (slide_mul (slide_mul one one) one)
  · simpa using make (slide_mul (slide_mul j one) one)
  · simpa using make (slide_mul (slide_mul r one) one)
  · simpa using make (slide_mul (slide_mul j r) one)
  · simpa using make (slide_mul (slide_mul r j) one)
  · exact make (slide_mul (slide_mul j r) j)

private def debt (g : List DetLetter) : ℝ := 44 * g.length ^ 2 + 4

private theorem slide_ord (g : List DetLetter) (hg : inMaskPermGap g) (n : ℕ) :
    ∃ f : List DetLetter, f.length ≤ g.length + 7 ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
        Near (evalOpenPath F hq (ds g) * ordinaryOp F (n + 1))
          (ordinaryOp F (n + 1) * evalOpenPath F hq (ds f)) (debt g * (n + 1 : ℝ)) := by
  let m := fin4ToMask (detNormalForm g).mask
  obtain ⟨f, hf, he⟩ := perm_slide (detNormalForm g).perm n
  refine ⟨.mask m.1 m.2 :: f, by simp only [List.length_cons]; omega, fun F _ _ _ hq => ?_⟩
  have ho : Quartet.matOpNormLe (ordinaryOp F (n + 1)) (n + 1 : ℝ) := by
    simpa using matOpNormLe_ordinaryOp (AppendixAL2.abs_torusVertexV_le_two hq) (n + 1)
  have h := (near_evalDetPath_nfMat hq g).mul_right ho
  unfold inMaskPermGap at hg
  rw [nfMat, hg, confWordMat, Matrix.one_mul, Matrix.mul_assoc] at h
  have k := h.trans ((he F hq).mul_left_one (matOpNormLe_maskOf _))
  have hm : maskOf F (detNormalForm g).mask * ordinaryOp F (n + 1) =
      ordinaryOp F (n + 1) * maskOf F (detNormalForm g).mask := by
    simp [maskOf, maskMat, ordinaryOp, Matrix.diagonal_mul_diagonal, mul_comm]
  rw [← Matrix.mul_assoc, hm, Matrix.mul_assoc] at k
  refine k.mono ?_
  unfold debt
  nlinarith [show 0 ≤ (g.length : ℝ) ^ 2 * (n + 1 : ℝ) by positivity]

private abbrev mel {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (p : Pair) := mellinOp F hq p.1 p.2

private def Acts (A : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Matrix Fˣ Fˣ ℝ) : Prop :=
  ∀ p : Pair, ∃ r : Pair, (r = p ∨ r = p.swap) ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      A F * mel hq p = mel hq r * A F

private theorem acts_mul {A B : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Matrix Fˣ Fˣ ℝ} (ha : Acts A) (hb : Acts B) : Acts (fun F => A F * B F) := by
  intro p
  obtain ⟨r, hr, h⟩ := hb p
  obtain ⟨s, hs, k⟩ := ha r
  refine ⟨s, ?_, fun F _ _ _ hq => ?_⟩
  · rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> simp
  · rw [Matrix.mul_assoc, h F hq, ← Matrix.mul_assoc, k F hq, Matrix.mul_assoc]

private theorem acts_mask {a : Fin 4} (ha : a = 0 ∨ a = 2) : Acts (fun F => maskOf F a) := by
  intro p
  rcases ha with rfl | rfl
  · exact ⟨p, .inl rfl, fun F _ _ _ _ => by
      simp only [maskOf_zero, Matrix.mul_one, Matrix.one_mul]⟩
  · exact ⟨p.swap, .inr rfl, fun F _ _ _ hq => mask_d0_mul_mellinMat hq _ _⟩

private theorem acts_conf {w : List (Fin 4)}
    (h : ∀ a ∈ w, StabilizerStripping.letterSign a 1 = 0) :
    Acts (fun F => confWordMat F w) := by
  induction w with
  | nil =>
    exact fun p => ⟨p, .inl rfl, fun F _ _ _ _ => by
      simp only [confWordMat, Matrix.mul_one, Matrix.one_mul]⟩
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := List.forall_mem_cons.mp h
    have hm := acts_mask (a := a) (by revert ha; fin_cases a <;> decide)
    have hu : Acts confTorusOp :=
      fun p => ⟨p.swap, .inr rfl, fun _ _ _ _ hq => conf_mul_mellinOp hq _ _⟩
    exact acts_mul (acts_mul (acts_mul hm hu) hm) (ih hw)

private theorem acts_nf {g : List DetLetter} (h : inPairStabGap g) :
    Acts (fun F => nfMat F (detNormalForm g)) := by
  obtain ⟨hp, hm, hw⟩ := h
  rw [stripStabilizer_eq_nil_iff] at hw
  apply acts_mul (acts_mul (acts_conf hw) (acts_mask hm))
  intro p
  refine ⟨p, .inl rfl, fun F _ _ _ hq => ?_⟩
  have e : (detNormalForm g).perm = 1 ∨ (detNormalForm g).perm = permRj := by
    exact (show ∀ π : Equiv.Perm (Fin 3), π 2 = 2 → π = 1 ∨ π = permRj by decide) _ hp
  rcases e with e | e
  · simp only [e, permTorusMat_one, Matrix.mul_one, Matrix.one_mul]
  · rw [e]
    exact (mellinMat_mul_invPerm hq _ _).symm

private theorem slide_mel (g : List DetLetter) (hg : inPairStabGap g) (p : Pair) :
    ∃ r : Pair, dim r = dim p ∧ r.1 + r.2 = p.1 + p.2 ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
        Near (evalOpenPath F hq (ds g) * mel hq p)
          (mel hq r * evalOpenPath F hq (ds g)) (debt g * dim p) := by
  obtain ⟨r, hr, h⟩ := acts_nf hg p
  have e : dim r = dim p := by rcases hr with rfl | rfl <;> simp [dim, mul_comm]
  refine ⟨r, e, by rcases hr with rfl | rfl <;> simp [add_comm], fun F _ _ _ hq => ?_⟩
  have hn (s : Pair) : Quartet.matOpNormLe (mel hq s) (dim s) :=
    AppendixAMellinStep.matOpNormLe_mellinOp_uncond hq _ _
  have ha := near_evalDetPath_nfMat hq g
  have hb := ((ha.mul_right (hn p)).trans_eq (h F hq)).trans (ha.symm.mul_left (hn r))
  refine hb.mono ?_
  rw [e, debt]
  nlinarith [show 0 ≤ dim p by unfold dim; positivity]

private def atom (o : Bool) (p : Pair) : OpenLetter :=
  if o then .ordinary (p.1 + 1) else .mellin p.1 p.2

private def fits (o : Bool) (p : Pair) := o = true → p.2 = 0

private theorem atom_dim {o : Bool} {p : Pair} (h : fits o p) :
    openLetterNormBound (atom o p) = dim p := by
  cases o
  · simp [openLetterNormBound, atom, dim]
  · simp [openLetterNormBound, atom, dim, h rfl]

private theorem atom_cost {o : Bool} {p : Pair} (h : fits o p) :
    cost (atom o p) = p.1 + p.2 + 9 := by
  cases o
  · rfl
  · simp [atom, cost, h rfl]

private theorem fuse {o : Bool} {p r : Pair} (hp : fits o p) (hr : fits o r)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1) :
    evalOpenLetter F hq (atom o p) * evalOpenLetter F hq (atom o r) =
      ∑ s ∈ degrees p r, evalOpenLetter F hq (atom o s) := by
  cases o
  · exact product_sum hq _ _
  · rw [sum_pair]
    ext x y
    simp only [hr rfl, hp rfl, min_self, zero_add, sum_range_one, atom, ite_true,
      evalOpenLetter, ordinaryOp, Matrix.diagonal_mul_diagonal, Matrix.sum_apply,
      Matrix.diagonal_apply, Nat.add_sub_cancel]
    split_ifs
    · rw [← Polynomial.eval_mul, chebyshevU_mul_eq_sum, Polynomial.eval_finsetSum]
    · simp

private def retained (o : Bool) (g : List DetLetter) : Prop :=
  if o then inMaskPermGap g else inPairStabGap g

private theorem slide {o : Bool} {g : List DetLetter} (hg : retained o g)
    {q : Pair} (hq : fits o q) :
    ∃ (r : Pair) (f : List DetLetter), fits o r ∧ dim r = dim q ∧
      r.1 + r.2 = q.1 + q.2 ∧ f.length ≤ g.length + 7 ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (h : Fintype.card F % 4 = 1),
        Near (evalOpenPath F h (ds g) * evalOpenLetter F h (atom o q))
          (evalOpenLetter F h (atom o r) * evalOpenPath F h (ds f)) (debt g * dim q) := by
  cases o
  · obtain ⟨r, hd, he, hh⟩ := slide_mel g hg q
    exact ⟨r, g, by simp [fits], hd, he, by omega, hh⟩
  · obtain ⟨f, hf, hh⟩ := slide_ord g hg q.1
    refine ⟨q, f, hq, rfl, rfl, hf, ?_⟩
    rw [dim, hq rfl, Nat.cast_zero, zero_add, mul_one]
    exact hh

def Branch (w : OpenPath) (S : Finset Pair) (u : Pair → OpenPath) : Prop :=
  (∀ i ∈ S, size (u i) < size w) ∧ (∑ i ∈ S, weight (u i)) = weight w ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (h : Fintype.card F % 4 = 1),
      Near (evalOpenPath F h w) (∑ i ∈ S, evalOpenPath F h (u i))
        (48 * 3 ^ size w * weight w)

private def Splits (w : OpenPath) : Prop := ∃ S u, Branch w S u

private theorem debt_bound (g : List DetLetter) {k : ℕ} (h : g.length ≤ k) :
    debt g ≤ 48 * 3 ^ k := by
  have hk : (g.length : ℝ) ^ 2 ≤ 3 ^ k := by
    exact_mod_cast (nat_sq_le_three_pow _).trans (Nat.pow_le_pow_right (by decide) h)
  unfold debt
  linarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 3)]

private theorem split_gap (x y : OpenPath) {g : List DetLetter} {o : Bool}
    (hg : retained o g) {p q : Pair} (hp : fits o p) (hq : fits o q) :
    Splits (x ++ atom o p :: (ds g ++ atom o q :: y)) := by
  obtain ⟨r, f, hr, hd, he, hf, hh⟩ := slide hg hq
  refine ⟨degrees p r, fun s => x ++ atom o s :: (ds f ++ y), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨ha, hb⟩ := degree_le hi
    have ht : fits o i := fun t => by have := hp t; have := hr t; omega
    simp only [size_add, size_cons, size_ds, atom_cost hp, atom_cost ht, atom_cost hq]
    omega
  · simp only [wt_add, wt_cons, wt_ds, atom_dim hp, atom_dim hq, one_mul]
    have H (i : Pair) (hi : i ∈ degrees p r) : openLetterNormBound (atom o i) = dim i := by
      refine atom_dim fun t => ?_
      have := (degree_le hi).2
      have := hp t
      have := hr t
      omega
    rw [← mul_sum, ← sum_mul, sum_congr rfl H, conserve, hd, mul_assoc]
  · intro F _ _ _ h
    have hn : Quartet.matOpNormLe (evalOpenLetter F h (atom o p)) (dim p) := by
      simpa only [evalOpenPath, Matrix.mul_one, openPathNormBound, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, atom_dim hp] using
        matOpNormLe_evalOpenPath_uncond h [atom o p]
    have step := ((((hh F h).mul_left hn).mul_right
      (matOpNormLe_evalOpenPath_uncond h y)).mul_left (matOpNormLe_evalOpenPath_uncond h x))
    rw [← Matrix.mul_assoc (evalOpenLetter F h (atom o p)) (evalOpenLetter F h (atom o r)),
      fuse hp hr, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum] at step
    simp only [evalOpenPath_append, evalOpenPath, Matrix.mul_assoc] at step ⊢
    refine step.mono ?_
    rw [wt_add, wt_cons, wt_add, wt_cons, wt_ds, atom_dim hp, atom_dim hq, one_mul]
    have hx := openPathNormBound_nonneg x
    have hy := openPathNormBound_nonneg y
    have hp0 : 0 ≤ dim p := by unfold dim; positivity
    have hq0 : 0 ≤ dim q := by unfold dim; positivity
    rw [show openPathNormBound x * (dim p * (debt g * dim q) * openPathNormBound y) =
      debt g * (weight x * (dim p * (dim q * weight y))) by unfold weight; ring]
    apply mul_le_mul_of_nonneg_right (debt_bound g _) (by unfold weight; positivity)
    simp only [size_add, size_cons, size_ds]
    omega

private theorem erase_identity (x y : OpenPath) (s : OpenLetter)
    (hs : (∃ n ≤ 1, s = .ordinary n) ∨ s = .mellin 0 0) :
    Splits (x ++ s :: y) := by
  have h : 0 < cost s ∧ openLetterNormBound s = 1 := by
    rcases hs with ⟨n, hn, rfl⟩ | rfl
    · simp [cost, openLetterNormBound, max_eq_right hn]
    · norm_num [cost, openLetterNormBound]
  refine ⟨{(0, 0)}, fun _ => x ++ y, ?_, ?_, ?_⟩
  · intros
    simp only [size_add, size_cons]
    omega
  · simp only [sum_singleton, wt_add, wt_cons, h.2, one_mul]
  · intro F _ _ _ hq
    have he : evalOpenLetter F hq s = 1 := by
      rcases hs with ⟨n, hn, rfl⟩ | rfl
      · simp [evalOpenLetter, ordinaryOp, Nat.sub_eq_zero_of_le hn, Matrix.diagonal_one]
      · exact zero_op hq
    rw [sum_singleton, evalOpenPath_append, evalOpenPath_append, evalOpenPath, he, Matrix.one_mul]
    exact (Near.of_eq rfl).mono (mul_nonneg (by positivity) (openPathNormBound_nonneg _))

private def History (w y : OpenPath) (t : Option Bool) (g : List DetLetter) : Prop :=
  (∃ x : OpenPath, w = x ++ y) ∧
    ∀ o : Bool, t = some o → ∃ (x : OpenPath) (p : Pair), fits o p ∧
      w = x ++ atom o p :: (ds g ++ y)

private theorem no_split (w : OpenPath) (hn : ¬ Splits w) (y : OpenPath)
    (t : Option Bool) (g : List DetLetter) (hh : History w y t g) : AdmissibleFrom t g y := by
  induction y generalizing t g with
  | nil => trivial
  | cons s y ih =>
    obtain ⟨⟨x, hx⟩, hp⟩ := hh
    have tail : w = (x ++ [s]) ++ y := by simpa using hx
    have keep (o : Bool) (q : Pair) (hq : fits o q) (hs : s = atom o q) :
        (t = some o → ¬ retained o g) ∧ AdmissibleFrom (some o) [] y := by
      subst s
      constructor
      · intro ht hg
        obtain ⟨u, p, hf, he⟩ := hp o ht
        exact hn (he.symm ▸ split_gap u y hg hf hq)
      · refine ih _ _ ⟨⟨_, tail⟩, ?_⟩
        rintro b hb
        cases hb
        exact ⟨x, q, hq, hx⟩
    cases s with
    | det l =>
      refine ih t (g ++ [l]) ⟨⟨_, tail⟩, ?_⟩
      intro o ho
      obtain ⟨z, p, hf, he⟩ := hp o ho
      exact ⟨z, p, hf, by simpa [ds] using he⟩
    | ordinary n =>
      have hn' : 2 ≤ n := by
        by_contra! he
        exact hn (hx.symm ▸ erase_identity x y _ (.inl ⟨n, by omega, rfl⟩))
      have hk := keep true (n - 1, 0) (fun _ => rfl) (by simp [atom, Nat.sub_add_cancel
        (show 1 ≤ n by omega)])
      exact ⟨hn', hk.1, hk.2⟩
    | mellin a b =>
      have hk := keep false (a, b) (by simp [fits]) rfl
      refine ⟨?_, hk.1, hk.2⟩
      by_contra! he
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a b
      exact hn (hx.symm ▸ erase_identity x y _ (.inr rfl))

private theorem classify (w : OpenPath) :
    (∃ g, w = ds g) ∨ AdmissibleOpenPath w ∨ Splits w := by
  by_cases hs : Splits w
  · exact .inr (.inr hs)
  by_cases hi : HasOpenInsertion w
  · exact .inr (.inl ⟨hi, no_split w hs w none [] ⟨⟨[], rfl⟩, by simp⟩⟩)
  left
  clear hs
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons s w ih =>
    obtain ⟨g, rfl⟩ := ih fun ⟨u, hu, he⟩ => hi ⟨u, List.mem_cons_of_mem _ hu, he⟩
    cases s with
    | det l => exact ⟨l :: g, rfl⟩
    | _ => exact False.elim (hi ⟨_, List.mem_cons_self, rfl⟩)

/-- Coefficient of the identity in the deterministic group algebra. -/
def detMean (g : List DetLetter) : ℝ :=
  if (detNormalForm g).confWord = [] ∧ (detNormalForm g).mask = 0 ∧
      (detNormalForm g).perm = 1 then 1 else 0

/-- The scalar trace obtained by contraction. Each branch is an operator identity
modulo bounded trace norm, uniformly in the field. The two terminal rules are
the group trace and vanishing on reduced words. -/
inductive Centering : OpenPath → ℝ → Prop
  | det (g : List DetLetter) : Centering (g.map .det) (detMean g)
  | reduced {w : OpenPath} (h : AdmissibleOpenPath w) : Centering w 0
  | sum {w : OpenPath} {S : Finset Pair} {u : Pair → OpenPath} {m : Pair → ℝ}
      (h : Branch w S u) (hm : ∀ i ∈ S, Centering (u i) (m i)) :
      Centering w (∑ i ∈ S, m i)

theorem exists_centering (w : OpenPath) : ∃ m, Centering w m := by
  induction w using (measure size).wf.induction with
  | h w ih =>
    rcases classify w with ⟨g, rfl⟩ | h | ⟨S, u, h⟩
    · exact ⟨_, .det g⟩
    · exact ⟨_, .reduced h⟩
    · have aux : ∀ i ∈ S, ∃ m, Centering (u i) m := fun i hi => ih _ (h.1 i hi)
      choose! m hm using aux
      exact ⟨_, .sum h hm⟩

private def detC := 2 * (neckC + 16 * twC) + 80

private theorem detC_large : 80 ≤ detC := by
  unfold detC
  linarith [neckC_pos, twC_pos]

private theorem det_bound (g : List DetLetter) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (hn : 13 ≤ p) :
    |openPathNormTrace (ZMod p) (card_zmod_mod_four p hp) (ds g) - detMean g| ≤
      detC * 4 ^ g.length / Real.sqrt p := by
  have hq := card_zmod_mod_four p hp
  have he := abs_trace_sub_le_of_near (near_evalDetPath_nfMat hq g)
  have hk : (g.length : ℝ) ^ 2 ≤ 4 ^ g.length := by
    exact_mod_cast (nat_sq_le_three_pow _).trans (Nat.pow_le_pow_left (by decide) _)
  have h1 : (1 : ℝ) ≤ 4 ^ g.length := one_le_pow₀ (by norm_num)
  let a := (neckC + 16 * twC) * 4 ^ g.length
  have hN := neckC_pos
  have hT := twC_pos
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : 0 ≤ a * Real.sqrt p := by positivity
  let d := (Fintype.card (ZMod p)ˣ : ℝ)
  have hd : d ≠ 0 := by unfold d; positivity
  have hd' (x y : ℝ) : x / d - y = (x - y * d) / d := by
    rw [sub_div, mul_div_cancel_right₀ _ hd]
  rw [openPathNormTrace, hd']
  have aux :
      |(evalOpenPath (ZMod p) hq (ds g)).trace - detMean g * d| ≤
        a * Real.sqrt p + 80 * 4 ^ g.length := by
    refine (abs_sub_le _ (nfMat (ZMod p) (detNormalForm g)).trace _).trans
      ((add_le_add he le_rfl).trans ?_)
    unfold detMean
    split_ifs with h
    · obtain ⟨hw, hm, hπ⟩ := h
      rw [nfMat, hw, confWordMat, hm, maskOf_zero, hπ, permTorusMat_one, Matrix.one_mul,
        Matrix.one_mul, Matrix.trace_one, one_mul]
      rw [show (Fintype.card (ZMod p)ˣ : ℝ) = d by rfl, sub_self, abs_zero]
      linarith
    rw [zero_mul, sub_zero]
    by_cases hw : (detNormalForm g).confWord = []
    · by_cases hπ : (detNormalForm g).perm = 1
      · have hm : (detNormalForm g).mask ≠ 0 := fun e => h ⟨hw, e, hπ⟩
        rw [nfMat, hw, confWordMat, hπ, permTorusMat_one, Matrix.one_mul, Matrix.mul_one]
        linarith [abs_trace_maskOf_le hq hm]
      · linarith [abs_trace_nfMat_nil_le (K := ZMod p) (detNormalForm g) hw hπ]
    have hb := Row5FromOpenWordOnly.abs_trace_nfMat_le_of_confWord_ne_nil hq
      (by rw [ZMod.card]; omega) _ (detNormalForm_reduced g) hw
    rw [ZMod.card] at hb
    have le := length_detNormalForm_confWord_le g
    have hl : ((detNormalForm g).confWord.length : ℝ) ≤ 4 ^ g.length := by
      exact_mod_cast le.trans (Nat.lt_pow_self (n := g.length) (show 1 < 4 by decide)).le
    have hle : (neckC + 16 * twC) * 4 ^ (detNormalForm g).confWord.length *
        Real.sqrt p ≤ a * Real.sqrt p := by
      unfold a
      gcongr
      norm_num
    linarith
  refine (abs_div_card_units_le hn ha (by positivity) aux).trans_eq ?_
  unfold a detC
  ring

private theorem branch_trace (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hn : 13 ≤ p)
    {w : OpenPath} {S : Finset Pair} {u : Pair → OpenPath} (h : Branch w S u) :
    let τ := openPathNormTrace (ZMod p) (card_zmod_mod_four p hp)
    |τ w - ∑ i ∈ S, τ (u i)| ≤ 48 * 3 ^ size w * weight w / Real.sqrt p := by
  have he := abs_trace_sub_le_of_near (h.2.2 _ (card_zmod_mod_four p hp))
  have hu := openPathNormBound_nonneg w
  simp only [openPathNormTrace, ← sum_div, ← sub_div, ← Matrix.trace_sum]
  simpa only [mul_zero, zero_add] using
    abs_div_card_units_le hn (A := 0) (B := 48 * 3 ^ size w * weight w) le_rfl
      (by unfold weight; positivity) (by simpa only [zero_mul, zero_add] using he)

private theorem comparison (ho : Rows6To23.OpenWordCancellationStmt) :
    ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧
    ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ (w : OpenPath) (m : ℝ), Centering w m →
        |openPathNormTrace (ZMod p) (card_zmod_mod_four p hp) w - m| ≤
          C * B ^ size w * weight w / Real.sqrt p := by
  obtain ⟨c, b, hc, hb, ho⟩ := ho
  let C := detC + c
  let B := 6 + b
  have hC : detC ≤ C := le_add_of_nonneg_right hc.le
  have hD := detC_large
  have hB : 6 ≤ B := by unfold B; linarith
  have hC0 : 0 ≤ C := by linarith
  have hB0 : 1 ≤ B := by linarith
  refine ⟨C, B, by linarith, hB0, fun p _ hp hn w m hm => ?_⟩
  let τ := openPathNormTrace (ZMod p) (card_zmod_mod_four p hp)
  induction hm with
  | det g =>
    change |τ (ds g) - detMean g| ≤ C * B ^ size (ds g) * weight (ds g) / Real.sqrt p
    rw [size_ds, wt_ds, mul_one]
    refine (det_bound g p hp hn).trans ?_
    gcongr
    linarith
  | @reduced w h =>
    rw [sub_zero]
    have ha := ho w h _ (card_zmod_mod_four p hp) (by rw [ZMod.ringChar_zmod_n]; omega)
    rw [ZMod.card] at ha
    refine ha.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (wt_one w))
    have hcb : c ≤ C := by unfold C; linarith
    have hbB : b ≤ B := by unfold B; linarith
    exact mul_le_mul hcb ((pow_le_pow_left₀ (by linarith) hbB _).trans
      (pow_le_pow_right₀ hB0 (size_bound w))) (by positivity) hC0
  | @sum w S u m h _ ih =>
    let n := size w - 1
    have hw := wt_one w
    have hz : 0 < size w := by
      by_contra! hx
      have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
        have := h.1 i hi
        omega
      have hs := h.2.1
      rw [he, sum_empty] at hs
      linarith
    have hsum : |(∑ i ∈ S, τ (u i)) - ∑ i ∈ S, m i| ≤
        C * B ^ n * weight w / Real.sqrt p := by
      rw [← sum_sub_distrib, ← h.2.1, mul_sum, sum_div]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (ih i hi).trans ?_)
      have hi' := h.1 i hi
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB0 (by unfold n; omega)) hC0)
        (openPathNormBound_nonneg _)) (Real.sqrt_nonneg _)
    refine (abs_sub_le _ (∑ i ∈ S, τ (u i)) _).trans
      ((add_le_add (branch_trace p hp hn h) hsum).trans ?_)
    rw [← add_div, ← add_mul]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [show size w = n + 1 by unfold n; omega, pow_succ, pow_succ]
    have h3 : (3 : ℝ) ^ n ≤ B ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hmul := mul_le_mul_of_nonneg_left hB (show 0 ≤ C * B ^ n by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (show 48 ≤ C by linarith)
      (show 0 ≤ B ^ n by positivity)]

def Clean (w v : OpenPath) : Prop :=
  size v ≤ 10 * wordComplexity w ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (h : Fintype.card F % 4 = 1),
      evalOpenPath F h w = evalOpenPath F h v

theorem clean_exists (w : OpenPath) : ∃ v, Clean w v := by
  induction w with
  | nil => exact ⟨[], le_rfl, fun _ _ _ _ _ => rfl⟩
  | cons s w ih =>
    obtain ⟨v, hv, he⟩ := ih
    by_cases hs : s.complexity = 0
    · refine ⟨v, by rw [wordComplexity_cons, hs, zero_add]; exact hv, ?_⟩
      intro F _ _ _ h
      have hid : evalOpenLetter F h s = 1 := by
        cases s with
        | det => cases hs
        | ordinary d =>
          change d = 0 at hs
          subst d
          simp [evalOpenLetter, ordinaryOp, Matrix.diagonal_one]
        | mellin a b =>
          simp only [OpenLetter.complexity] at hs
          have ha : a = 0 := by split_ifs at hs; omega
          have hb : b = 0 := by split_ifs at hs; omega
          subst a b
          exact zero_op h
      rw [evalOpenPath, hid, Matrix.one_mul, he F h]
    refine ⟨s :: v, ?_, fun F _ _ _ h => by rw [evalOpenPath, evalOpenPath, he F h]⟩
    rw [size_cons, wordComplexity_cons, mul_add]
    refine Nat.add_le_add ?_ hv
    cases s <;> simp only [cost, OpenLetter.complexity] at hs ⊢ <;>
      (try split_ifs at * ) <;> omega

/-- The trace on formal words, independent of the field. Zero-cost identities
are removed first, so their multiplicity never enters the error term. -/
def modelTrace (w : OpenPath) : ℝ :=
  (exists_centering (clean_exists w).choose).choose

theorem path_bound (ho : Rows6To23.OpenWordCancellationStmt) :
    ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧
    ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ w : OpenPath,
        |openPathNormTrace (ZMod p) (card_zmod_mod_four p hp) w - modelTrace w| ≤
          C * B ^ wordComplexity w / Real.sqrt p := by
  obtain ⟨C, B, hC, hB, h⟩ := comparison ho
  refine ⟨C, (B * 2) ^ 10, hC, one_le_pow₀ (by linarith), fun p _ hp hn w => ?_⟩
  let v := (clean_exists w).choose
  obtain ⟨hs, he⟩ := (clean_exists w).choose_spec
  have hw : Centering v (modelTrace w) := (exists_centering v).choose_spec
  have ht : openPathNormTrace (ZMod p) (card_zmod_mod_four p hp) w =
      openPathNormTrace (ZMod p) (card_zmod_mod_four p hp) v :=
    congrArg (fun A : Matrix (ZMod p)ˣ (ZMod p)ˣ ℝ =>
      A.trace / Fintype.card (ZMod p)ˣ) (he _ (card_zmod_mod_four p hp))
  rw [ht, ← pow_mul, mul_pow, ← mul_assoc]
  refine (h p hp hn v _ hw).trans ?_
  have hle := (openPathNormBound_le_two_pow_complexity v).trans
    (pow_le_pow_right₀ (by norm_num) ((size_bound v).trans hs))
  exact div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hs) (by linarith))
    hle (openPathNormBound_nonneg _) (by positivity)) (Real.sqrt_nonneg _)

private theorem unique_limit {a b : ℝ} (T : ℝ)
    (h : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → 13 ≤ p →
      |a - b| ≤ T / Real.sqrt p) : a = b := by
  by_contra hne
  have he := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt ((T / |a - b|) ^ 2)
  obtain ⟨p, hp, hprime, h4⟩ := QuartetFreeMoments.exists_prime_ge_and_mod_four (max n 13)
  let : Fact p.Prime := ⟨hprime⟩
  have hn' := le_of_max_le_right hp
  have hs : 0 < Real.sqrt (p : ℝ) := by positivity
  have hl := hn.trans_le (Nat.cast_le.mpr (le_of_max_le_left hp) : (n : ℝ) ≤ p)
  have hlt : T / |a - b| < Real.sqrt p := by
    refine (le_abs_self _).trans_lt ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hl
  have hu := (le_div_iff₀ hs).mp (h p h4 hn')
  rw [mul_comm] at hu
  exact (not_le_of_gt ((div_lt_iff₀ he).mp hlt)) hu

/-- Any valid order of contractions gives the same scalar. -/
theorem modelTrace_eq_of_centering (ho : Rows6To23.OpenWordCancellationStmt)
    {w : OpenPath} {m : ℝ} (h : Centering w m) : modelTrace w = m := by
  obtain ⟨C, B, _, _, hc⟩ := comparison ho
  obtain ⟨D, A, _, _, hd⟩ := path_bound ho
  apply unique_limit (D * A ^ wordComplexity w + C * B ^ size w * weight w)
  intro p _ hp hn
  have h₁ := hd p hp hn w
  rw [abs_sub_comm] at h₁
  rw [add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ (hc p hp hn w m h))

theorem modelTrace_det (ho : Rows6To23.OpenWordCancellationStmt) (g : List DetLetter) :
    modelTrace (g.map .det) = detMean g :=
  modelTrace_eq_of_centering ho (.det g)

theorem modelTrace_admissible (ho : Rows6To23.OpenWordCancellationStmt)
    {w : OpenPath} (h : AdmissibleOpenPath w) : modelTrace w = 0 :=
  modelTrace_eq_of_centering ho (.reduced h)

theorem modelTrace_branch (ho : Rows6To23.OpenWordCancellationStmt)
    {w : OpenPath} {S : Finset Pair} {u : Pair → OpenPath} (h : Branch w S u) :
    modelTrace w = ∑ i ∈ S, modelTrace (u i) := by
  apply modelTrace_eq_of_centering ho
  apply Centering.sum (m := fun i => modelTrace (u i)) h
  intro i _
  obtain ⟨m, hm⟩ := exists_centering (u i)
  rw [modelTrace_eq_of_centering ho hm]
  exact hm

theorem modelTrace_append_comm (ho : Rows6To23.OpenWordCancellationStmt) (x y : OpenPath) :
    modelTrace (x ++ y) = modelTrace (y ++ x) := by
  obtain ⟨C, B, _, _, h⟩ := path_bound ho
  apply unique_limit (C * B ^ wordComplexity (x ++ y) + C * B ^ wordComplexity (y ++ x))
  intro p _ hp hn
  have h₁ := h p hp hn (x ++ y)
  rw [abs_sub_comm, openPathNormTrace, evalOpenPath_append, Matrix.trace_mul_comm,
    ← evalOpenPath_append] at h₁
  rw [add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ (h p hp hn (y ++ x)))

open Row10AndRow7OpenWordBridge ChartToOpenPathComparison CliqueFrameArithmeticBridge
open Rows6And8And10ChartBridge

/-- The factor four converts the full torus trace to the chart normalization. -/
def modelMoment (L : OpenCombo) (k : ℕ) : ℝ := 4 * evalLin modelTrace (comboPow L k)

private theorem scale_bound {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (hn : 40 ≤ p) :
    |torusFactor p - 4| ≤ 16 / Real.sqrt p := by
  have h := six_mul_sqrt_le_sub_one hn
  have hs := Real.sqrt_pos.mpr (show 0 < (p : ℝ) by positivity)
  have hp' : (40 : ℝ) ≤ p := by exact_mod_cast hn
  have he : (0 : ℝ) < p - 5 := by linarith
  have e : torusFactor p - 4 = 16 / ((p : ℝ) - 5) := by
    rw [torusFactor_eq hp (by omega)]
    field_simp
    ring
  rw [e, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left (by norm_num) hs (by linarith)

private theorem combo_estimate (ho : Rows6To23.OpenWordCancellationStmt) :
    ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧
    ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 40 ≤ p →
      ∀ (L : OpenCombo) (W : ℝ) (l : ℕ), ComboBound (fun _ => True) L W l →
        |torusFactor p * evalLin (openPathNormTrace (ZMod p) (card_zmod_mod_four p hp)) L -
          4 * evalLin modelTrace L| ≤ W * (C * B ^ l) / Real.sqrt p := by
  obtain ⟨C, B, hc, hb, h⟩ := path_bound ho
  refine ⟨16 + 4 * C, 2 + B, by linarith, by linarith, fun p _ hp hn L W l hl => ?_⟩
  let τ := openPathNormTrace (ZMod p) (card_zmod_mod_four p hp)
  have hq := card_zmod_mod_four p hp
  have ha : |evalLin τ L| ≤ W * (2 : ℝ) ^ l := by
    refine (abs_evalLin_le _ _ _ ?_).trans (mul_le_mul_of_nonneg_right hl.1 (by positivity))
    intro t ht
    exact (abs_openPathNormTrace_le hq (AppendixAL2.abs_torusVertexV_le_two hq)
      (MellinMultConv.norm_mellinSignedSum_le_two hq) _).trans
        ((openPathNormBound_le_two_pow_complexity _).trans
          (pow_le_pow_right₀ (by norm_num) (hl.2 t ht).2))
  have he : |evalLin τ L - evalLin modelTrace L| ≤ W * (C * B ^ l / Real.sqrt p) := by
    rw [← evalLin_sub]
    refine (abs_evalLin_le _ _ _ ?_).trans (mul_le_mul_of_nonneg_right hl.1 (by positivity))
    intro t ht
    exact (h p hp (by omega) _).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (hl.2 t ht).2) (by linarith))
      (Real.sqrt_nonneg _))
  have hw := (l1Weight_nonneg L).trans hl.1
  refine (abs_sub_le _ (4 * evalLin τ L) _).trans ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine (add_le_add (mul_le_mul (scale_bound hp hn) ha (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left he (by norm_num))).trans ?_
  calc
    _ ≤ 16 / Real.sqrt p * (W * (2 + B) ^ l) +
        4 * (W * (C * (2 + B) ^ l / Real.sqrt p)) := by gcongr <;> linarith
    _ = _ := by ring

open Rows9And11And12OutlierSectorBridge

/-- One formal combination works for every field, including its coefficients.
The three real constants bound the remainder and the two operator norms. -/
def Represents (A : Family) (L : OpenCombo) : Prop :=
  ∃ R a c : ℝ, 0 ≤ R ∧ 1 ≤ c ∧ a ≤ c ∧
    ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1),
      LocalOpenLift (card_zmod_mod_four p hp) (A p) L R a ∧ Quartet.matOpNormLe (A p) c

private theorem exp_bound {c : ℝ} (hc : 1 ≤ c) {k : ℕ} (hk : k ≠ 0) : c ≤ c ^ k :=
  le_self_pow₀ hc hk

private theorem combo_max (L : OpenCombo) :
    ∃ l : ℕ, ComboBound (fun _ => True) L (l1Weight L) l := by
  refine ⟨(L.map fun t => wordComplexity t.2).sum, le_rfl, fun t ht => ⟨trivial, ?_⟩⟩
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ht)

private theorem rem_exp {R : ℝ} (hR : 0 ≤ R) {k : ℕ} (hk : k ≠ 0) :
    (1 / 2 + k * R) ≤ (2 * (1 + R)) ^ k := by
  have h1 := exp_bound (show 1 ≤ 1 + R by linarith) hk
  have h2 : (k : ℝ) ≤ 2 ^ k := by
    exact_mod_cast (Nat.lt_pow_self (n := k) (by decide : 1 < 2)).le
  rw [mul_pow]
  nlinarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2),
    mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ k)]

/-- All positive orders, with a single base for the error, before choosing the
logarithmic growth rate. -/
theorem moment_comparison (ho : Rows6To23.OpenWordCancellationStmt)
    {A : Family} {L : OpenCombo} (h : Represents A L) :
    ∃ D : ℝ, 0 < D ∧ ∀ (p : ℕ) [Fact p.Prime], 40 ≤ p → p % 4 = 1 →
      ∀ k : ℕ, k ≠ 0 → |normTrace (A p ^ k) - modelMoment L k| ≤ D ^ k / Real.sqrt p := by
  obtain ⟨R, a, c, hr, hc, hac, h⟩ := h
  obtain ⟨C, B, hC, hB, he⟩ := combo_estimate ho
  obtain ⟨l, hl⟩ := combo_max L
  let X := 2 * (1 + R) * c
  let Y := l1Weight L * ((C * B) * B ^ l)
  have hw := l1Weight_nonneg L
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  refine ⟨X + Y, by positivity, fun p _ hn hp k hk => ?_⟩
  obtain ⟨hm, hb⟩ := h p hp
  have ht := localOpenLift_pow hm hb hc le_rfl hac k
  have hs := six_mul_sqrt_le_sub_one hn
  have hsp : 0 < Real.sqrt (p : ℝ) := by positivity
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hrem : torusFactor p * ((1 / 2 + k * R) * c ^ k / ((p : ℝ) - 1)) ≤
      X ^ k / Real.sqrt p := by
    rw [← mul_div_assoc, div_le_div_iff₀ hp1 hsp]
    have hf : torusFactor p * Real.sqrt p ≤ (p : ℝ) - 1 :=
      (mul_le_mul_of_nonneg_right (torusFactor_le_six hp (by omega)) hsp.le).trans hs
    have hb' : (1 / 2 + k * R) * c ^ k ≤ X ^ k := by
      unfold X
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (rem_exp hr hk) (by positivity)
    rw [mul_right_comm, mul_comm (torusFactor p * _)]
    exact mul_le_mul hb' hf (mul_nonneg torusFactor_nonneg hsp.le) (by positivity)
  have he' := he p hp hn _ _ _ (comboBound_comboPow hl k)
  have hc' : l1Weight L ^ k * (C * B ^ (1 + k * l)) ≤ Y ^ k := by
    unfold Y
    rw [pow_add, pow_one, ← mul_assoc C, Nat.mul_comm k l, pow_mul, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (exp_bound (one_le_mul_of_one_le_of_one_le hC hB) hk) (by positivity)) (by positivity)
  refine (abs_sub_le _ _ _).trans ((add_le_add
    ((abs_normTrace_sub_evalLin_le hp ht).trans hrem)
    (he'.trans (div_le_div_of_nonneg_right hc' hsp.le))).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (pow_add_pow_le hx.le hy hk) hsp.le

private theorem rem_one (ι : Type) [Fintype ι] [DecidableEq ι] :
    RemBound (1 : Matrix ι ι ℝ) (Fintype.card ι) := by
  let v (x y : ι) : ℝ := if y = x then 1 else 0
  have hv (x : ι) : vecNorm (v x) ≤ 1 :=
    vecNorm_indicator_le_one (· = x) fun _ _ a b => a.trans b.symm
  have sub (s : Finset ι) : RemBound (∑ x ∈ s, Matrix.vecMulVec (v x) (v x)) s.card := by
    induction s using Finset.induction_on with
    | empty => simpa using (remBound_zero (ι := ι))
    | @insert x s hx ih =>
      rw [sum_insert hx, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_comm]
      have h := (remBound_vecMulVec (v x) (v x)).mono
        ((mul_le_mul_of_nonneg_right (hv x) (vecNorm_nonneg _)).trans
          ((one_mul _).le.trans (hv x)))
      exact ih.add h
  have e : ∑ x : ι, Matrix.vecMulVec (v x) (v x) = 1 := by
    ext i j
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, v, Matrix.one_apply, eq_comm]
  rw [← e]
  exact sub univ

/-- The scalar finite-size correction is included in the remainder, so the
formal unmarked operator has constant coefficient exactly minus one quarter. -/
def plain : OpenCombo :=
  comboMul localXCombo localXCombo ++ scaleCombo (-(1 / 4)) dPlusCombo

private theorem plain_lift {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) : LocalOpenLift hq (Quartet.opB0 F) plain 6 (5 / 4) := by
  let Q := (Fintype.card F : ℝ)
  have hq0 : 0 < Q := by unfold Q; positivity
  have hu := (rem_one Fˣ).mul_left (matOpNormLe_localTorusExt_one (K := F))
  rw [Matrix.mul_one, one_mul, card_units_eq_sub_one] at hu
  have hm : LocalOpenLift hq ((3 / (4 * Q)) • (1 : ChartMat F)) [] 1 0 := by
    apply localOpenLift_nil
    rw [localTorusExt_smul]
    refine (ChartToOpenPathComparison.remBound_smul hu _).mono ?_
    rw [abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    change 3 * (Q - 1) ≤ 1 * (4 * Q)
    linarith
  have hj : LocalOpenLift hq ((3 / (2 * Q)) • chartOnes F) [] 2 0 := by
    apply localOpenLift_nil
    rw [localTorusExt_smul]
    refine (ChartToOpenPathComparison.remBound_smul remBound_localTorusExt_chartOnes _).mono ?_
    rw [abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hd : (Fintype.card (Spectral.localSet F) : ℝ) ≤ Q := by
      unfold Q
      exact_mod_cast Fintype.card_subtype_le _
    linarith
  have hx := localOpenLift_localX hq
  have h := (((hx.mul hx (Quartet.matOpNormLe_localX hq)).add
    ((localOpenLift_one hq).smul (-(1 / 4)))).add hm).add hj
  rw [opB0_eq_localX_sq hq, add_smul, ← add_assoc]
  simp only [List.append_nil] at h
  exact h.mono (by norm_num) (by norm_num)

def mark (b : ℝ) : OpenCombo := scaleCombo (1 - b) plain ++ scaleCombo b opB1Combo

private theorem fixed_mark {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (b : ℝ) :
    LocalOpenLift hq (Quartet.opBb F b) (mark b) (|1 - b| * 6 + |b| * (3 / 2))
      (markedWeight b) :=
  ((plain_lift hq).smul (1 - b)).add ((localOpenLift_opB1 hq).smul b)

/-- Compilation of chart polynomials, without any field-size parameter. -/
def compileWord (b : ℝ) : PolyWord → OpenCombo
  | .const r => scaleCombo r dPlusCombo
  | .edge => localXCombo
  | .marked₀ | .marked₁ => mark b
  | .cheb d => chartChebCombo d
  | .add u v => compileWord b u ++ compileWord b v
  | .mul u v => comboMul (compileWord b u) (compileWord b v)

open FiveFaceCliqueBridge

private theorem lift_poly (b : ℝ) (w : PolyWord) :
    ∃ R : ℝ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (h : Fintype.card F % 4 = 1),
      LocalOpenLift h (chartWordMat F b b w.toChartWord) (compileWord b w) R
        (w.liftNorm b b) := by
  induction w with
  | const r =>
    refine ⟨|r| * (1 / 2), fun F _ _ _ h => ?_⟩
    simpa [PolyWord.toChartWord, PolyWord.liftNorm, compileWord] using localOpenLift_algebraMap h r
  | edge =>
    refine ⟨1, fun F _ _ _ h => ?_⟩
    simpa [PolyWord.toChartWord, PolyWord.liftNorm, compileWord] using localOpenLift_localX h
  | marked₀ | marked₁ =>
    refine ⟨|1 - b| * 6 + |b| * (3 / 2), fun F _ _ _ h => ?_⟩
    simpa [PolyWord.toChartWord, PolyWord.liftNorm, compileWord] using fixed_mark h b
  | cheb d =>
    refine ⟨((max d 1 : ℕ) : ℝ), fun F _ _ _ h => ?_⟩
    simpa [PolyWord.toChartWord, PolyWord.liftNorm, compileWord, chartWordMat_chebVertexWord]
      using localOpenLift_chartCheb h (AppendixAL2.abs_torusVertexV_le_two h) d
  | add u v hu hv =>
    obtain ⟨r, hr⟩ := hu
    obtain ⟨s, hs⟩ := hv
    refine ⟨r + s, fun F _ _ _ h => ?_⟩
    simpa [PolyWord.toChartWord, PolyWord.liftNorm, compileWord] using (hr F h).add (hs F h)
  | mul u v hu hv =>
    obtain ⟨r, hr⟩ := hu
    obtain ⟨s, hs⟩ := hv
    refine ⟨r * v.opNorm b b + u.liftNorm b b * s, fun F _ _ _ h => ?_⟩
    obtain ⟨_, -, -, hn⟩ := PolyWord.exists_localOpenLift b b h v
    simpa [PolyWord.toChartWord, PolyWord.liftNorm, compileWord] using (hr F h).mul (hs F h) hn

def poly (b : ℝ) (w : PolyWord) : Family := fun p => chartWordMat (ZMod p) b b w.toChartWord

theorem represents_poly (b : ℝ) (w : PolyWord) :
    Represents (poly b w) (compileWord b w) := by
  obtain ⟨R, hr⟩ := lift_poly b w
  refine ⟨|R|, w.liftNorm b b, max 1 (max (w.liftNorm b b) (w.opNorm b b)),
    abs_nonneg _, le_max_left _ _, le_max_of_le_right (le_max_left _ _), ?_⟩
  intro p _ hp
  have h := card_zmod_mod_four p hp
  obtain ⟨_, -, -, hn⟩ := PolyWord.exists_localOpenLift b b h w
  exact ⟨(hr _ h).mono (le_abs_self _) le_rfl,
    matOpNormLe_mono hn (le_max_of_le_right (le_max_right _ _))⟩

def compressShift (b M : ℝ) (w : PolyWord) : OpenCombo :=
  scaleCombo M dPlusCombo ++ comboMul (comboMul signProjCombo (compileWord b w)) signProjCombo

/-- Includes the finite Chebyshev replacements of the vertex potential by taking
`w = bilinWord (chebComboWord l) lam gam eta`. -/
theorem represents_compress (b M : ℝ) (w : PolyWord) :
    Represents (fun p => M • 1 + Quartet.signProj (ZMod p) * poly b w p *
      Quartet.signProj (ZMod p)) (compressShift b M w) := by
  obtain ⟨R, a, c, hr, hc, ha, h⟩ := represents_poly b w
  refine ⟨|M| * (1 / 2) + |c + R + a|, |M| * 1 + a, |M| * 1 + c, by positivity,
    by linarith [abs_nonneg M], by linarith, ?_⟩
  intro p _ hp
  obtain ⟨hl, hn⟩ := h p hp
  have hq := card_zmod_mod_four p hp
  exact ⟨((localOpenLift_one hq).smul M).add
    ((localOpenLift_signCompress hq hl hn).mono (le_abs_self _) le_rfl),
    Quartet.matOpNormLe_add (Quartet.matOpNormLe_smul Quartet.matOpNormLe_one M)
      (matOpNormLe_signCompress hq hn)⟩

def signComboShift (b lam gam eta M : ℝ) : OpenCombo :=
  compressShift b M (forcingWord lam gam eta)

theorem represents_sign (b lam gam eta M : ℝ) :
    Represents (fun p => M • 1 + Quartet.signOp b lam gam eta p)
      (signComboShift b lam gam eta M) := by
  simp only [signOp_eq_compress]
  exact represents_compress b M (forcingWord lam gam eta)

open Filter Topology Row12SpectralTailAndAnchorBridge

private theorem order_grows {K : ℝ} (hk : 0 < K) :
    Tendsto (fun p : ℕ => llExp K p) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hk)

/-- A bound purely on the scalar trace of the formal polynomial.
Only the asymptotic growth of its powers is needed. -/
def ModelBound (L : OpenCombo) (e : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, modelMoment L k ≤ e ^ k

/-! ## From a quadratic form to all shifted powers

On a nonnegative operator, it suffices to test the upper edge on the vectors
obtained by applying powers to the trace vector. The consecutive even moments
follow by integrating the nonnegative polynomial `x^(2n+1) (x-e)^2`.
-/

open QuartetFreeMoments

theorem modelMoment_zero (ho : Rows6To23.OpenWordCancellationStmt) (L : OpenCombo) :
    modelMoment L 0 = 1 := by
  have h (g : List DetLetter) := modelTrace_det ho g
  have a := h []
  have b := h [.mask true false]
  have c := h [.mask false true]
  have d := h [.mask true true]
  simp only [List.map_nil, List.map_cons] at a b c d
  rw [show detMean [] = 1 from ite_eq_left ⟨rfl, rfl, rfl⟩] at a
  rw [show detMean [.mask true false] = 0 from ite_eq_right (by decide +kernel)] at b
  rw [show detMean [.mask false true] = 0 from ite_eq_right (by decide +kernel)] at c
  rw [show detMean [.mask true true] = 0 from ite_eq_right (by decide +kernel)] at d
  norm_num [modelMoment, comboPow, dPlusCombo, evalLin, a, b, c, d]

private def sample (A : Family) (k n : ℕ) : ℝ :=
  let : Fact (primeModFourSeq n).val.Prime := ⟨(primeModFourSeq n).property.1⟩
  normTrace (A (primeModFourSeq n).val ^ k)

private theorem sample_tendsto (ho : Rows6To23.OpenWordCancellationStmt)
    {A : Family} {L : OpenCombo} (h : Represents A L) (k : ℕ) (hk : k ≠ 0) :
    Tendsto (sample A k) atTop (𝓝 (modelMoment L k)) := by
  obtain ⟨D, -, hd⟩ := moment_comparison ho h
  have ht := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp primeModFourSeq_tendsto_atTop)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := D ^ k)).div_atTop ht)
  filter_upwards [primeModFourSeq_tendsto_atTop.eventually (eventually_ge_atTop 40)]
    with n hn
  let : Fact (primeModFourSeq n).val.Prime := ⟨(primeModFourSeq n).property.1⟩
  rw [Real.norm_eq_abs]
  exact hd _ hn (primeModFourSeq n).property.2 k hk

private theorem cubic {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (h : A.PosSemidef) (e : ℝ) (n : ℕ) :
    2 * e * normTrace (A ^ (n + 1)) ≤ normTrace (A ^ (n + 2)) + e ^ 2 * normTrace (A ^ n) := by
  have hm (k : ℕ) : normTrace (A ^ k) =
      (∑ i, h.isHermitian.eigenvalues i ^ k) / (Fintype.card ι : ℝ) := by
    rw [normTrace]
    conv_lhs => rw [← specFun_id h.isHermitian, ← specFun_pow, trace_specFun]
    rfl
  rw [hm, hm, hm, ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  have hi := h.eigenvalues_nonneg i
  rw [pow_succ _ n, pow_add _ n 2]
  nlinarith only [mul_nonneg (pow_nonneg hi n) (sq_nonneg (h.isHermitian.eigenvalues i - e))]

/-- Bound the Rayleigh quotient only on powers of the shifted operator. -/
def FormBound (L : OpenCombo) (e : ℝ) : Prop :=
  ∀ n : ℕ, modelMoment L (2 * n + 1) ≤ e * modelMoment L (2 * n)

theorem modelBound_of_form (ho : Rows6To23.OpenWordCancellationStmt)
    {A : Family} {L : OpenCombo} (h : Represents A L)
    (ha : ∀ p [Fact p.Prime], p % 4 = 1 → (A p).PosSemidef)
    {e : ℝ} (he : 0 < e) (hf : FormBound L e) : ModelBound L e := by
  have step (k : ℕ) : modelMoment L (k + 1) ≤ e * modelMoment L k := by
    rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, rfl⟩
    · rw [hn, ← two_mul]
      exact hf n
    let j := 2 * n + 1
    have ht := sample_tendsto ho h
    have hc : 2 * e * modelMoment L (j + 1) ≤
        modelMoment L (j + 2) + e ^ 2 * modelMoment L j := by
      refine le_of_tendsto_of_tendsto' ((ht (j + 1) (by omega)).const_mul (2 * e))
        ((ht (j + 2) (by omega)).add ((ht j (by unfold j; omega)).const_mul (e ^ 2))) ?_
      intro i
      let : Fact (primeModFourSeq i).val.Prime := ⟨(primeModFourSeq i).property.1⟩
      exact cubic (ha _ (primeModFourSeq i).property.2) e j
    have hu := hf (n + 1)
    rw [show 2 * (n + 1) = j + 1 by unfold j; omega] at hu
    change modelMoment L (j + 1) ≤ e * modelMoment L j
    apply le_of_mul_le_mul_left _ he
    linarith
  refine Eventually.of_forall fun k => ?_
  induction k with
  | zero => rw [pow_zero, modelMoment_zero ho]
  | succ k ih =>
    rw [pow_succ']
    exact (step k).trans (mul_le_mul_of_nonneg_left ih he.le)

/-- The original lift budgets are preserved. The fixed lift is used separately
to evaluate the main term. The Mellin marginal is redundant for these paths. -/
theorem openComboShiftMoments_of_openWord (ho : Rows6To23.OpenWordCancellationStmt)
    {b lam gam eta M e : ℝ} (h : ModelBound (signComboShift b lam gam eta M) (M + e)) :
    OpenComboShiftMoments b lam gam eta M e := by
  obtain ⟨C, hc, he⟩ := moment_comparison ho (represents_sign b lam gam eta M)
  have hd := signRemBase_nonneg b lam gam eta M
  refine ⟨C + signRemBase b lam gam eta M, by positivity, fun K hK => ?_⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((order_grows hK).eventually h)
  refine ⟨max n 40, fun p _ hp hp4 => ?_⟩
  intro k
  have hp40 := le_of_max_le_right hp
  have hk : k ≠ 0 := (Nat.ceil_pos.mpr (mul_pos hK (Real.log_pos
    (one_lt_log_of_forty_le hp40)))).ne'
  obtain ⟨L, hl, -, -⟩ := exists_signOp_shift_pow_lift b lam gam eta M p hp4 k
  refine ⟨L, hl, ?_⟩
  have hf := torusFactor_le_six hp4 (by omega : 13 ≤ p)
  have hp' : (40 : ℝ) ≤ p := by exact_mod_cast hp40
  have hR := mul_le_mul_of_nonneg_right hf
    (div_nonneg hl.1.nonneg (show (0 : ℝ) ≤ p - 1 by linarith))
  have h₁ := (abs_le.mp (abs_normTrace_sub_evalLin_le hp4 hl)).1
  have h₂ := (abs_le.mp (he p hp40 hp4 k hk)).2
  have h₃ : modelMoment (signComboShift b lam gam eta M) k ≤ (M + e) ^ k :=
    hn p (le_of_max_le_left hp)
  have h₄ := six_mul_signPowRem_div_le b lam gam eta M hp40 hk
  have h₅ := div_le_div_of_nonneg_right (pow_add_pow_le hc.le hd hk) (Real.sqrt_nonneg p)
  rw [add_div] at h₅
  linarith

open Paley.Tree

/-- The comparison still needed from the centered word trace to an upper edge.
The maximum accounts for the zero operator outside the sign space. -/
def SignComparison (b lam gam eta e : ℝ) : Prop :=
  let M := signRadius b lam gam eta
  ∀ δ : ℝ, 0 < δ → ModelBound (signComboShift b lam gam eta M) (M + (max 0 e + δ))

/-- A single form comparison at the exact edge suffices for all enlargements. -/
theorem signComparison_of_form (ho : Rows6To23.OpenWordCancellationStmt)
    {b lam gam eta e : ℝ}
    (h : FormBound (signComboShift b lam gam eta (signRadius b lam gam eta))
      (signRadius b lam gam eta + max 0 e)) : SignComparison b lam gam eta e := by
  let M := signRadius b lam gam eta
  have hm : 0 < M := by
    unfold M signRadius signOpRadius
    linarith [le_abs_self (1 - b), le_abs_self b, abs_nonneg (1 - b), abs_nonneg b,
      abs_nonneg lam, abs_nonneg gam, abs_nonneg eta]
  have hs : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
      (M • 1 + Quartet.signOp b lam gam eta p).PosSemidef := by
    intro p _ hp
    have ha := Quartet.signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta) hp
    rw [← specFun_id ha, ← specFun_const ha M, ← specFun_add]
    exact specFun_posSemidef ha fun i => neg_le_iff_add_nonneg'.mp
      (signOp_lower_unconditional b lam gam eta p hp i)
  have he : 0 < M + max 0 e := add_pos_of_pos_of_nonneg hm (le_max_left _ _)
  intro δ hδ
  filter_upwards [modelBound_of_form ho (represents_sign b lam gam eta M) hs he h] with k hk
  exact hk.trans (pow_le_pow_left₀ he.le (add_le_add le_rfl (le_add_of_nonneg_right hδ.le)) k)

private theorem sign_transfer (ho : Rows6To23.OpenWordCancellationStmt)
    {b lam gam eta e z : ℝ} (h : SignComparison b lam gam eta e)
    (hz : 0 ≤ z) (he : e ≤ z) (δ : ℝ) (hd : 0 < δ) :
    OpenComboShiftMoments b lam gam eta (signRadius b lam gam eta) (z + δ) := by
  apply openComboShiftMoments_of_openWord ho
  filter_upwards [h δ hd] with k hk
  refine hk.trans (pow_le_pow_left₀ ?_ ?_ _)
  · exact add_nonneg (signRadius_nonneg ..) (add_nonneg (le_max_left ..) hd.le)
  · exact add_le_add le_rfl (add_le_add (max_le hz he) le_rfl)

abbrev Row7Comparison :=
  SignComparison row7Params.1 row7Params.2.1 row7Params.2.2.1 row7Params.2.2.2
    (Realization.edge Degree8.dilationLaw)

/-- The refined fiber test certifies scalar resolvents at this value.
The comparison with the full mixed trace remains separate. -/
abbrev Row8Comparison :=
  SignComparison row8B row8Lam row8Gam row8Eta VertexFiber.z

abbrev Row10Comparison :=
  SignComparison row10B row10Lam row10Gam row10Eta (Realization.edge Realization.semicircle)

theorem row7 (ho : Rows6To23.OpenWordCancellationStmt) (h : Row7Comparison) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) := by
  have he := Realization.model_edges_unconditional.1
  refine paleyCliqueConst_lt_of_openCombo_moments (z := (Degree8.z : ℝ))
    (b := row7Params.1) (lam := row7Params.2.1) (gam := row7Params.2.2.1)
    (eta := row7Params.2.2.2) ?_ ?_ ?_ ?_ ?_ ?_ (sign_transfer ho h ?_ he)
  all_goals norm_num [row7Params, Degree8.z]

theorem row8 (ho : Rows6To23.OpenWordCancellationStmt) (h : Row8Comparison) :
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_66195_of_openCombo_moments
    (sign_transfer ho h (by norm_num [row8Edge]) le_rfl)

theorem row10 (ho : Rows6To23.OpenWordCancellationStmt) (h : Row10Comparison) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_64180_of_openCombo_moments
    (sign_transfer ho h (by norm_num [row10Edge])
      (Realization.model_edges_unconditional.2.trans (by norm_num [Degree8.z, row10Edge])))

/-! ## Continuous chart coefficients

The sandwich and the compressed operator have continuous vertex weights.
Choose one polynomial at each tolerance, uniformly over the Hasse interval.
All powers at that tolerance use the same polynomial.
-/

open Row12AndRows911BulkMomentsPush Row12FromOpenWordBridge
open Row12TwoCopyOperatorBridge TwoCopiesRowLimitBridge
open Paley.Spectral Paley.Quartet Matrix
open Rows9And11FiniteFieldSpectralMomentBridge
open scoped Matrix

abbrev VWeight := Row12AndRows911BulkMomentsPush.Weight

def vertexWord (w : VWeight) (j : ℕ) : PolyWord :=
  let p := (exists_polynomial_near_of_continuousOn (-2) 2 w.fn w.cont
    (1 / ((j : ℝ) + 1)) (by positivity)).choose
  chebComboWord (exists_chebList_eq_poly p).choose

def pieceWord (j : ℕ) : Piece VWeight → PolyWord
  | .diag a => vertexWord a j
  | .edge a c => .mul (.mul (vertexWord a j) .edge) (vertexWord c j)
  | .mark a c => .mul (.mul (vertexWord a j) .marked₀) (vertexWord c j)
  | .two a t c => .mul (.mul (.mul (.mul (vertexWord a j) .edge)
      (vertexWord t j)) .edge) (vertexWord c j)

variable {ι : Type} [Fintype ι]

def comboWord (w : ι → ℝ × Piece VWeight) (j : ℕ) : PolyWord :=
  polyWordSum (univ.toList.map fun i => polyWordSmul (w i).1 (pieceWord j (w i).2))

private def Approx (b : ℝ) (w : ℕ → PolyWord) (A : Family) : Prop :=
  ∃ (R : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
    ∀ (j p : ℕ) [Fact p.Prime], p % 4 = 1 →
      matOpNormLe (A p) R ∧ matOpNormLe (poly b (w j) p - A p) (e j)

private theorem Approx.mul {b : ℝ} {w v : ℕ → PolyWord} {A B : Family}
    (ha : Approx b w A) (hb : Approx b v B) :
    Approx b (fun j => .mul (w j) (v j)) (fun p => A p * B p) := by
  obtain ⟨R, e, he, h⟩ := ha
  obtain ⟨S, f, hf, g⟩ := hb
  refine ⟨R * S, fun j => e j * (f j + S) + R * f j, ?_, fun j p _ hp => ?_⟩
  · simpa using (he.mul (hf.add_const S)).add (hf.const_mul R)
  obtain ⟨ha, hw⟩ := h j p hp
  obtain ⟨hb, hv⟩ := g j p hp
  refine ⟨matOpNormLe_mul ha hb, ?_⟩
  have hc : matOpNormLe (poly b (v j) p) (f j + S) := by
    simpa using matOpNormLe_add hv hb
  have hd := matOpNormLe_add (matOpNormLe_mul hw hc) (matOpNormLe_mul ha hv)
  simp only [poly, PolyWord.toChartWord, map_mul, Matrix.sub_mul, Matrix.mul_sub] at hd ⊢
  rwa [sub_add_sub_cancel] at hd

private theorem Approx.add {b : ℝ} {w v : ℕ → PolyWord} {A B : Family}
    (ha : Approx b w A) (hb : Approx b v B) :
    Approx b (fun j => .add (w j) (v j)) (fun p => A p + B p) := by
  obtain ⟨R, e, he, h⟩ := ha
  obtain ⟨S, f, hf, g⟩ := hb
  refine ⟨R + S, fun j => e j + f j, by simpa using he.add hf, fun j p _ hp => ?_⟩
  obtain ⟨ha, hw⟩ := h j p hp
  obtain ⟨hb, hv⟩ := g j p hp
  refine ⟨matOpNormLe_add ha hb, ?_⟩
  simp only [poly, PolyWord.toChartWord, map_add]
  rw [add_sub_add_comm]
  exact matOpNormLe_add hw hv

private theorem Approx.smul {b : ℝ} {w : ℕ → PolyWord} {A : Family}
    (ha : Approx b w A) (c : ℝ) :
    Approx b (fun j => polyWordSmul c (w j)) (fun p => c • A p) := by
  obtain ⟨R, e, he, h⟩ := ha
  refine ⟨|c| * R, fun j => |c| * e j, by simpa using he.const_mul |c|, fun j p _ hp => ?_⟩
  obtain ⟨ha, hw⟩ := h j p hp
  refine ⟨matOpNormLe_smul ha c, ?_⟩
  rw [poly, chartWordMat_polyWordSmul, ← smul_sub]
  exact matOpNormLe_smul hw c

private theorem approx_fixed (b : ℝ) (w : PolyWord) :
    Approx b (fun _ => w) (poly b w) := by
  refine ⟨w.opNorm b b, fun _ => 0, tendsto_const_nhds, fun _ p _ hp => ?_⟩
  obtain ⟨_, -, -, hn⟩ := PolyWord.exists_localOpenLift b b (card_zmod_mod_four p hp) w
  exact ⟨hn, by rw [sub_self]; exact matOpNormLe_zero⟩

private theorem approx_vertex (b : ℝ) (w : VWeight) :
    Approx b (vertexWord w) (fun p => w.diag (ZMod p)) := by
  let f : C(Set.Icc (-2 : ℝ) 2, ℝ) :=
    ⟨_, continuousOn_iff_continuous_domRestrict.mp w.cont⟩
  refine ⟨‖f‖, fun j => 1 / ((j : ℝ) + 1), tendsto_one_div_add_atTop_nhds_zero_nat,
    fun j p _ hp => ?_⟩
  have hv (x : localSet (ZMod p)) : vertexV (ZMod p) x ∈ Set.Icc (-2 : ℝ) 2 :=
    abs_le.mp (AppendixAL2.abs_torusVertexV_le_two (card_zmod_mod_four p hp) (localToUnit x))
  refine ⟨matOpNormLe_diagonal (norm_nonneg _) fun x =>
    ContinuousMap.norm_coe_le_norm f ⟨_, hv x⟩, ?_⟩
  let a := exists_polynomial_near_of_continuousOn (-2) 2 w.fn w.cont
    (1 / ((j : ℝ) + 1)) (by positivity)
  let l := exists_chebList_eq_poly a.choose
  change matOpNormLe (poly b (chebComboWord l.choose) p - _) _
  simp only [poly, chartWordMat_chebComboWord_eq_diag,
    Row12AndRows911BulkMomentsPush.Weight.diag, diagF, Matrix.diagonal_sub]
  refine matOpNormLe_diagonal (by positivity) fun x => ?_
  simp only [l.choose_spec.2]
  exact (a.choose_spec _ (hv x)).le

private theorem approx_piece (b : ℝ) (w : Piece VWeight) :
    Approx b (fun j => pieceWord j w) (fun p => run (ZMod p) b w) := by
  have hx : Approx b (fun _ => .edge) (fun p => localX (ZMod p)) := by
    convert approx_fixed b .edge using 1
    funext p _
    simp [poly, PolyWord.toChartWord]
  have hm : Approx b (fun _ => .marked₀) (fun p => opBb (ZMod p) b) := by
    convert approx_fixed b .marked₀ using 1
    funext p _
    simp [poly, PolyWord.toChartWord]
  have hd := approx_vertex b
  cases w with
  | diag a => exact hd a
  | edge a c => exact ((hd a).mul hx).mul (hd c)
  | two a t c => exact ((((hd a).mul hx).mul (hd t)).mul hx).mul (hd c)
  | mark a c => exact ((hd a).mul hm).mul (hd c)

private theorem approx_combo (b : ℝ) (w : ι → ℝ × Piece VWeight) :
    Approx b (comboWord w) (fun p => combo (ZMod p) b w) := by
  have aux (l : List ι) : Approx b
      (fun j => polyWordSum (l.map fun i => polyWordSmul (w i).1 (pieceWord j (w i).2)))
      (fun p => (l.map fun i => (w i).1 • run (ZMod p) b (w i).2).sum) := by
    induction l with
    | nil =>
      have h : poly b (.const 0) = (fun _ => 0 : Family) := by
        funext p _
        simp [poly, PolyWord.toChartWord]
      have h₀ := approx_fixed b (.const 0)
      rw [h] at h₀
      exact h₀
    | cons i l ih =>
      exact ((approx_piece b (w i).2).smul (w i).1).add ih
  have h := aux univ.toList
  simp only [Finset.sum_map_toList] at h
  exact h

def reversed : PolyWord → PolyWord
  | .mul u v => .mul (reversed v) (reversed u)
  | .add u v => .add (reversed u) (reversed v)
  | w => w

private theorem reverse_eval {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (b : ℝ) (w : PolyWord) :
    poly b (reversed w) p = (poly b w p)ᵀ := by
  have hq := card_zmod_mod_four p hp
  unfold poly
  induction w with
  | const => simp [reversed, PolyWord.toChartWord, Algebra.algebraMap_eq_smul_one]
  | edge => simpa [reversed, PolyWord.toChartWord] using (localX_isSymm hq).eq.symm
  | marked₀ | marked₁ =>
    simpa [reversed, PolyWord.toChartWord] using (opBb_isSymm hq b).eq.symm
  | cheb => simp [reversed, PolyWord.toChartWord, chartWordMat_chebVertexWord, chartCheb, diagF]
  | add u v hu hv =>
    simp only [reversed, PolyWord.toChartWord, map_add, hu, hv, Matrix.transpose_add]
  | mul u v hu hv =>
    simp only [reversed, PolyWord.toChartWord, map_mul, hu, hv, Matrix.transpose_mul]

def symmetrize (w : PolyWord) := polyWordSmul (1 / 2) (.add w (reversed w))

private theorem sym_eval {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (b : ℝ) (w : PolyWord) :
    poly b (symmetrize w) p = (1 / 2 : ℝ) • (poly b w p + (poly b w p)ᵀ) := by
  rw [← reverse_eval hp]
  simp only [symmetrize, poly, chartWordMat_polyWordSmul, PolyWord.toChartWord, map_add]

private theorem upper {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (ha : A.IsHermitian) {M : ℝ} (hm : ∀ i, ha.eigenvalues i ≤ M) :
    (M • 1 - A).PosSemidef := by
  rw [sub_eq_add_neg, ← specFun_id ha, ← specFun_const ha M, ← specFun_neg, ← specFun_add]
  exact specFun_posSemidef ha fun i => sub_nonneg.mpr (hm i)

private theorem sym_upper {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {A : ChartMat (ZMod p)} (ha : A.IsHermitian) {b δ : ℝ} {w : PolyWord}
    (h : matOpNormLe (poly b w p - A) δ) :
    (δ • 1 - (poly b (symmetrize w) p - A)).PosSemidef := by
  have hs : (poly b (symmetrize w) p).IsHermitian := by
    rw [sym_eval hp, isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_add,
      transpose_transpose, add_comm]
  have hh : matOpNormLe (poly b (symmetrize w) p - A) δ := by
    have ht := matOpNormLe_transpose h
    rw [transpose_sub, (isHermitian_iff_isSymm.mp ha).eq] at ht
    have he := matOpNormLe_smul (matOpNormLe_add h ht) (1 / 2 : ℝ)
    rw [sym_eval hp, show (1 / 2 : ℝ) • (poly b w p + (poly b w p)ᵀ) - A =
      (1 / 2 : ℝ) • (poly b w p - A + ((poly b w p)ᵀ - A)) by module]
    exact matOpNormLe_mono he (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
  exact upper (hs.sub ha) fun i =>
    (abs_le.mp (QuartetFreeMoments.abs_eigenvalue_le_of_matOpNormLe _ hh i)).2

def majorant (M δ : ℝ) (w : PolyWord) : PolyWord :=
  polyWordSub (.const (M + δ)) (symmetrize w)

open Rows9And11And12HigherMomentTailPush

private theorem sector_le {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {A : ChartMat (ZMod p)} (ha : A.IsHermitian) (hs : Equivariant A)
    {M : ℝ} (hm : ∀ i, ha.eigenvalues i ≤ M) (j : Sector) {k : ℕ} (hk : 0 < k) :
    normTrace ((sector j p * (M • 1 + -A)) ^ k) ≤ normTrace ((M • 1 - A) ^ k) := by
  have hq := card_zmod_mod_four p hp
  rw [Rows9And11And12HigherMomentTailPush.sector, shifted_sum hq hs ha j M hk,
    normTrace_shift_pow ha, ← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  exact mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr (hm i)) _) (share_mem hq ha j i).2

private theorem trace_majorant {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {A : ChartMat (ZMod p)} (ha : A.IsHermitian) {b M δ : ℝ} {w : PolyWord}
    (hm : ∀ i, ha.eigenvalues i ≤ M) (h : matOpNormLe (poly b w p - A) δ) (k : ℕ) :
    normTrace ((M • 1 - A) ^ k) ≤ normTrace (poly b (majorant M δ w) p ^ k) := by
  have he : poly b (majorant M δ w) p - (M • 1 - A) =
      δ • 1 - (poly b (symmetrize w) p - A) := by
    simp only [poly, majorant, chartWordMat_polyWordSub, PolyWord.toChartWord, AlgHom.commutes]
    rw [Algebra.algebraMap_eq_smul_one, add_smul]
    abel
  have hg := sym_upper hp ha h
  rw [← he] at hg
  exact div_le_div_of_nonneg_right
    (CliqueBocaFrameBridge.trace_pow_le_of_loewner_le (upper ha hm) hg k) (Nat.cast_nonneg _)

/-- The remaining model question for continuous weights. At arbitrarily fine
approximations, the upper edge of the shifted model is at most M plus half the
tolerance. The extra quarter covers the one-sided polynomial approximation.
There are no prime fields or spectral tails in this hypothesis. -/
def LowerComparison (b : ℝ) (w : ℕ → PolyWord) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop, ∃ᶠ j : ℕ in atTop,
    ModelBound (compileWord b (majorant M (ε / 4) (w j))) (M + ε / 2)

/-- The form version of the lower edge test requires only the action on powers. -/
def LowerForms (b : ℝ) (w : ℕ → PolyWord) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop, ∃ᶠ j : ℕ in atTop,
    FormBound (compileWord b (majorant M (ε / 4) (w j))) (M + ε / 2)

private theorem lower_of_forms (ho : Rows6To23.OpenWordCancellationStmt)
    {A : Family} {b : ℝ} {w : ℕ → PolyWord} (h : Approx b w A)
    (hf : LowerForms b w) : LowerComparison b w := by
  obtain ⟨R, e, he, hw⟩ := h
  intro ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop R, hf ε hε]
    with M hM hr hj
  apply (hj.and_eventually (he.eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))).mono
  rintro j ⟨hf, he'⟩
  refine modelBound_of_form ho (represents_poly b _) ?_ (by positivity) hf
  intro p _ hp
  obtain ⟨hn, hd⟩ := hw j p hp
  have hu := matOpNormLe_add hd hn
  rw [sub_add_cancel] at hu
  have hs := sym_upper hp (isHermitian_zero (n := Spectral.localSet (ZMod p)) (α := ℝ))
    (b := b) (w := w j) (δ := M + ε / 4) (by
      rw [sub_zero]
      exact matOpNormLe_mono hu (by linarith))
  rw [sub_zero] at hs
  simpa only [poly, majorant, chartWordMat_polyWordSub, PolyWord.toChartWord,
    Algebra.algebraMap_eq_smul_one, map_smul, map_one] using hs

private theorem rescale {M ε D L : ℝ} (hM : 0 ≤ M) (he : 0 < ε) (hd : 0 < D)
    (hl : D / (M + ε) ≤ L) (k p : ℕ) :
    (M + ε / 2) ^ k + D ^ k / Real.sqrt p ≤
      (M + ε) ^ k * (((M + ε / 2) / (M + ε)) ^ k + L ^ k / Real.sqrt p) := by
  have hs : 0 < M + ε := by positivity
  calc
    _ = (M + ε) ^ k * (((M + ε / 2) / (M + ε)) ^ k +
        (D / (M + ε)) ^ k / Real.sqrt p) := by
      rw [div_pow, div_pow, mul_add, mul_div_cancel₀ _ (pow_ne_zero k hs.ne'),
        ← mul_div_assoc, mul_div_cancel₀ _ (pow_ne_zero k hs.ne')]
    _ ≤ _ := by gcongr

private theorem tests {A : Family} {b : ℝ} {w : ℕ → PolyWord}
    (ho : Rows6To23.OpenWordCancellationStmt) (h : Approx b w A)
    (hs : Symmetry A) (ha : ∀ p [Fact p.Prime], p % 4 = 1 → (A p).IsHermitian)
    (hc : LowerComparison b w) : Tests A := by
  obtain ⟨R, e, he, hw⟩ := h
  intro i
  left
  intro ε hε
  obtain ⟨M, hM, hm, hj⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_ge_atTop R).and (hc ε hε))).exists
  obtain ⟨j, hbound, he'⟩ := (hj.and_eventually
    (he.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))).exists
  let v := majorant M (ε / 4) (w j)
  obtain ⟨D, hd, hd'⟩ := moment_comparison ho (represents_poly b v)
  let r := (M + ε / 2) / (M + ε)
  let K := max 1 (2 / -Real.log r)
  have hk : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨M, r, max 1 (D / (M + ε)), K, hM, by unfold r; positivity,
    (div_lt_one (by positivity)).mpr (by linarith), le_max_left .., le_max_right .., ?_⟩
  filter_upwards [eventually_ge_atTop 40, (order_grows hk).eventually hbound]
    with p hp hb
  intro inst hp4
  let k := orderAt K p
  have hk0 : 0 < k := Nat.ceil_pos.mpr (mul_pos hk (Real.log_pos (one_lt_log_of_forty_le hp)))
  obtain ⟨hn, herr⟩ := hw j p hp4
  have hh := ha p hp4
  have hu : ∀ t, hh.eigenvalues t ≤ M := fun t =>
    (abs_le.mp (QuartetFreeMoments.abs_eigenvalue_le_of_matOpNormLe hh hn t)).2.trans hm
  refine ⟨hh, hu, (sector_le hp4 hh (hs p hp4) hu i hk0).trans
    ((trace_majorant hp4 hh hu (matOpNormLe_mono herr he') k).trans ?_)⟩
  have h₁ := (abs_le.mp (hd' p hp hp4 k hk0.ne')).2
  have h₂ : modelMoment (compileWord b v) k ≤ (M + ε / 2) ^ k := hb
  refine le_trans ?_ (rescale hM hε hd (le_max_right 1 _) k p)
  exact (sub_le_iff_le_add'.mp h₁).trans (add_le_add h₂ le_rfl)

open WeightedInverse Row12IndependentMarkBridge

def sandwichWord (t : WeightedInverse.Test) (j : ℕ) :=
  polyWordSmul (-1) (comboWord (faceTerms t) j)

theorem sandwich_tests (ho : Rows6To23.OpenWordCancellationStmt)
    (t : WeightedInverse.Test) (b : ℝ)
    (h : LowerComparison b (sandwichWord t)) : Tests (negativeSandwich t b) := by
  refine tests ho ?_ (fun _ _ hp π =>
    (sandwich_equivariant (by simpa using hp) t b π).neg_right) ?_ h
  · obtain ⟨R, e, he, hw⟩ := (approx_combo b (faceTerms t)).smul (-1)
    refine ⟨R, e, he, fun j p _ hp => ?_⟩
    have hh := hw j p hp
    simp only [neg_one_smul] at hh
    rw [negativeSandwich, face_expansion]
    exact hh
  · intro p _ hp
    exact (isHermitian_iff_isSymm.mpr
      (finiteSandwichOp_isSymm (card_zmod_mod_four p hp) t b)).neg

theorem compressed_tests (ho : Rows6To23.OpenWordCancellationStmt) (b : ℝ)
    (h : LowerComparison b (comboWord chartTerms)) : Tests (compressed b) := by
  refine tests ho ?_ (fun _ _ hp => chart_equivariant (by simpa using hp) b)
    (fun p _ hp => chartCompressed_isHermitian (card_zmod_mod_four p hp) chartShift b) h
  obtain ⟨R, e, he, hw⟩ := approx_combo b chartTerms
  refine ⟨R, e, he, fun j p _ hp => ?_⟩
  rw [compressed, chart_expansion (card_zmod_mod_four p hp)]
  exact hw j p hp

theorem sandwich_bulkTail (ho : Rows6To23.OpenWordCancellationStmt)
    (t : WeightedInverse.Test) (b : ℝ) (h : LowerComparison b (sandwichWord t)) :
    BulkTail (negativeSandwich t b) :=
  sandwich_bulk t b (sandwich_tests ho t b h)

theorem compressed_bulkTail (ho : Rows6To23.OpenWordCancellationStmt) (b : ℝ)
    (h : LowerComparison b (comboWord chartTerms)) : BulkTail (compressed b) :=
  compressed_bulk b (compressed_tests ho b h)

abbrev Row9Comparison := LowerComparison WeightedTree.b' (sandwichWord WeightedInverse.weighted)

abbrev Row11Comparison := LowerComparison Degree8.b' (sandwichWord semiweight)

def Row12Comparison := ∃ b : ℝ, LowerComparison b (comboWord chartTerms)

open scoped RealInnerProductSpace

/-- A comparison of quadratic forms on the vectors generated by the shifted
polynomial. The Gram identity fixes their normalization. The inequality only
asks for the unshifted lower form up to the polynomial approximation error. -/
def FormComparison {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℝ) (w : ℕ → PolyWord) (Q : E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop, ∃ᶠ j : ℕ in atTop,
    let L := compileWord b (majorant M (ε / 4) (w j))
    ∃ v : ℕ → E, (∀ i k, ⟪v i, v k⟫ = modelMoment L (i + k)) ∧
      ∀ n, modelMoment L (2 * n + 1) + Q (v n) ≤ (M + ε / 2) * ‖v n‖ ^ 2

theorem lowerForms_of_comparison {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : ℝ} {w : ℕ → PolyWord} {Q : E → ℝ} (h : FormComparison b w Q)
    (hq : ∀ x, 0 ≤ Q x) : LowerForms b w := by
  intro ε hε
  filter_upwards [h ε hε] with M hm
  apply hm.mono
  rintro j ⟨v, hv, hu⟩ n
  have he := hu n
  rw [← real_inner_self_eq_norm_sq, hv, ← two_mul] at he
  exact (le_add_of_nonneg_right (hq (v n))).trans he

open Realization

abbrev Row9TreeForms :=
  FormComparison WeightedTree.b' (sandwichWord WeightedInverse.weighted)
    (fun x : H cubicLaw => ⟪x, (-weightedFaceTest.sandwich (Z cubicLaw) (Xlift cubicLaw)
      weightedB WeightedInverse.weighted.z WeightedInverse.weighted.lam
      (weightedData.g / (weightedData.D : ℝ))) x⟫)

abbrev Row11TreeForms :=
  FormComparison Degree8.b' (sandwichWord semiweight)
    (fun x : H semicircle => ⟪x, (-semiweightFaceTest.sandwich (Z semicircle) (Xlift semicircle)
      semiweightB semiweight.z semiweight.lam (semiweightData.g / (semiweightData.D : ℝ))) x⟫)

set_option maxRecDepth 4096 in
theorem row9Comparison_of_tree (ho : Rows6To23.OpenWordCancellationStmt)
    (h : Row9TreeForms) : Row9Comparison :=
  lower_of_forms ho (w := sandwichWord WeightedInverse.weighted)
    ((approx_combo WeightedTree.b' (faceTerms WeightedInverse.weighted)).smul (-1))
    (lowerForms_of_comparison (E := H cubicLaw) h weighted_sandwich_posOp_unconditional)

set_option maxRecDepth 4096 in
theorem row11Comparison_of_tree (ho : Rows6To23.OpenWordCancellationStmt)
    (h : Row11TreeForms) : Row11Comparison :=
  lower_of_forms ho (w := sandwichWord semiweight)
    ((approx_combo Degree8.b' (faceTerms semiweight)).smul (-1))
    (lowerForms_of_comparison (E := H semicircle) h semiweight_sandwich_posOp_unconditional)

theorem row12Comparison_of_forms (ho : Rows6To23.OpenWordCancellationStmt) {b : ℝ}
    (h : LowerForms b (comboWord chartTerms)) : Row12Comparison :=
  ⟨b, lower_of_forms ho (approx_combo b chartTerms) h⟩

/-! ## Two copies

Here the tree acts on `K` and the vertex pencil acts on four copies of `E`.
Keeping the two spaces separate allows the final compression to a single copy.
The outer compression uses the certified integral of the vertex pencil.
-/

def vertexMean : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ∫ t in (-2 : ℝ)..2, fiveCertQ t i j * Quartet.semicircleDensity t

theorem vertexMean_le : (fiveCertR - vertexMean).PosSemidef := by
  have h := fiveCert_integral_posDef.add_posSemidef
    (PosSemidef.one.smul fiveCertSlack_pos.le)
  rw [sub_add_cancel] at h
  exact h.posSemidef

section TwoCopies

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The representation data needed to apply the two projections.
The inner comparison concerns the inverse of the tree precision. The second
compression is an identity for the pencil itself, before inversion. -/
structure TwoCopyData (E K : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  P₁ : E →L[ℝ] E
  P₂ : E →L[ℝ] E
  left : OrthoProj P₁
  right : OrthoProj P₂
  cover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫
  A : K → K
  S : K → K
  symm : SymOp A
  pos : PosOp A
  inv : ∀ x, A (S x) = x
  F : Column 4 E → K
  adj : K → Column 4 E
  dual : ∀ x y, ⟪F x, y⟫ = ⟪x, adj y⟫
  inner : ∀ x, let w := diagAct P₁ x
    ⟪F w, S (F w)⟫ ≤ ⟪w, matrixLift fiveCertR⁻¹ w⟫
  Q : Column 4 E → Column 4 E
  U : Column 4 E → Column 4 E
  qs : SymOp Q
  qp : PosOp Q
  qu : ∀ x, Q (U x) = x
  outer : ∀ x, let w := diagAct P₂ x
    ⟪w, Q w⟫ = ⟪w, matrixLift vertexMean w⟫

/-- The quadratic form of the tree precision minus the pullback of
`R - R Q⁻¹ R`. -/
def twoCopyForm (d : TwoCopyData E K) (x : K) : ℝ :=
  let v := d.adj x
  let z := matrixLift fiveCertR v
  ⟪x, d.A x⟫ - (⟪v, z⟫ - ⟪z, d.U z⟫)

private theorem outer_bound (d : TwoCopyData E K) (v : Column 4 E) :
    let z := matrixLift fiveCertR v
    ⟪v, matrixLift fiveCertR (diagAct d.P₂ v)⟫ ≤ ⟪z, d.U z⟫ := by
  intro z
  let w := diagAct d.P₂ v
  have hw : ⟪w, d.Q w⟫ ≤ ⟪w, z⟫ := by
    have hh : ⟪w, matrixLift fiveCertR w⟫ = ⟪w, z⟫ := by
      unfold w z
      rw [← matrixLift_comm, ← diagAct_symm d.right.symm, diagAct_idem d.right]
    exact (d.outer v).trans_le ((matrixLift_le vertexMean_le w).trans_eq hh)
  have hp := d.qp (d.U z - w)
  have he : d.Q (d.U z - w) = z - d.Q w := by
    apply ext_inner_left ℝ
    intro x
    rw [← d.qs, inner_sub_right, d.qs, d.qu, d.qs, inner_sub_right]
  rw [he, inner_sub_left, inner_sub_right, inner_sub_right, ← d.qs, d.qu,
    real_inner_comm w z, real_inner_comm z (d.U z)] at hp
  rw [← matrixLift_symm fiveCertR_posDef.isHermitian, real_inner_comm]
  change ⟪w, z⟫ ≤ _
  linarith only [hp, hw]

theorem twoCopyForm_nonneg (d : TwoCopyData E K) (x : K) : 0 ≤ twoCopyForm d x := by
  have h := first_projection_bound d.left fiveCertR_posDef.inv d.symm d.pos d.inv
    d.dual d.inner x
  rw [nonsing_inv_nonsing_inv _
    (fiveCertR.isUnit_iff_isUnit_det.mp fiveCertR_posDef.isUnit)] at h
  have hc := (matrixLift_mono fiveCertR_posDef.posSemidef d.cover (d.adj x)).trans h
  have he (v : Column 4 E) : matrixLift fiveCertR (diagAct (1 - d.P₂) v) =
      matrixLift fiveCertR v - matrixLift fiveCertR (diagAct d.P₂ v) := by
    ext
    simp [matrixLift, diagAct, smul_sub, Finset.sum_sub_distrib]
  rw [he, inner_sub_right] at hc
  exact sub_nonneg.mpr ((sub_le_sub_left (outer_bound d (d.adj x)) _).trans hc)

theorem row12Comparison_of_twoCopies (ho : Rows6To23.OpenWordCancellationStmt)
    {b : ℝ} (d : TwoCopyData E K) (lift : E →ₗ[ℝ] K)
    (h : FormComparison b (comboWord chartTerms) (fun x => twoCopyForm d (lift x))) :
    Row12Comparison :=
  row12Comparison_of_forms ho (lowerForms_of_comparison h fun _ => twoCopyForm_nonneg d _)

end TwoCopies

theorem row9 (ho : Rows6To23.OpenWordCancellationStmt) (h : Row9Comparison) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  row9_of_bulkTail (sandwich_bulkTail ho WeightedInverse.weighted WeightedTree.b' h)

theorem row11 (ho : Rows6To23.OpenWordCancellationStmt) (h : Row11Comparison) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  row11_of_bulkTail (sandwich_bulkTail ho semiweight Degree8.b' h)

theorem row12 (ho : Rows6To23.OpenWordCancellationStmt) (h : Row12Comparison) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  obtain ⟨b, hb⟩ := h
  exact row12_of_bulkTail (compressed_bulkTail ho b hb)

end Paley.FreeProb.Rows7To12FromOpenWordCascadePush

end
