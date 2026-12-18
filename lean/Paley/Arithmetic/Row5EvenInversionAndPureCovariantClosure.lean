/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5OddInversionCovarianceClosure
public import Paley.Arithmetic.Toolkit.MellinMultiStep
public import Paley.Arithmetic.Toolkit.S3AndMCChiStep
import Mathlib.Tactic

/-!
# Even inversion in Row 5

Dilation covariance determines every diagonal entry from the entry at one.
The character twist can therefore be absorbed into the first mask bit.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic

open Paley.FreeProb Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed Row5TwoUCollapse
open AppendixAAdmissible AppendixAL2 AppendixAMellinStep Row5OddInversionCovarianceClosure
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Polynomial.Chebyshev LegendreSymPower

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {c : Bool} {A : Matrix Kˣ Kˣ ℝ} {M : ℝ}

namespace Row5OddInversionCovarianceClosure

abbrev signBit (b : Bool) (x : Kˣ) := twist b x

theorem Cov.diag_eq (ha : Cov false c A) (x : Kˣ) : A x x = signBit c x * A 1 1 := by
  simpa [scale, signBit] using ha 1 1 x

end Row5OddInversionCovarianceClosure

namespace Row5EvenInversionAndPureCovariantClosure

theorem trace_diagonal_mul_of_dilCov (ha : Cov false c A) (h : Kˣ → ℝ) :
    (Matrix.diagonal h * A).trace = A 1 1 * ∑ x, h x * signBit c x := by
  rw [Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, ha.diag_eq]
  ring

theorem sum_units_quadChar_eq_zero (hq : Fintype.card K % 4 = 1) :
    ∑ x : Kˣ, (quadraticChar K (x : K) : ℝ) = 0 :=
  Row5ResidualSingleMellin.sum_units_quadraticChar hq

theorem sum_units_one_sub_eq_neg_one (hq : Fintype.card K % 4 = 1) :
    ∑ x : Kˣ, (quadraticChar K (1 - (x : K)) : ℝ) = -1 := by
  simpa [maskVal] using AppendixAMellinMulti.sum_maskVal_d1 hq false

theorem sum_units_mul_one_sub_eq_neg_one (hq : Fintype.card K % 4 = 1) :
    ∑ x : Kˣ, (quadraticChar K (x : K) : ℝ) * (quadraticChar K (1 - (x : K)) : ℝ) = -1 :=
  AppendixAMellinMulti.sum_maskVal_d1 hq true

private theorem absorb (a b d : Bool) (x : Kˣ) :
    maskVal K a b x * signBit d x = maskVal K (xor a d) b x := by
  unfold maskVal
  rw [mul_right_comm]
  congr 1
  cases a <;> cases d <;> first | exact quadraticChar_mul_self_unit _ x.ne_zero |
    simp [signBit, twist]

theorem abs_sum_units_mask_d1_mul_signBit (hq : Fintype.card K % 4 = 1) (a d : Bool) :
    |∑ x : Kˣ, maskVal K a true x * signBit d x| = 1 := by
  simp_rw [absorb]
  rw [AppendixAMellinMulti.sum_maskVal_d1 hq, abs_neg, abs_one]

theorem abs_trace_mask_d1_mul_dilCov_le (hq : Fintype.card K % 4 = 1) (a : Bool)
    (ha : Cov false c A) (hn : Quartet.matOpNormLe A M) :
    |(maskMat K a true * A).trace| ≤ M := by
  rw [maskMat, trace_diagonal_mul_of_dilCov ha, abs_mul,
    abs_sum_units_mask_d1_mul_signBit hq, mul_one]
  exact AppendixAColumnL2.abs_diag_le_of_matOpNormLe hn 1

theorem trace_mask_d0_mul_dilCov_eq_zero (hq : Fintype.card K % 4 = 1) {a : Bool}
    (ha : Cov false c A) (h : xor a c = true) : (maskMat K a false * A).trace = 0 := by
  rw [maskMat, trace_diagonal_mul_of_dilCov ha]
  simp_rw [absorb, h]
  simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one,
    sum_units_quadChar_eq_zero hq, mul_zero]

theorem confTorusOp_mulVec_mulChar (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) (x : Kˣ) :
    ∑ y : Kˣ, (confTorusOp K x y : ℂ) * η (y : K) =
      ((Real.sqrt (Fintype.card K))⁻¹ : ℝ) *
        (∑ u : Kˣ, (quadraticChar K (1 - (u : K)) : ℂ) * η (u : K)) *
        ((quadraticChar K (x : K) : ℂ) * η (x : K)) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft x).symm _ _ ?_
  intro y
  obtain ⟨u, rfl⟩ := (Equiv.mulLeft x).surjective y
  rw [Equiv.symm_apply_apply, show Equiv.mulLeft x u = x * u from rfl,
    AppendixASheaf.confTorusOp_apply hq,
    Units.val_mul, ← mul_one_sub (x : K) (u : K)]
  push_cast
  simp only [map_mul, Int.cast_mul]
  ring

local notation "q" => (Fintype.card K : ℝ)

private theorem puncture_le (k : ℕ) (t : ℝ) (ht : |t| ≤ 1 / 2) :
    |(U ℝ k).eval t| ≤ 2 := by
  let θ := Real.arccos t
  have hc : Real.cos θ = t := Real.cos_arccos (by linarith [abs_le.mp ht |>.1])
    (by linarith [abs_le.mp ht |>.2])
  have he := Real.sin_sq_add_cos_sq θ
  rw [hc] at he
  have hs : 1 / 2 ≤ |Real.sin θ| := by
    nlinarith [sq_abs t, abs_nonneg t, sq_abs (Real.sin θ), abs_nonneg (Real.sin θ)]
  have h := U_real_cos θ k
  rw [hc] at h
  have hb := Real.abs_sin_le_one (((k : ℤ) + 1 : ℝ) * θ)
  rw [← h, abs_mul] at hb
  nlinarith [abs_nonneg ((U ℝ k).eval t)]

private theorem ordinary_sum (hq : Fintype.card K % 4 = 1) (k : ℕ) (hk : 1 ≤ k)
    (a b : Bool) :
    |∑ x : Kˣ, (U ℝ k).eval (legendreV K x / 2) * maskVal K a b x| ≤
      (k + 1 : ℝ) * Real.sqrt q + 2 := by
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  simp_rw [AppendixAS3.maskVal_eq_maskFun]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : Kˣ))]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [AppendixAS3.sum_units_erase_one
      (fun z : K => (U ℝ k).eval (legendreV K z / 2) * AppendixAS3.maskFun a b z)]
    exact AppendixAS3.abs_sum_chebyshev_maskFun_le hq k hk a b
  · rw [abs_mul, Units.val_one, AppendixASheaf.legendreV_one]
    have hs : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by
      exact_mod_cast (Fintype.one_lt_card (α := K)).le)
    have ht : |(-1 / Real.sqrt q) / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_div, abs_neg, abs_one, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr
      exact (div_le_one (by linarith)).mpr hs
    simpa using mul_le_mul (puncture_le k _ ht) (AppendixAS3.abs_maskFun_le a b (1 : K))
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)

theorem abs_trace_ordinary_mul_dilCov_le (hq : Fintype.card K % 4 = 1) (k : ℕ) (hk : 1 ≤ k)
    (a b : Bool) (ha : Cov false c A) (hn : Quartet.matOpNormLe A M) :
    |(ordinaryOp K (k + 1) * maskMat K a b * A).trace| ≤
      M * ((k + 1 : ℝ) * Real.sqrt q + 2) := by
  rw [ordinaryOp, maskMat, Matrix.diagonal_mul_diagonal, trace_diagonal_mul_of_dilCov ha,
    abs_mul]
  refine mul_le_mul (AppendixAColumnL2.abs_diag_le_of_matOpNormLe hn 1) ?_ (abs_nonneg _) hn.1
  simp only [Nat.add_sub_cancel, AppendixASheaf.torusVertexV_eq_legendreV hq, mul_assoc, absorb]
  exact ordinary_sum hq k hk _ _

def d1Bit : OpenLetter → Bool
  | .det (.mask _ b) => b
  | _ => false

def degrees (w : OpenPath) : List ℕ :=
  w.filterMap fun s => match s with
    | .ordinary d => some d
    | _ => none

/-- A diagonal block followed by an even-inversion word. With no ordinary letter we
require odd second-mask parity or a pure word with odd character parity. -/
def EvenCore (w : OpenPath) : Prop :=
  ∃ m a : OpenPath, w = m ++ a ∧ (∀ s ∈ m, IsDiagLetter s) ∧
    (∀ s ∈ a, IsOddInvDilationLetter s) ∧ parity invBit a = false ∧
    ((degrees m = [] ∧ (parity d1Bit m = true ∨
      ((∀ s ∈ m, IsOddInvDilationLetter s) ∧ parity charBit (m ++ a) = true))) ∨
      ∃ k : ℕ, 1 ≤ k ∧ degrees m = [k + 1])

/-- Cyclic cuts are allowed before and after an unrestricted deterministic rewrite. -/
def IsEvenInversionCovPath : OpenPath → Prop :=
  RotClosure fun w => ∃ (x y : OpenPath) (g g' : List DetLetter) (n : ℕ),
    w = x ++ g.map OpenLetter.det ++ y ∧ CollapseSteps n g g' ∧
      RotClosure EvenCore (x ++ g'.map OpenLetter.det ++ y)

private theorem parity_append (f : OpenLetter → Bool) (x y : OpenPath) :
    parity f (x ++ y) = xor (parity f x) (parity f y) := by
  induction x with
  | nil => simp [parity]
  | cons s x ih =>
    change xor (f s) (parity f (x ++ y)) = xor (xor (f s) (parity f x)) _
    rw [ih, Bool.xor_assoc]

private def factor (K : Type) [Field K] [Fintype K] [DecidableEq K] (x : Kˣ) (d : ℕ) :=
  (U ℝ ((d - 1 : ℕ) : ℤ)).eval (legendreV K x / 2)

private theorem block (hq : Fintype.card K % 4 = 1) {m : OpenPath}
    (hm : ∀ s ∈ m, IsDiagLetter s) :
    ∃ f : Kˣ → ℝ, evalOpenPath K hq m = Matrix.diagonal f ∧
      ∀ x : Kˣ, (x ≠ 1 ∨ parity d1Bit m = true ∨ (∀ s ∈ m, IsOddInvDilationLetter s)) →
        f x = ((degrees m).map (factor K x)).prod *
          maskVal K (parity charBit m) (parity d1Bit m) x := by
  induction m with
  | nil => exact ⟨1, by simp, by simp [degrees, parity, maskVal]⟩
  | cons s m ih =>
    obtain ⟨f, he, hf⟩ := ih fun t ht => hm t (by simp [ht])
    have hs := hm s List.mem_cons_self
    match s with
    | .ordinary d =>
      refine ⟨fun x => factor K x d * f x, ?_, ?_⟩
      · simp [evalOpenPath, he, evalOpenLetter, ordinaryOp, Matrix.diagonal_mul_diagonal,
          AppendixASheaf.torusVertexV_eq_legendreV hq, factor]
      · intro x hx
        dsimp only
        simp [parity, d1Bit, IsOddInvDilationLetter] at hx
        rw [hf x (hx.imp_right Or.inl)]
        simp [degrees, parity, d1Bit, charBit, mul_assoc]
    | .det (.mask a b) =>
      refine ⟨fun x => maskVal K a b x * f x, ?_, ?_⟩
      · simp [evalOpenPath, he, evalOpenLetter, evalDetLetter, maskMat,
          Matrix.diagonal_mul_diagonal]
      · intro x hx
        dsimp only
        have hbit : charBit (.det (.mask a b)) = a := by cases a <;> rfl
        rw [show parity charBit (.det (.mask a b) :: m) = xor a (parity charBit m) by
          unfold parity; rw [List.foldr_cons, hbit]]
        change _ = ((degrees m).map (factor K x)).prod *
          maskVal K (xor a (parity charBit m)) (xor b (parity d1Bit m)) x
        by_cases h : x = 1
        · subst x
          cases b
          · have ht : (1 : Kˣ) ≠ 1 ∨ parity d1Bit m = true ∨
                (∀ s ∈ m, IsOddInvDilationLetter s) := by
              simpa [parity, d1Bit, IsOddInvDilationLetter] using hx
            rw [hf 1 ht]
            simp [maskVal]
          · have ht : parity d1Bit m = false := by
              simpa [parity, d1Bit, IsOddInvDilationLetter] using hx
            simp [ht, maskVal]
        rw [hf x (.inl h), mul_left_comm]
        simp only [AppendixAS3.maskVal_eq_maskFun, AppendixAS3.maskFun_mul x.ne_zero
          (show (x : K) ≠ 1 from fun e => h (Units.ext e))]
    | .mellin .. | .det .confStep | .det (.perm _) => contradiction

private theorem norm_diag {m : OpenPath} (hm : ∀ s ∈ m, IsDiagLetter s) :
    openPathNormBound m = ((degrees m).map fun d => ((max d 1 : ℕ) : ℝ)).prod := by
  induction m with
  | nil => rfl
  | cons s m ih =>
    have hs := hm s List.mem_cons_self
    specialize ih fun t ht => hm t (by simp [ht])
    match s with
    | .ordinary d =>
      change openLetterNormBound (.ordinary d) * openPathNormBound m = _
      rw [ih]
      rfl
    | .det (.mask a b) =>
      change (1 : ℝ) * openPathNormBound m = _
      rw [one_mul, ih]
      rfl
    | .mellin .. | .det .confStep | .det (.perm _) => contradiction

private theorem mask_trace (hq : Fintype.card K % 4 = 1) {m a : OpenPath}
    (hm : ∀ s ∈ m, IsDiagLetter s) (ha : ∀ s ∈ a, IsOddInvDilationLetter s)
    (hi : parity invBit a = false) (hd : degrees m = [])
    (hp : parity d1Bit m = true ∨
      ((∀ s ∈ m, IsOddInvDilationLetter s) ∧ parity charBit (m ++ a) = true)) :
    |(evalOpenPath K hq (m ++ a)).trace| ≤ openPathNormBound a := by
  obtain ⟨f, he, hf⟩ := block hq hm
  have hc := cov_path hq ha
  rw [hi] at hc
  have hn := matOpNormLe_evalOpenPath_uncond hq a
  have h : f = maskVal K (parity charBit m) (parity d1Bit m) := by
    funext x
    simpa [hd] using hf x (.inr (hp.imp_right And.left))
  rw [evalOpenPath_append, he, h, ← maskMat]
  cases hb : parity d1Bit m with
  | true => exact abs_trace_mask_d1_mul_dilCov_le hq _ hc hn
  | false =>
    rw [trace_mask_d0_mul_dilCov_eq_zero hq hc (by
      rw [← parity_append]; exact (hp.resolve_left (by simp [hb])).2), abs_zero]
    exact hn.1

private theorem norm_append (x y : OpenPath) :
    openPathNormBound (x ++ y) = openPathNormBound x * openPathNormBound y := by
  simp [openPathNormBound]

theorem abs_openPathNormTrace_evenCore_le (hq : Fintype.card K % 4 = 1) {w : OpenPath}
    (hw : EvenCore w) :
    |openPathNormTrace K hq w| ≤ 4 * openPathNormBound w / Real.sqrt q := by
  obtain ⟨m, a, rfl, hm, ha, hi, hp⟩ := hw
  have hn := matOpNormLe_evalOpenPath_uncond hq a
  have h0 := hn.1
  have hs : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by
    exact_mod_cast (Fintype.one_lt_card (α := K)).le)
  have hq2 : (2 : ℝ) ≤ q := by
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  rw [openPathNormTrace, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card Kˣ),
    norm_append, norm_diag hm]
  rcases hp with ⟨hd, hb⟩ | ⟨k, hk, hd⟩
  · simp only [hd, List.map_nil, List.prod_nil, one_mul]
    refine (div_le_div_of_nonneg_right (mask_trace hq hm ha hi hd hb)
      (by positivity : (0 : ℝ) ≤ Fintype.card Kˣ)).trans ?_
    exact (div_le_div_of_nonneg_left h0 (by positivity) (sqrt_card_le_card_units hq)).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨f, he, hf⟩ := block hq hm
  have hc := cov_path hq ha
  rw [hi] at hc
  have hm' : openPathNormBound m = (k + 1 : ℝ) := by simp [norm_diag hm, hd]
  rw [← norm_diag hm, hm', evalOpenPath_append, he, trace_diagonal_mul_of_dilCov hc, abs_mul]
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have hb : |∑ x, f x * signBit (parity charBit a) x| ≤
      (k + 1 : ℝ) * (Real.sqrt q + 1) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : Kˣ)), mul_add, mul_one]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine le_trans (le_of_eq (congrArg abs ?_))
        (AppendixAS3.abs_sum_chebyshev_maskFun_le hq k hk
          (xor (parity charBit m) (parity charBit a)) (parity d1Bit m))
      rw [← AppendixAS3.sum_units_erase_one]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hf x (.inl (Finset.mem_erase.mp hx).1)]
      simp only [hd, List.map_singleton, List.prod_singleton, factor, Nat.add_sub_cancel,
        mul_assoc, absorb]
      rw [AppendixAS3.maskVal_eq_maskFun]
    · have h := AppendixAColumnL2.abs_diag_le_of_matOpNormLe
        (matOpNormLe_evalOpenPath_uncond hq m) 1
      rw [he, Matrix.diagonal_apply_eq, hm'] at h
      simpa [signBit, twist] using h
  refine (div_le_div_of_nonneg_right (mul_le_mul
    (AppendixAColumnL2.abs_diag_le_of_matOpNormLe hn 1) hb (abs_nonneg _) h0)
    (by positivity : (0 : ℝ) ≤ Fintype.card Kˣ)).trans ?_
  rw [card_units_real hq, div_le_div_iff₀ (by linarith) (by positivity)]
  have hr : (Real.sqrt q + 1) * Real.sqrt q ≤ 4 * (q - 1) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ q)]
  linarith [mul_le_mul_of_nonneg_left hr (by positivity :
    0 ≤ openPathNormBound a * (k + 1 : ℝ))]


open Paley.FreeProb.Row5DetRuleAndCenterComplete AppendixACofactor

private def mark : OpenLetter → Equiv.Perm (Fin 3)
  | .det (.perm π) => π
  | _ => 1

private def net (w : OpenPath) := (w.map mark).prod

private theorem net_append (x y : OpenPath) : net (x ++ y) = net x * net y := by simp [net]

private theorem net_det (g : List DetLetter) : net (g.map .det) = (detNormalForm g).perm := by
  induction g with
  | nil => rfl
  | cons s g ih =>
    change mark (.det s) * net (g.map .det) = _
    rw [ih]
    cases s <;> rfl

private theorem net_diag {m : OpenPath} (hm : ∀ s ∈ m, IsDiagLetter s) : net m = 1 := by
  induction m with
  | nil => rfl
  | cons s m ih =>
    have h := hm s List.mem_cons_self
    change mark s * net m = _
    rw [ih (fun t ht => hm t (by simp [ht])), mul_one]
    match s with
    | .ordinary _ | .det (.mask ..) => rfl
    | .mellin .. | .det .confStep | .det (.perm _) => contradiction

private theorem net_cov {a : OpenPath} (ha : ∀ s ∈ a, IsOddInvDilationLetter s) :
    net a = if parity invBit a then permRj else 1 := by
  induction a with
  | nil => rfl
  | cons s a ih =>
    have hs := ha s List.mem_cons_self
    have ht : mark s = if invBit s then permRj else 1 := by
      match s with
      | .det (.perm π) =>
        rcases (show π = 1 ∨ π = permRj from hs) with rfl | rfl <;>
          simp [mark, invBit, show (1 : Equiv.Perm (Fin 3)) ≠ permRj by decide]
      | .mellin .. | .det .confStep | .det (.mask ..) | .ordinary _ => rfl
    change mark s * net a = if xor (invBit s) (parity invBit a) then permRj else 1
    rw [ht, ih (fun t h => ha t (by simp [h]))]
    cases invBit s <;> cases parity invBit a <;> simp [permRj_mul_self]

private def allowed (p : Bool) (s : OpenLetter) :=
  IsOddInvDilationLetter s ∨ (p = true ∧ IsDiagLetter s)

private def bit (p : Bool) := if p then d1Bit else charBit

private def low (m : Fin 4) := decide (m.val % 2 = 1)
private def high (m : Fin 4) := decide (2 ≤ m.val)

private def readBit (p : Bool) (nf : DetNormalForm) :=
  if p then low nf.mask else xor (high nf.mask) (decide (nf.confWord.length % 2 = 1))

/-- Read the second mask bit from the normal form. In the absence of second masks,
the first bit together with the reduced conference length gives character parity. -/
private theorem read_det (p : Bool) (g : List DetLetter)
    (hg : ∀ s ∈ g.map OpenLetter.det, allowed p s) :
    parity (bit p) (g.map .det) = readBit p (detNormalForm g) ∧
      (p = false → low (detNormalForm g).mask = false) := by
  induction g with
  | nil => cases p <;> decide
  | cons s g ih =>
    have hs := hg (.det s) (by simp)
    obtain ⟨he, hl⟩ := ih fun t ht => hg t (by simp [ht])
    change xor (bit p (.det s)) (parity (bit p) (g.map .det)) = _ ∧ _
    rw [he, detNormalForm]
    have hr := detNormalForm_reduced g
    cases s with
    | confStep =>
      rw [detNormalFormMul_conf _ hr]
      refine ⟨?_, hl⟩
      cases p
      · simp only [readBit, reduceStep_length_mod_two, bit, charBit, Bool.false_eq_true,
          ite_false]
        generalize (detNormalForm g).confWord.length = n
        have h : decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
          by_cases heq : n % 2 = 1
          · simp [heq, show (n + 1) % 2 ≠ 1 by omega]
          · simp [heq, show (n + 1) % 2 = 1 by omega]
        rw [h]
        cases high (detNormalForm g).mask <;> cases decide (n % 2 = 1) <;> rfl
      · simp [bit, d1Bit, readBit]
    | mask a b =>
      rw [detNormalFormMul_mask _ _ _ hr]
      have hb : p = false → b = false := by
        cases b <;> simp_all [allowed, IsOddInvDilationLetter]
      simp only [readBit, List.length_map]
      generalize (detNormalForm g).mask = m at *
      generalize decide ((detNormalForm g).confWord.length % 2 = 1) = z
      exact (by decide : ∀ (p a b : Bool) (m : Fin 4) (z : Bool),
        (p = false → b = false) → (p = false → low m = false) →
        xor (bit p (.det (.mask a b))) (if p then low m else xor (high m) z) =
          (if p then low (xorFin4 (maskToFin4 a b) m)
           else xor (high (xorFin4 (maskToFin4 a b) m)) z) ∧
        (p = false → low (xorFin4 (maskToFin4 a b) m) = false)) p a b m z hb hl
    | perm π =>
      rw [detNormalFormMul_perm _ _ hr]
      have hp : π = 1 ∨ π = permRj := by simpa [allowed, IsDiagLetter,
        IsOddInvDilationLetter] using hs
      simp only [readBit, List.length_map]
      have ht : bit p (.det (.perm π)) = false := by cases p <;> rfl
      rw [ht, Bool.false_xor]
      generalize (detNormalForm g).mask = m at *
      have h : low (actMask π m) = low m ∧
          (low m = false → high (actMask π m) = high m) := by
        rcases hp with rfl | rfl <;> fin_cases m <;> decide
      rw [h.1]
      refine ⟨?_, hl⟩
      cases p
      · rw [h.2 (hl rfl)]
      · rfl


private theorem cov_data {a : OpenPath} (ha : ∀ s ∈ a, IsOddInvDilationLetter s) :
    degrees a = [] ∧ parity d1Bit a = false := by
  induction a with
  | nil => exact ⟨rfl, rfl⟩
  | cons s a ih =>
    obtain ⟨hd, hp⟩ := ih fun t ht => ha t (by simp [ht])
    have hs := ha s List.mem_cons_self
    unfold degrees at hd
    change degrees (s :: a) = [] ∧ xor (d1Bit s) (parity d1Bit a) = false
    rw [hp]
    match s with
    | .ordinary _ | .det (.mask _ true) => contradiction
    | .mellin .. | .det .confStep | .det (.perm _) | .det (.mask _ false) =>
      exact ⟨hd, rfl⟩

private theorem net_rot (x y : OpenPath) : net (x ++ y) = 1 ↔ net (y ++ x) = 1 := by
  rw [net_append, net_append, mul_eq_one_comm]

private theorem deg_append (x y : OpenPath) : degrees (x ++ y) = degrees x ++ degrees y :=
  List.filterMap_append

/-- Deleting letters while preserving the relevant parities and ordinary degrees
keeps the rotated core in the same cancellation class. -/
private theorem compress_rot {w v : OpenPath} (hw : RotClosure EvenCore w)
    (hv : List.Sublist v w) (he : net v = net w) (hl : degrees v = degrees w)
    (hb : ∀ p, (∀ s ∈ w, allowed p s) → parity (bit p) v = parity (bit p) w) :
    RotClosure EvenCore v := by
  obtain ⟨x, y, rfl, m, a, h, hm, ha, hi, hc⟩ := hw
  obtain ⟨u, t, rfl, hu, ht⟩ := List.sublist_append_iff.mp hv
  have hs := ht.append hu
  rw [h] at hs
  obtain ⟨d, b, e, hd, hsub⟩ := List.sublist_append_iff.mp hs
  have hd' : ∀ s ∈ d, IsDiagLetter s := fun s h => hm s (hd.subset h)
  have hb' : ∀ s ∈ b, IsOddInvDilationLetter s := fun s h => ha s (hsub.subset h)
  have hn : net (t ++ u) = 1 := by
    rw [← net_rot, he, net_rot, h, net_append, net_diag hm, net_cov ha, hi]
    simp
  rw [e, net_append, net_diag hd', one_mul, net_cov hb'] at hn
  have hinv : parity invBit b = false := by
    by_contra! h'
    simp [h', show permRj ≠ 1 by decide] at hn
  have hlen : (degrees (t ++ u)).length = (degrees (y ++ x)).length := by
    simp only [deg_append, List.length_append] at hl ⊢
    have := congrArg List.length hl
    simp only [List.length_append] at this
    omega
  rw [e, h, deg_append, deg_append, (cov_data ha).1, (cov_data hb').1, List.append_nil,
    List.append_nil] at hlen
  have hdg : degrees d = degrees m := (hd.filterMap _).eq_of_length hlen
  have hpar (p : Bool) (hp : ∀ s ∈ m, allowed p s) :
      parity (bit p) (d ++ b) = parity (bit p) (m ++ a) := by
    have hall : ∀ s ∈ x ++ y, allowed p s := by
      rw [show ∀ P : OpenLetter → Prop, (∀ s ∈ x ++ y, P s) ↔ ∀ s ∈ y ++ x, P s by
        simp [or_comm], h]
      exact List.forall_mem_append.mpr ⟨hp, fun s h => .inl (ha s h)⟩
    rw [← e, ← h, parity_append, Bool.xor_comm, ← parity_append, hb p hall, parity_append,
      Bool.xor_comm, ← parity_append]
  refine ⟨u, t, rfl, d, b, e, hd', hb', hinv, ?_⟩
  rw [hdg]
  rcases hc with ⟨hz, hp | ⟨hm', hp⟩⟩ | hk
  · have ht' : parity d1Bit (d ++ b) = parity d1Bit (m ++ a) :=
      hpar true fun s h => .inr ⟨rfl, hm s h⟩
    rw [parity_append, parity_append, (cov_data hb').2, (cov_data ha).2, hp,
      Bool.xor_false, Bool.xor_false] at ht'
    exact .inl ⟨hz, .inl ht'⟩
  · exact .inl ⟨hz, .inr ⟨fun s h => hm' s (hd.subset h),
      (hpar false fun s h => .inl (hm' s h)).trans hp⟩⟩
  · exact .inr hk

private theorem compressed {x y : OpenPath} {g u : List DetLetter}
    (hw : RotClosure EvenCore (x ++ g.map .det ++ y)) (hu : List.Sublist u g)
    (he : detNormalForm u = detNormalForm g) :
    RotClosure EvenCore (x ++ u.map .det ++ y) := by
  refine compress_rot hw (((hu.map OpenLetter.det).append_left x).append_right y)
    (by simp only [net_append, net_det, he]) ?_ ?_
  · have hd (v : List DetLetter) : degrees (v.map .det) = [] := by
      induction v with
      | nil => rfl
      | cons s v ih => exact ih
    simp only [deg_append, hd]
  · intro p hp
    have hg : ∀ s ∈ g.map OpenLetter.det, allowed p s := fun s h => hp s (by simp [h])
    have ht := (read_det p u (fun s h => hg s ((hu.map OpenLetter.det).subset h))).1
    rw [he, ← (read_det p g hg).1] at ht
    simp only [parity_append, ht]


private theorem trace_diff (hq : Fintype.card K % 4 = 1) (x y : OpenPath)
    {g u : List DetLetter} (he : detNormalForm g = detNormalForm u) :
    |openPathNormTrace K hq (x ++ g.map OpenLetter.det ++ y) -
      openPathNormTrace K hq (x ++ u.map OpenLetter.det ++ y)| ≤
      (22 * g.length ^ 2 + 22 * u.length ^ 2) * openPathNormBound x * openPathNormBound y /
        (Fintype.card K - 1 : ℝ) := by
  have h := near_evalDetPath_nfMat hq g
  rw [he] at h
  have hr := h.trans (near_evalDetPath_nfMat hq u).symm
  have ht := RemBound.abs_normTrace_mul_mul_le hr
    (matOpNormLe_evalOpenPath_uncond hq x) (matOpNormLe_evalOpenPath_uncond hq y)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_div, card_units_eq_sub_one] at ht
  simp only [openPathNormTrace, evalOpenPath_append, card_units_eq_sub_one]
  exact ht.trans_eq (by ring)

private theorem budget (x y : OpenPath) {g u : List DetLetter}
    (hl : u.length ≤ 24 * (g.length + 1)) :
    (4 + (22 * (g.length : ℝ) ^ 2 + 22 * (u.length : ℝ) ^ 2)) *
        openPathNormBound x * openPathNormBound y ≤
      12698 * 64 ^ wordComplexity (x ++ g.map OpenLetter.det ++ y) := by
  have hn : (g.length : ℝ) + 1 ≤ 2 ^ g.length := by
    exact_mod_cast Nat.lt_two_pow_self (n := g.length)
  have hu : (u.length : ℝ) ≤ 24 * 2 ^ g.length := by
    have h : (u.length : ℝ) ≤ 24 * ((g.length : ℝ) + 1) := by exact_mod_cast hl
    linarith
  have hp : (2 : ℝ) ^ g.length ≥ 1 := one_le_pow₀ (by norm_num)
  have hb : 4 + (22 * (g.length : ℝ) ^ 2 + 22 * (u.length : ℝ) ^ 2) ≤
      12698 * 64 ^ g.length := by
    have h₁ : (g.length : ℝ) ^ 2 ≤ (2 ^ g.length : ℝ) ^ 2 := by gcongr; linarith
    have h₂ : (u.length : ℝ) ^ 2 ≤ (24 * 2 ^ g.length : ℝ) ^ 2 := by gcongr
    have h₃ : (2 ^ g.length : ℝ) ^ 2 ≤ 64 ^ g.length := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      gcongr
      norm_num
    nlinarith
  obtain ⟨hx, hx'⟩ := openPathNormBound_le x
  obtain ⟨hy, hy'⟩ := openPathNormBound_le y
  rw [wordComplexity_append, wordComplexity_append, wordComplexity_map_det, pow_add, pow_add]
  refine le_trans (b := 12698 * 64 ^ g.length * 64 ^ wordComplexity x *
    64 ^ wordComplexity y) ?_ (le_of_eq (by ring))
  gcongr

theorem openWordCancellationOn_evenInversionCov :
    OpenWordCancellationOn IsEvenInversionCovPath := by
  apply openWordCancellationOn_rotClosure
  refine ⟨12698, 64, by norm_num, by norm_num, ?_⟩
  rintro w ⟨x, y, g, g', n, rfl, hs, hc⟩ F _ _ _ hq _
  obtain ⟨u, hu, he, hl⟩ := short_sublist g'
  have hg := detNormalForm_eq_of_collapseSteps hs
  rw [← hg] at hl he
  have hl' : u.length ≤ 24 * (g.length + 1) :=
    hl.trans (by gcongr; exact length_detNormalForm_confWord_le g)
  have hv := compressed hc hu (he.trans hg)
  have hsqrt : Real.sqrt (Fintype.card F : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
    have := sqrt_card_le_card_units hq
    rwa [card_units_real hq] at this
  obtain ⟨p, r, heq, hcore⟩ := hv
  have ht : |openPathNormTrace F hq (x ++ u.map .det ++ y)| ≤
      4 * (openPathNormBound x * openPathNormBound y) / Real.sqrt (Fintype.card F) := by
    have h := abs_openPathNormTrace_evenCore_le hq hcore
    rw [openPathNormTrace_append_comm, norm_append, mul_comm (openPathNormBound r),
      ← norm_append, ← heq, norm_append, norm_append, openPathNormBound_map_det, mul_one] at h
    exact h
  have hx := (openPathNormBound_le x).1
  have hy := (openPathNormBound_le y).1
  have h₂ := (trace_diff hq x y he.symm).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt)
  have triangle (a b : ℝ) : |a| ≤ |b| + |a - b| := by
    simpa using abs_add_le b (a - b)
  refine (triangle _ _).trans ((add_le_add ht h₂).trans ?_)
  refine le_trans ?_ (div_le_div_of_nonneg_right (budget x y hl') (by positivity))
  exact le_of_eq (by ring)

def IsPostCovResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostOddInvResidualMellinOnlyPath w ∧ ¬ IsEvenInversionCovPath w

theorem cliqueBound_c68634297_of_marginal_and_postCovResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostCovResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  apply cliqueBound_c68634297_of_marginal_and_postOddInvResidual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_evenInversionCov hres).mono
    fun w hw => ?_
  by_cases h : IsEvenInversionCovPath w
  · exact .inl h
  · exact .inr ⟨hw, h⟩

private abbrev tailCore : OpenPath :=
  [.det .confStep, .det (.perm permRj), .mellin 1 0, .det .confStep,
    .det (.perm permRj), .mellin 1 0]

private theorem tail_cov : ∀ s ∈ tailCore, IsOddInvDilationLetter s := by
  simp [tailCore, IsOddInvDilationLetter]

theorem evenWitnessPath_closed : IsEvenInversionCovPath evenWitnessPath := by
  refine RotClosure.self ⟨[], evenWitnessPath, [], [], 0, rfl, .refl _, ?_⟩
  exact ⟨[.mellin 1 0], evenWitnessPath.tail, rfl, [.det (.mask false true)], tailCore, rfl,
    by simp [IsDiagLetter], tail_cov, rfl, .inl ⟨rfl, .inl rfl⟩⟩

theorem abs_openPathNormTrace_evenWitnessPath_le (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq evenWitnessPath| ≤ 4 / (q - 1) ∧
      |openPathNormTrace K hq evenWitnessPath| ≤ 8 / Real.sqrt q := by
  have h := mask_trace hq (m := [.det (.mask false true)]) (by simp [IsDiagLetter])
    tail_cov rfl rfl (.inl rfl)
  have hn : openPathNormBound tailCore = 4 := by
    norm_num [tailCore, openPathNormBound, openLetterNormBound]
  rw [hn] at h
  have ht : |openPathNormTrace K hq evenWitnessPath| ≤ 4 / (Fintype.card Kˣ : ℝ) := by
    have e : evenWitnessPath = [.mellin 1 0] ++ evenWitnessPath.tail := rfl
    have er : evenWitnessPath.tail ++ [.mellin 1 0] = [.det (.mask false true)] ++ tailCore := rfl
    rw [e, openPathNormTrace_append_comm, er, openPathNormTrace, abs_div,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card Kˣ)]
    exact div_le_div_of_nonneg_right h (by positivity)
  exact ⟨by rw [← card_units_real hq]; exact ht, ht.trans
    ((div_le_div_of_nonneg_left (by norm_num) (by positivity) (sqrt_card_le_card_units hq)).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)))⟩

theorem evenWitnessPath_removed :
    IsPostOddInvResidualMellinOnlyPath evenWitnessPath ∧
      ¬ IsPostCovResidualMellinOnlyPath evenWitnessPath :=
  ⟨evenWitnessPath_residual.2.2, fun h => h.2 evenWitnessPath_closed⟩

open MellinOpenWord

/-- The final reflection makes the net permutation a three-cycle. -/
abbrev cycleWitnessPath : OpenPath :=
  [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.perm permRj), .mellin 1 0,
    .det .confStep, .det (.perm permRr)]

private theorem cycle_excluded :
    ∀ x y : OpenPath, cycleWitnessPath = x ++ y → Excluded (y ++ x) := by
  have hj : ¬ dilationLetter (.det (.perm permRj)) := id
  have hr : ¬ dilationLetter (.det (.perm permRr)) := id
  intro x y e
  by_contra hn
  rcases rotClosure_seven (P := fun r => ¬ Excluded r) ⟨x, y, e, hn⟩ with
    h | h | h | h | h | h | h <;>
    apply h
  rotate_left 4
  iterate 2
    exact excluded_multi (by simp) (by simp) (by decide) hr (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp)))
  all_goals
    exact excluded_multi (by simp) (by simp) (by decide) hj (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp)))

private theorem net_square_rot {x y : OpenPath} (h : net (y ++ x) ^ 2 = 1) :
    net (x ++ y) ^ 2 = 1 := by
  rw [net_append, sq, ← mul_assoc, mul_eq_one_comm]
  simpa only [net_append, sq, mul_assoc] using h

private theorem net_square {w : OpenPath}
    (hw : IsOddInversionCovPath w ∨ IsEvenInversionCovPath w) : net w ^ 2 = 1 := by
  rcases hw with h | h <;>
    obtain ⟨p, r, rfl, x, y, g, u, n, e, hs, l, z, he, m, a, ha, hm, hc, -⟩ := h <;>
    apply net_square_rot <;>
    rw [e, net_append, net_append, net_det, detNormalForm_eq_of_collapseSteps hs,
      ← net_det, ← net_append, ← net_append, he] <;>
    apply net_square_rot <;>
    rw [ha, net_append, net_diag hm, one_mul, net_cov hc] <;>
    cases parity invBit a <;> simp [sq, permRj_mul_self]

theorem cycleWitnessPath_residual :
    IsMellinOnlyPath cycleWitnessPath ∧ AdmissibleOpenPath cycleWitnessPath ∧
      IsPostCovResidualMellinOnlyPath cycleWitnessPath := by
  have hm : IsMellinOnlyPath cycleWitnessPath := fun s hs d h => by subst h; simp at hs
  have ha : AdmissibleOpenPath cycleWitnessPath := by
    refine ⟨⟨.mellin 1 0, List.mem_cons_self, rfl⟩, ?_⟩
    simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append,
      List.cons_append]
    decide
  have hn : net cycleWitnessPath ^ 2 ≠ 1 := by decide
  refine ⟨hm, ha, ⟨⟨isPostSingleUResidual_of hm ha (.inr (by decide)) cycle_excluded, ?_⟩,
    fun h => hn (net_square (.inl h))⟩, fun h => hn (net_square (.inr h))⟩
  intro h
  rcases rotClosure_seven h with h | h | h | h | h | h | h <;>
    exact not_twoUCollapseShape_of_blocks (by decide) h

end Row5EvenInversionAndPureCovariantClosure

end Paley.Arithmetic
