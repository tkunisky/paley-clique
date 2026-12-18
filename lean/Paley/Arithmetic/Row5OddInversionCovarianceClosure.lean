/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5TwoUCollapse
public import Paley.Arithmetic.Toolkit.ColumnL2MellinBridge
import Mathlib.Tactic

/-!
# Odd inversion and dilation covariance in Row 5

An odd number of inversions sends simultaneous dilation to opposite dilations.
The diagonal then samples one column along the squaring map, with multiplicity at most two.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5OddInversionCovarianceClosure

open Paley.FreeProb Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed Row5TwoUCollapse
open AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open scoped Matrix

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def scale (i : Bool) (t : Kˣ) : Kˣ := if i then t⁻¹ else t

def twist (b : Bool) (t : Kˣ) : ℝ := if b then (quadraticChar K t : ℝ) else 1

/-- The two bits record inversion and quadratic character parity, respectively. -/
def Cov (i b : Bool) (A : Matrix Kˣ Kˣ ℝ) : Prop :=
  ∀ x y t : Kˣ, A (t * x) (scale i t * y) = twist b t * A x y

variable (K) in
def IsDilCov (A : Matrix Kˣ Kˣ ℝ) : Prop := ∃ b, Cov false b A

variable (K) in
def IsAntiDilCov (A : Matrix Kˣ Kˣ ℝ) : Prop := ∃ b, Cov true b A

/-- All four composition laws, by reindexing the intermediate variable. -/
theorem Cov.mul {i j b c : Bool} {A B : Matrix Kˣ Kˣ ℝ} (ha : Cov i b A) (hb : Cov j c B) :
    Cov (xor i j) (xor b c) (A * B) := by
  intro x y t
  have hs : scale (xor i j) t = scale j (scale i t) := by cases i <;> cases j <;> simp [scale]
  have ht : twist c (scale i t) = twist c t := by
    cases i <;> cases c <;> try rfl
    change (quadraticChar K ((t⁻¹ : Kˣ) : K) : ℝ) = _
    rw [Units.val_inv_eq_inv_val, quadraticChar_inv_real _ t.ne_zero]
    rfl
  have hm : twist (xor b c) t = twist b t * twist c t := by
    cases b <;> cases c <;> first | exact (quadraticChar_mul_self_unit _ t.ne_zero).symm |
      simp [twist]
  rw [Matrix.mul_apply, Matrix.mul_apply, hs, hm, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (scale i t)).symm _ _ ?_
  intro z
  obtain ⟨u, rfl⟩ := (Equiv.mulLeft (scale i t)).surjective z
  rw [Equiv.symm_apply_apply, show Equiv.mulLeft (scale i t) u = scale i t * u from rfl, ha, hb, ht]
  ring

private theorem fiber_le (y : Kˣ) :
    (Finset.univ.filter fun x : Kˣ => x ^ 2 = y).card ≤ 2 := by
  classical
  by_cases h : ∃ x : Kˣ, x ^ 2 = y
  · obtain ⟨a, rfl⟩ := h
    refine le_trans (Finset.card_le_card ?_) (Finset.card_le_two (a := a) (b := -a))
    intro x hx
    have he := congrArg Units.val (Finset.mem_filter.mp hx).2
    simp only [Units.val_pow_eq_pow_val] at he
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).imp Units.ext Units.ext
  · simp [Finset.filter_eq_empty_iff.mpr (fun x _ hx => h ⟨x, hx⟩)]

private theorem diag_sq_le {A : Matrix Kˣ Kˣ ℝ} {M : ℝ} (ha : IsAntiDilCov K A)
    (hn : Quartet.matOpNormLe A M) : ∑ x, A x x ^ 2 ≤ 2 * M ^ 2 := by
  obtain ⟨b, hb⟩ := ha
  have hd (x : Kˣ) : A x x ^ 2 = A (x ^ 2) 1 ^ 2 := by
    have he := hb x x x
    simp only [scale, ite_true, inv_mul_cancel, ← sq] at he
    rw [he, mul_pow]
    cases b
    · simp [twist]
    change _ = (quadraticChar K x : ℝ) ^ 2 * _
    rw [sq (quadraticChar K x : ℝ), quadraticChar_mul_self_unit _ x.ne_zero, one_mul]
  have hc : ∑ y, A y 1 ^ 2 ≤ M ^ 2 := by
    have h := hn.2 (Pi.single 1 1)
    have he : A *ᵥ Pi.single 1 1 = fun y => A y 1 := by
      ext y
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [he] at h
    simpa [dotProduct, Pi.single_apply, sq] using h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2))
  simp_rw [hd]
  rw [← Finset.sum_fiberwise' Finset.univ (fun x : Kˣ => x ^ 2) (fun y => A y 1 ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_le y) (sq_nonneg _)

theorem abs_trace_diag_mul_antiDil_le (hq : Fintype.card K % 4 = 1)
    {A : Matrix Kˣ Kˣ ℝ} {H M : ℝ} (ha : IsAntiDilCov K A) (hn : Quartet.matOpNormLe A M)
    {h : Kˣ → ℝ} (hh : ∀ x, |h x| ≤ H) :
    |(Fintype.card Kˣ : ℝ)⁻¹ * ∑ x, h x * A x x| ≤
      H * M * Real.sqrt (2 / (Fintype.card K - 1 : ℝ)) := by
  have hp := hn.1
  have hh0 := (abs_nonneg _).trans (hh 1)
  refine (AppendixAColumnL2.abs_npair_le h (fun x => A x x)).trans ?_
  rw [mul_assoc, ← card_units_real hq]
  refine mul_le_mul (torusL2_le_of_abs_le hh) ?_ (torusL2_nonneg _) hh0
  rw [torusL2, torusL2Sq, ← Real.sqrt_sq hp, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  exact (mul_le_mul_of_nonneg_left (diag_sq_le ha hn) (by positivity :
    0 ≤ (Fintype.card Kˣ : ℝ)⁻¹)).trans_eq (by ring)

def IsOddInvDilationLetter : OpenLetter → Prop
  | .mellin .. | .det .confStep | .det (.mask _ false) => True
  | .det (.perm π) => π = 1 ∨ π = permRj
  | _ => False

def invBit : OpenLetter → Bool
  | .det (.perm π) => decide (π = permRj)
  | _ => false

def charBit : OpenLetter → Bool
  | .det .confStep | .det (.mask true _) => true
  | _ => false

private theorem cov_one : Cov false false (1 : Matrix Kˣ Kˣ ℝ) := by
  intro x y t
  simp [Matrix.one_apply, scale, twist]

theorem cov_letter (hq : Fintype.card K % 4 = 1) {s : OpenLetter}
    (h : IsOddInvDilationLetter s) :
    Cov (invBit s) (charBit s) (evalOpenLetter K hq s) := by
  cases s with
  | ordinary => contradiction
  | mellin a b =>
    intro x y t
    simp only [evalOpenLetter, mellinOp_eq_convMat_mellinKernel, convMat_apply]
    change AppendixASheaf.mellinKernel K hq a b (t * y * (t * x)⁻¹) = (1 : ℝ) * _
    rw [one_mul, show t * y * (t * x)⁻¹ = y * x⁻¹ by
      rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]]
  | det l =>
    cases l with
    | confStep =>
      intro x y t
      change confTorusOp K (t * x) (t * y) = (quadraticChar K t : ℝ) * confTorusOp K x y
      rw [AppendixASheaf.confTorusOp_apply hq, AppendixASheaf.confTorusOp_apply hq,
        Units.val_mul, Units.val_mul, ← mul_sub, map_mul, Int.cast_mul]
      ring
    | mask a b =>
      cases b
      · intro x y t
        cases a <;> simp only [evalOpenLetter, evalDetLetter, maskMat, Matrix.diagonal_apply,
          invBit, charBit, scale, twist, maskVal, Bool.false_eq_true, ite_false, ite_true,
          mul_right_inj, Units.val_mul, map_mul, Int.cast_mul, mul_one, mul_ite, mul_zero]
      · contradiction
    | perm π =>
      rcases (show π = 1 ∨ π = permRj from h) with rfl | rfl
      · rw [evalOpenLetter, evalDetLetter, AppendixAS3.permTorusMat_one_eq]
        exact cov_one
      · intro x y t
        change permTorusMat K permRj (t * x) (t⁻¹ * y) = 1 * permTorusMat K permRj x y
        rw [AppendixASheaf.permTorusMat_permRj_apply, AppendixASheaf.permTorusMat_permRj_apply,
          Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, one_mul]
        simp only [mul_right_inj' (inv_ne_zero t.ne_zero)]

def parity (f : OpenLetter → Bool) (w : OpenPath) : Bool := w.foldr (fun s => xor (f s)) false

theorem cov_path (hq : Fintype.card K % 4 = 1) {w : OpenPath}
    (hw : ∀ s ∈ w, IsOddInvDilationLetter s) :
    Cov (parity invBit w) (parity charBit w) (evalOpenPath K hq w) := by
  induction w with
  | nil => exact cov_one
  | cons s w ih =>
    exact (cov_letter hq (hw s List.mem_cons_self)).mul (ih fun a ha => hw a (by simp [ha]))

/-- The parity computed by the fold counts exactly the inversion letters. -/
theorem parity_invBit_iff (w : OpenPath) : parity invBit w = true ↔ Odd (w.countP invBit) := by
  induction w with
  | nil => simp [parity]
  | cons s w ih =>
    change xor (invBit s) (parity invBit w) = true ↔ _
    rw [List.countP_cons]
    cases invBit s <;> simp [Nat.odd_add_one, ← ih]

theorem covariance_by_count (hq : Fintype.card K % 4 = 1) {w : OpenPath}
    (hw : ∀ s ∈ w, IsOddInvDilationLetter s) :
    (Even (w.countP invBit) → IsDilCov K (evalOpenPath K hq w)) ∧
      (Odd (w.countP invBit) → IsAntiDilCov K (evalOpenPath K hq w)) := by
  have h := cov_path hq hw
  constructor
  · intro he
    have hi : parity invBit w = false := by
      simpa using
        (show ¬ parity invBit w = true from fun hp =>
          (Nat.not_odd_iff_even.mpr he) ((parity_invBit_iff w).mp hp))
    rw [hi] at h
    exact ⟨_, h⟩
  · intro ho
    rw [(parity_invBit_iff w).mpr ho] at h
    exact ⟨_, h⟩

def IsDiagLetter : OpenLetter → Prop
  | .ordinary _ | .det (.mask ..) => True
  | _ => False

private theorem diagonal_block (hq : Fintype.card K % 4 = 1) {m : OpenPath}
    (hm : ∀ s ∈ m, IsDiagLetter s) :
    ∃ h, evalOpenPath K hq m = Matrix.diagonal h := by
  induction m with
  | nil => exact ⟨1, by simp⟩
  | cons s m ih =>
    obtain ⟨h, hh⟩ := ih fun a ha => hm a (by simp [ha])
    have hs := hm s List.mem_cons_self
    have hd : ∃ f, evalOpenLetter K hq s = Matrix.diagonal f := by
      match s with
      | .ordinary _ | .det (.mask ..) => exact ⟨_, rfl⟩
      | .mellin .. | .det .confStep | .det (.perm _) => contradiction
    obtain ⟨f, hf⟩ := hd
    rw [evalOpenPath, hh, hf, Matrix.diagonal_mul_diagonal]
    exact ⟨_, rfl⟩

def OddCore (w : OpenPath) : Prop :=
  ∃ m a : OpenPath, w = m ++ a ∧ (∀ s ∈ m, IsDiagLetter s) ∧
    (∀ s ∈ a, IsOddInvDilationLetter s) ∧ parity invBit a = true

theorem abs_openPathNormTrace_oddCore_le (hq : Fintype.card K % 4 = 1) {w : OpenPath}
    (hw : OddCore w) :
    |openPathNormTrace K hq w| ≤
      openPathNormBound w * Real.sqrt (2 / (Fintype.card K - 1 : ℝ)) := by
  obtain ⟨m, a, rfl, hm, ha, hi⟩ := hw
  obtain ⟨h, he⟩ := diagonal_block hq hm
  have hc := cov_path hq ha
  rw [hi] at hc
  have hd (x : Kˣ) : |h x| ≤ openPathNormBound m := by
    simpa [he] using AppendixAColumnL2.abs_diag_le_of_matOpNormLe
      (matOpNormLe_evalOpenPath_uncond hq m) x
  have hb : openPathNormBound (m ++ a) = openPathNormBound m * openPathNormBound a := by
    simp [openPathNormBound]
  simp only [openPathNormTrace, evalOpenPath_append, he, Matrix.trace, Matrix.diag_apply,
    Matrix.diagonal_mul, hb]
  rw [div_eq_inv_mul]
  exact abs_trace_diag_mul_antiDil_le hq ⟨_, hc⟩ (matOpNormLe_evalOpenPath_uncond hq a) hd

open Paley.FreeProb.Row5DetRuleAndCenterComplete AppendixACofactor

/-! ## Compressing arbitrary rewrite certificates -/

/-- Select the surviving conference letters, allowing further deletions in their reduced word. -/
private theorem select_conf (g : List DetLetter) (c : List (Fin 4))
    (hc : c.Sublist (detNormalForm g).confWord) :
    ∃ u, List.Sublist u g ∧ confCount u = c.length ∧
      detNormalForm u = ⟨reduceWord c, (detNormalForm g).mask, (detNormalForm g).perm⟩ := by
  induction g generalizing c with
  | nil =>
    have : c = [] := List.eq_nil_of_sublist_nil hc
    subst c
    exact ⟨[], .refl _, rfl, rfl⟩
  | cons l g ih =>
    have hr := detNormalForm_reduced g
    cases l with
    | mask a b =>
      rw [detNormalForm, detNormalFormMul_mask _ _ _ hr] at hc ⊢
      obtain ⟨d, hd, rfl⟩ := List.sublist_map_iff.mp hc
      obtain ⟨u, hu, hn, he⟩ := ih d hd
      refine ⟨.mask a b :: u, hu.cons_cons _, by simp [confCount, hn], ?_⟩
      rw [detNormalForm, detNormalFormMul_mask _ _ _ (detNormalForm_reduced u), he,
        reduceWord_map_injective (xorFin4_injective' _)]
    | perm π =>
      rw [detNormalForm, detNormalFormMul_perm _ _ hr] at hc ⊢
      obtain ⟨d, hd, rfl⟩ := List.sublist_map_iff.mp hc
      obtain ⟨u, hu, hn, he⟩ := ih d hd
      refine ⟨.perm π :: u, hu.cons_cons _, by simp [confCount, hn], ?_⟩
      rw [detNormalForm, detNormalFormMul_perm _ _ (detNormalForm_reduced u), he,
        reduceWord_map_injective (actConf_injective' _)]
    | confStep =>
      rw [detNormalForm, detNormalFormMul_conf _ hr] at hc ⊢
      have hs (w : List (Fin 4)) : (reduceStep 0 w).Sublist (0 :: w) := by
        cases w with
        | nil => exact .refl _
        | cons x w =>
          rw [reduceStep]
          split
          · exact ((List.Sublist.refl w).cons x).cons 0
          · exact .refl _
      rcases List.sublist_cons_iff.mp (hc.trans (hs _)) with h | ⟨d, rfl, hd⟩
      · obtain ⟨u, hu, hn, he⟩ := ih c h
        exact ⟨u, hu.cons _, hn, he⟩
      · obtain ⟨u, hu, hn, he⟩ := ih d hd
        refine ⟨.confStep :: u, hu.cons_cons _, by simp [confCount, hn], ?_⟩
        rw [detNormalForm, detNormalFormMul_conf _ (detNormalForm_reduced u), he]
        rfl

private theorem count_append (g h : List DetLetter) :
    confCount (g ++ h) = confCount g + confCount h := by
  induction g with
  | nil => simp [confCount]
  | cons l g ih => cases l <;> simp [confCount, ih, Nat.add_right_comm]

private theorem prefix_word (g h : List DetLetter) (he : confCount (g ++ h) = confCount g) :
    (detNormalForm (g ++ h)).confWord = (detNormalForm g).confWord := by
  rw [count_append] at he
  have hz : (detNormalForm h).confWord = [] := by
    apply List.length_eq_zero_iff.mp
    have := length_confWord_le h
    omega
  rw [detNormalForm_append]
  simp only [detNormalFormMul, hz, List.map_nil, List.append_nil,
    reduceWord_eq_of_reduced (detNormalForm_reduced g)]

private theorem thin (g : List DetLetter) :
    ∃ u, List.Sublist u g ∧ detNormalForm u = detNormalForm g ∧
      u.length ≤ 24 * (confCount g + 1) := by
  by_cases h : g.length ≤ 24 * (confCount g + 1)
  · exact ⟨g, .refl _, rfl, h⟩
  let f (i : Fin (g.length + 1)) : Fin (confCount g + 1) × Fin 4 × Equiv.Perm (Fin 3) :=
    (⟨confCount (g.take i), by
      have he := count_append (g.take i) (g.drop i)
      rw [List.take_append_drop] at he
      omega⟩, (detNormalForm (g.take i)).mask, (detNormalForm (g.take i)).perm)
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm]
    norm_num [Nat.factorial]
    omega)
  wlog lt : i < j generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (le_of_not_gt lt) hij.symm)
  have le : i.val ≤ j.val := lt.le
  have hp : g.take i ++ (g.take j).drop i = g.take j := by
    simpa [List.take_take, min_eq_left le] using List.take_append_drop i.val (g.take j)
  simp only [f, Prod.mk.injEq, Fin.mk.injEq] at he
  have hc := prefix_word (g.take i) ((g.take j).drop i) (by rw [hp, he.1])
  rw [hp] at hc
  have hn : detNormalForm (g.take i) = detNormalForm (g.take j) := by
    generalize detNormalForm (g.take i) = a, detNormalForm (g.take j) = b at *
    cases a
    cases b
    simp_all only
  let v := g.take i ++ g.drop j
  have hv : v.Sublist g := by
    have hs := (List.take_sublist i.val (g.take j)).append_right (g.drop j)
    simpa [List.take_take, min_eq_left le, v] using hs
  have hvn : detNormalForm v = detNormalForm g := by
    unfold v
    rw [detNormalForm_append, hn, ← detNormalForm_append,
      List.take_append_drop]
  have hvc : confCount v = confCount g := by
    unfold v
    rw [count_append, he.1, ← count_append, List.take_append_drop]
  have hl : v.length < g.length := by
    simp only [v, List.length_append, List.length_take, List.length_drop]
    omega
  obtain ⟨u, hu, hu', hl'⟩ := thin v
  exact ⟨u, hu.trans hv, hu'.trans hvn, hvc ▸ hl'⟩
termination_by g.length

/-- Every normal form has a short representative obtained solely by deletions.
Between surviving conference steps there are at most 24 mask-permutation states. -/
theorem short_sublist (g : List DetLetter) :
    ∃ u, List.Sublist u g ∧ detNormalForm u = detNormalForm g ∧
      u.length ≤ 24 * ((detNormalForm g).confWord.length + 1) := by
  obtain ⟨v, hv, hn, he⟩ := select_conf g _ (.refl _)
  rw [reduceWord_eq_of_reduced (detNormalForm_reduced g)] at he
  obtain ⟨u, hu, hu', hl⟩ := thin v
  exact ⟨u, hu.trans hv, hu'.trans he, hn ▸ hl⟩

private def letterSign : OpenLetter → ℤˣ
  | .det (.perm π) => Equiv.Perm.sign π
  | _ => 1

private def wordSign (w : OpenPath) : ℤˣ := (w.map letterSign).prod

private theorem sign_append (x y : OpenPath) :
    wordSign (x ++ y) = wordSign x * wordSign y := by simp [wordSign]

private theorem sign_det (g : List DetLetter) :
    wordSign (g.map .det) = Equiv.Perm.sign (detNormalForm g).perm := by
  induction g with
  | nil => simp [wordSign, detNormalForm, detNormalFormOne]
  | cons l g ih =>
    rw [List.map_cons, show ∀ a w, wordSign (a :: w) = letterSign a * wordSign w from
      fun _ _ => rfl, ih]
    cases l <;> simp [detNormalForm, detNormalFormMul, detNormalFormOfLetter, letterSign]

private theorem sign_diag {m : OpenPath} (hm : ∀ s ∈ m, IsDiagLetter s) : wordSign m = 1 := by
  induction m with
  | nil => rfl
  | cons s m ih =>
    have hs := hm s List.mem_cons_self
    change letterSign s * wordSign m = _
    rw [ih (fun t ht => hm t (by simp [ht])), mul_one]
    match s with
    | .ordinary _ | .det (.mask ..) => rfl
    | .mellin .. | .det .confStep | .det (.perm _) => contradiction

private theorem sign_cov {w : OpenPath} (hw : ∀ s ∈ w, IsOddInvDilationLetter s) :
    wordSign w = if parity invBit w then -1 else 1 := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have hs := hw s List.mem_cons_self
    have ht : letterSign s = if invBit s then -1 else 1 := by
      match s with
      | .det (.perm π) =>
        rcases (show π = 1 ∨ π = permRj from hs) with rfl | rfl
        · simp [letterSign, invBit, show (1 : Equiv.Perm (Fin 3)) ≠ permRj by decide]
        · simp [letterSign, invBit, permRj, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
      | .det (.mask ..) | .det .confStep | .mellin .. | .ordinary _ => rfl
    change letterSign s * wordSign w = if xor (invBit s) (parity invBit w) then -1 else 1
    rw [ht, ih (fun t h => hw t (by simp [h]))]
    cases invBit s <;> cases parity invBit w <;> decide

private theorem sign_rot {w : OpenPath} (hw : RotClosure OddCore w) : wordSign w = -1 := by
  obtain ⟨x, y, rfl, m, a, h, hm, ha, hi⟩ := hw
  rw [sign_append, mul_comm, ← sign_append, h, sign_append, sign_diag hm, sign_cov ha, hi]
  simp

private theorem rot_sublist {w v : OpenPath} (hw : RotClosure OddCore w)
    (hv : List.Sublist v w) (he : wordSign v = wordSign w) : RotClosure OddCore v := by
  rw [sign_rot hw] at he
  obtain ⟨x, y, rfl, m, a, h, hm, ha, -⟩ := hw
  obtain ⟨p, q, rfl, hp, hq⟩ := List.sublist_append_iff.mp hv
  have hs := hq.append hp
  rw [h] at hs
  obtain ⟨d, b, hb, hd, ht⟩ := List.sublist_append_iff.mp hs
  have hd' : ∀ s ∈ d, IsDiagLetter s := fun s h => hm s (hd.subset h)
  have ht' : ∀ s ∈ b, IsOddInvDilationLetter s := fun s h => ha s (ht.subset h)
  refine ⟨p, q, rfl, d, b, hb, hd', ht', ?_⟩
  rw [sign_append, mul_comm, ← sign_append, hb, sign_append, sign_diag hd', one_mul,
    sign_cov ht'] at he
  cases h : parity invBit b
  · rw [h] at he
    exact False.elim ((by decide : (1 : ℤˣ) ≠ -1) he)
  · rfl

/-- Allow any number of collapse steps on a deterministic block, with cyclic cuts
both before and after the rewrite. Neither the step count nor the output length is capped. -/
def IsOddInversionCovPath : OpenPath → Prop :=
  RotClosure fun w => ∃ (x y : OpenPath) (g g' : List DetLetter) (n : ℕ),
    w = x ++ g.map OpenLetter.det ++ y ∧ CollapseSteps n g g' ∧
      RotClosure OddCore (x ++ g'.map OpenLetter.det ++ y)

theorem isOddInversionCovPath_of_rot {w : OpenPath} (hw : RotClosure OddCore w) :
    IsOddInversionCovPath w :=
  RotClosure.self ⟨[], w, [], [], 0, rfl, .refl _, hw⟩

private theorem sign_odd {w : OpenPath} (hw : IsOddInversionCovPath w) : wordSign w = -1 := by
  obtain ⟨p, q, rfl, x, y, g, g', n, he, hs, hc⟩ := hw
  rw [sign_append, mul_comm, ← sign_append, he, sign_append, sign_append, sign_det,
    detNormalForm_eq_of_collapseSteps hs, ← sign_det, ← sign_append, ← sign_append]
  exact sign_rot hc

/-! ## Uniform cancellation -/

theorem abs_openPathNormTrace_rot_oddCore_le (hq : Fintype.card K % 4 = 1) {w : OpenPath}
    (hw : RotClosure OddCore w) :
    |openPathNormTrace K hq w| ≤
      openPathNormBound w * Real.sqrt (2 / (Fintype.card K - 1 : ℝ)) := by
  obtain ⟨x, y, rfl, h⟩ := hw
  rw [openPathNormTrace_append_comm]
  simpa [openPathNormBound, mul_comm] using abs_openPathNormTrace_oddCore_le hq h

private theorem sqrt_bound (K : Type) [Field K] [Fintype K] :
    Real.sqrt (2 / (Fintype.card K - 1 : ℝ)) ≤ 2 / Real.sqrt (Fintype.card K) := by
  have h : (2 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hp : (0 : ℝ) < Fintype.card K - 1 := by
    linarith
  have he : (2 : ℝ) / Real.sqrt (Fintype.card K) =
      Real.sqrt (2 ^ 2 / (Fintype.card K : ℝ)) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [he]
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith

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
    (2 + (22 * (g.length : ℝ) ^ 2 + 22 * (u.length : ℝ) ^ 2)) *
        openPathNormBound x * openPathNormBound y ≤
      12696 * 64 ^ wordComplexity (x ++ g.map OpenLetter.det ++ y) := by
  have hn : (g.length : ℝ) + 1 ≤ 2 ^ g.length := by
    exact_mod_cast Nat.lt_two_pow_self (n := g.length)
  have hu : (u.length : ℝ) ≤ 24 * 2 ^ g.length := by
    have h : (u.length : ℝ) ≤ 24 * ((g.length : ℝ) + 1) := by exact_mod_cast hl
    linarith
  have hp : (2 : ℝ) ^ g.length ≥ 1 := one_le_pow₀ (by norm_num)
  have hb : 2 + (22 * (g.length : ℝ) ^ 2 + 22 * (u.length : ℝ) ^ 2) ≤
      12696 * 64 ^ g.length := by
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
  refine le_trans (b := 12696 * 64 ^ g.length * 64 ^ wordComplexity x *
    64 ^ wordComplexity y) ?_ (le_of_eq (by ring))
  gcongr

theorem openWordCancellationOn_oddInversionCov : OpenWordCancellationOn IsOddInversionCovPath := by
  apply openWordCancellationOn_rotClosure
  refine ⟨12696, 64, by norm_num, by norm_num, ?_⟩
  rintro w ⟨x, y, g, g', n, rfl, hs, hc⟩ F _ _ _ hq _
  obtain ⟨u, hu, he, hl⟩ := short_sublist g'
  have hg := detNormalForm_eq_of_collapseSteps hs
  rw [← hg] at hl he
  have hl' : u.length ≤ 24 * (g.length + 1) :=
    hl.trans (by gcongr; exact length_detNormalForm_confWord_le g)
  have hv := rot_sublist hc (((hu.map OpenLetter.det).append_left x).append_right y)
    (by simp only [sign_append, sign_det, he, hg])
  have hsqrt : Real.sqrt (Fintype.card F : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
    have := sqrt_card_le_card_units hq
    rwa [card_units_real hq] at this
  have hx := (openPathNormBound_le x).1
  have hy := (openPathNormBound_le y).1
  have ht := abs_openPathNormTrace_rot_oddCore_le hq hv
  have hm : openPathNormBound (x ++ u.map OpenLetter.det ++ y) =
      openPathNormBound x * openPathNormBound y := by
    have ha (a b : OpenPath) : openPathNormBound (a ++ b) =
        openPathNormBound a * openPathNormBound b := by simp [openPathNormBound]
    rw [ha, ha, openPathNormBound_map_det, mul_one]
  rw [hm] at ht
  have h₁ := ht.trans (mul_le_mul_of_nonneg_left (sqrt_bound F) (mul_nonneg hx hy))
  have h₂ := (trace_diff hq x y he.symm).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt)
  have triangle (a b : ℝ) : |a| ≤ |b| + |a - b| := by
    simpa using abs_add_le b (a - b)
  refine (triangle _ _).trans ((add_le_add h₁ h₂).trans ?_)
  refine le_trans ?_ (div_le_div_of_nonneg_right (budget x y hl') (by positivity))
  exact le_of_eq (by ring)

/-! ## The frozen bound and the residual boundary -/

def IsPostOddInvResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostTwoUCollapseResidualMellinOnlyPath w ∧ ¬ IsOddInversionCovPath w

theorem cliqueBound_c68634297_of_marginal_and_postOddInvResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostOddInvResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  apply cliqueBound_c68634297_of_marginal_and_postTwoUCollapseResidual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_oddInversionCov hres).mono
    fun w hw => ?_
  by_cases h : IsOddInversionCovPath w
  · exact .inl h
  · exact .inr ⟨hw, h⟩

private theorem residual_rot : RotClosure OddCore residualTwoUPath := by
  refine ⟨[.mellin 1 0], residualTwoUPath.tail, rfl, [.det (.mask false true)],
    [.det .confStep, .det (.perm permRj), .det .confStep, .mellin 1 0], rfl, ?_, ?_, rfl⟩
  · simp [IsDiagLetter]
  · simp [IsOddInvDilationLetter]

private theorem post_rot : RotClosure OddCore postWitnessPath := by
  refine ⟨[.mellin 1 0], postWitnessPath.tail, rfl, [.det (.mask false true)],
    [.det .confStep, .det (.perm permRj), .mellin 1 0, .det .confStep, .mellin 1 0],
    rfl, ?_, ?_, rfl⟩
  · simp [IsDiagLetter]
  · simp [IsOddInvDilationLetter]

theorem abs_openPathNormTrace_residualTwoUPath_le (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq residualTwoUPath| ≤
      2 * Real.sqrt (2 / (Fintype.card K - 1 : ℝ)) := by
  have h := abs_openPathNormTrace_rot_oddCore_le hq residual_rot
  norm_num [residualTwoUPath, openPathNormBound, openLetterNormBound] at h ⊢
  exact h

theorem abs_openPathNormTrace_postWitnessPath_le (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq postWitnessPath| ≤
      4 * Real.sqrt (2 / (Fintype.card K - 1 : ℝ)) := by
  have h := abs_openPathNormTrace_rot_oddCore_le hq post_rot
  norm_num [postWitnessPath, openPathNormBound, openLetterNormBound] at h ⊢
  exact h

theorem residualTwoUPath_closed :
    IsPostTwoUCollapseResidualMellinOnlyPath residualTwoUPath ∧
      IsOddInversionCovPath residualTwoUPath ∧
      ¬ IsPostOddInvResidualMellinOnlyPath residualTwoUPath :=
  ⟨isPostTwoUResidual_residualTwoUPath, isOddInversionCovPath_of_rot residual_rot,
    fun h => h.2 (isOddInversionCovPath_of_rot residual_rot)⟩

theorem postWitnessPath_closed :
    IsPostTwoUCollapseResidualMellinOnlyPath postWitnessPath ∧
      IsOddInversionCovPath postWitnessPath ∧
      ¬ IsPostOddInvResidualMellinOnlyPath postWitnessPath :=
  ⟨isPostTwoUResidual_postWitnessPath, isOddInversionCovPath_of_rot post_rot,
    fun h => h.2 (isOddInversionCovPath_of_rot post_rot)⟩

open MellinOpenWord

/-- A second inversion changes the permutation sign, while the two Mellin letters
keep the conference steps in separate cyclic gaps. -/
abbrev evenWitnessPath : OpenPath :=
  [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.perm permRj), .mellin 1 0,
    .det .confStep, .det (.perm permRj)]

private theorem even_excluded :
    ∀ x y : OpenPath, evenWitnessPath = x ++ y → Excluded (y ++ x) := by
  have hj : ¬ dilationLetter (.det (.perm permRj)) := id
  intro x y e
  by_contra hn
  rcases rotClosure_seven (P := fun r => ¬ Excluded r) ⟨x, y, e, hn⟩ with
    h | h | h | h | h | h | h <;>
    exact h (excluded_multi (by simp) (by simp) (by decide) hj (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp))
      (.inl (.inl (by simp))))

theorem evenWitnessPath_residual :
    IsMellinOnlyPath evenWitnessPath ∧ AdmissibleOpenPath evenWitnessPath ∧
      IsPostOddInvResidualMellinOnlyPath evenWitnessPath := by
  have hm : IsMellinOnlyPath evenWitnessPath := fun s hs d h => by subst h; simp at hs
  have ha : AdmissibleOpenPath evenWitnessPath := by
    refine ⟨⟨.mellin 1 0, List.mem_cons_self, rfl⟩, ?_⟩
    simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append,
      List.cons_append]
    decide
  refine ⟨hm, ha, ⟨isPostSingleUResidual_of hm ha (.inr (by decide)) even_excluded, ?_⟩, ?_⟩
  · intro h
    rcases rotClosure_seven h with h | h | h | h | h | h | h <;>
      exact not_twoUCollapseShape_of_blocks (by decide) h
  · intro h
    have he := sign_odd h
    simp [evenWitnessPath, wordSign, letterSign, permRj] at he

end Paley.Arithmetic.Row5OddInversionCovarianceClosure
