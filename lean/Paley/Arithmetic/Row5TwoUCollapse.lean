/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5AllSingleUClosed
public import Paley.Arithmetic.Toolkit.L2ErrorAndLisseness
import Mathlib.Tactic

/-!
# Collapsing pairs of conference steps in Row 5

This module extends `Row5AllSingleUClosed`. Everything here is unconditional and holds over every
finite field with `q ≡ 1 (mod 4)`. No character-sum bound is used: the only inputs are the exact
puncture identities on `Kˣ` (`U² = 1 - confRem`, `R_r U R_r = (1 - E₁) U (1 - E₁)`,
`R_j U R_j = d₀ U d₀`, `R_π m = m' R_π`). Nothing uses that `q` is prime, so no statement here
distinguishes `p` from `p²`: these are cancellation bounds for words of the trace expansion, not
clique bounds.

* Sections 1–2 (calculus). `CollapseRel` adds to the exact relations `DetRel` the commutations
 `R_r U → U R_r`, `R_j U → d₀ U d₀ R_j`, `R_r m → m' R_r`, `R_j m → m' R_j`, the rule `1 → []`
 for the trivial mask, and the reverse of every rule. Every rule preserves the semidirect-product
 normal form `detNormalForm` (`detNormalForm_eq_of_collapseSteps`), and the reduced conference
 word has at most `confCount g` letters (`length_confWord_le`). So a block that loses two
 conference steps must already cancel in its normal form (`length_confWord_add_two_le`).
* Section 3 (remainders). Each rule costs a low-rank remainder of weight at most `3`
 (`remBound_collapseRel`; the weight `3` comes from `R_r U - U R_r`), so `n` steps inside any
 open paths `w₁, w₂` change `openPathNormTrace` by at most `3 n ‖w₁‖ ‖w₂‖ / (q - 1)`
 (`abs_openPathNormTrace_sub_le_of_collapseSteps`). In particular deleting `U U` anywhere costs
 at most `3 ‖w₁‖ ‖w₂‖ / (q - 1)` (`abs_openPathNormTrace_drop_conf_sq_le`).
* Sections 4–5 (normalized Frobenius norms). A remainder of weight `W` has
 `‖R‖_F ≤ W / √|α|` (`normFrob_le_of_remBound`). Hence `‖U² - 1‖_F ≤ 2 / √(q - 1)`,
 `‖R_r U - U R_r‖_F ≤ 3 / √(q - 1)`, and `R_j U = d₀ U d₀ R_j` exactly; `d₀(1) = χ(1) = 1`
 and `R_j` fixes `1`, so the inversion has no puncture error. For every `π ∈ S₃`,
 `‖R_π U - m U m R_π‖_F ≤ 39 / √(q - 1)` with `m = 1` for `π ∈ {1, R_r}`, `m = d₀` for
 `π ∈ {R_j, R_j R_r}` and `m = d₁` for `π ∈ {R_r R_j, R_x}` (`normFrob_perm_conf_sub_le`, from
 the explicit derivations `steps_one`, …, `steps_Rx`).
* Section 6 (shapes). `TwoUCollapseShape P w`: some deterministic block `g` of `w` rewrites, in at
 most `64^{|g|}` steps and without increasing the final block length (intermediate rewrites may
 grow), to a block with at least two fewer conference steps,
 and the rewritten word lies in `P`. If `P` satisfies `thm:open`, so does this family, with `C`
 replaced by `C + 3` and `C_Q` by `max C_Q 64` (`openWordCancellationOn_twoUCollapseShape`).
 With `P` the union of the families already closed with no hypothesis (closed, collapse,
 mask-list and single-`U` shapes, `IsKnownClosedMellinOnlyPath`), `thm:open` holds on every
 rotation with no hypothesis (`openWordCancellationOn_twoUCollapsed`). The post-two-`U` residual
 family is the post-single-`U` residual family minus these paths.
* Section 7 (obstruction). If every deterministic block of a word has a reduced conference word
 longer than `confCount - 2`, no two-`U` collapse applies (`not_twoUCollapseShape_of_blocks`);
 for concrete words this is checked by `decide` over the finite list `detBlocks`.
* Sections 8–9 (witnesses). `[E_{1,0}, d₁, U, R_j, U, U]`, `[E_{1,0}, d₁, U, R_j, U, U, E_{1,0}]`
 and `[E_{1,0}, d₁, U, R_j, U, R_r, U]` were post-single-`U` residual and are now closed
 (`twoUWitnesses_closed`); they collapse to `[E_{1,0}, d₁, U, R_j]`, `[E_{1,0}, d₁, U, R_j,
 E_{1,0}]` and `[E_{1,0}, d₁, U, R_j R_r]`. `[E_{1,0}, d₁, U, R_j, U]` (pushed interior mask
 `d₀`) and `[E_{1,0}, d₁, U, R_j, E_{1,0}, U]` (conference steps separated by a Mellin letter)
 stay post-two-`U` residual (`isPostTwoUResidual_residualTwoUPath`,
 `isPostTwoUResidual_postWitnessPath`).
* Section 10. The literal frozen Row 5 conjunction
 `c_* ≤ √(4 · 0.35330 / 3) ∧ √(4 · 0.35330 / 3) < 0.68634297` from `lem:marginal` and
 `thm:open` on the post-two-`U` residual family
 (`cliqueBound_c68634297_of_marginal_and_postTwoUCollapseResidual`, with a decimal form).
* Section 11. Three words one might expect to be new were never residual:
 `[E_{1,0}, d₁, U, R_r, U]` is a marginal shape (its gap has empty reduced conference word),
 `[E_{1,0}, d₁, U, d₀, U]` is a closed odd tail, and `[E_{1,0}, d₁, U, d₀, U, E_{1,0}]` is a
 closed one-`d₁` shape.

What this module does not do.
* For a single Mellin letter the earlier classification already works with the normal form of the
 cyclic gap, which cancels every collapsible pair of conference steps. What is new for such words
 is that the collapse reaches the literal single-`U` shapes of `Row5AllSingleUClosed`, which are
 not stated through normal forms. By hand (not formalized beyond the instance of Section 11),
 the gap `h₁ U d₀ U h₂` has reduced conference word `[k, k ⊕ 2]` with `k` the label of `h₁`, so
 every such single-Mellin word was already an odd run, an odd tail or a marginal shape. The
 quadratic form `U d₀ U` and its cubic Legendre sums are therefore not treated here.
* It does not treat blocks whose pushed interior mask is nontrivial, such as `U R_j U ≈
 U d₀ U d₀ R_j`: by the obstruction of Section 7 no rewriting removes their conference steps.
 Bounding them needs character sums, for example Hasse's bound for the cubic sums in
 `U d₀ U`, and for `π ≠ 1` the diagonal sums do not factor.
* The constants (`3` per step, `39` in the table, the step bound `64^{|g|}`) are not sharp. The
 Frobenius bounds are `O(q^{-1/2})` as stated, but the trace comparisons use the stronger
 low-rank form, which costs `O(1/q)`.
* It does not describe what remains in the post-two-`U` residual family beyond the two witnesses
 above.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5TwoUCollapse

open Paley.FreeProb Paley.Arithmetic.Row5ExactFrozen Paley.Arithmetic.Row5ResidualSingleMellin
open Paley.Arithmetic.Row5AllSingleUClosed
open AppendixAAdmissible AppendixAL2
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Paley.FreeProb.Row5RuleAndCenterClosing (permR_mul_permR remBound_permR_confTorusOp_permR
  permTorusMat_mul_maskMat maskPermB)

/-! ## Section 1: the collapse calculus -/

section Calculus

/-- The local rewriting rules of the collapse calculus: the exact relations `DetRel` (`U U = 1`,
mask and permutation products, `R_1 = 1`, conjugation by `R_j`), the commutations
`R_r U = U R_r` and `R_j U = d₀ U d₀ R_j`, the exact commutations of `R_r` and `R_j` past a mask,
the trivial mask `d₀⁰ d₁⁰ = 1`, and the reverse of every rule. -/
inductive CollapseRel : List DetLetter → List DetLetter → Prop
  | base {l r : List DetLetter} : DetRel l r → CollapseRel l r
  | rConf : CollapseRel [.perm permRr, .confStep] [.confStep, .perm permRr]
  | jConf : CollapseRel [.perm permRj, .confStep]
      [.mask true false, .confStep, .mask true false, .perm permRj]
  | rMask (b₀ b₁ : Bool) : CollapseRel [.perm permRr, .mask b₀ b₁] [.mask b₁ b₀, .perm permRr]
  | jMask (b₀ b₁ : Bool) :
      CollapseRel [.perm permRj, .mask b₀ b₁] [.mask (xor b₀ b₁) b₁, .perm permRj]
  | maskOne : CollapseRel [.mask false false] []
  | symm {l r : List DetLetter} : CollapseRel l r → CollapseRel r l

/-- `CollapseSteps n g g'`: `g` rewrites to `g'` by `n` rules of `CollapseRel` in context. -/
inductive CollapseSteps : ℕ → List DetLetter → List DetLetter → Prop
  | refl (g : List DetLetter) : CollapseSteps 0 g g
  | step {n : ℕ} {pre l r suf g' : List DetLetter} :
      CollapseRel l r → CollapseSteps n (pre ++ r ++ suf) g' →
        CollapseSteps (n + 1) (pre ++ l ++ suf) g'

/-- One rule applied at an explicit position, then `n` more. -/
theorem CollapseSteps.refl' {g g' : List DetLetter} (h : g = g') : CollapseSteps 0 g g' :=
  h ▸ .refl g

theorem CollapseSteps.step' {n : ℕ} {g g₁ g' : List DetLetter} (pre suf : List DetLetter)
    {l r : List DetLetter} (h : CollapseRel l r) (hg : g = pre ++ l ++ suf)
    (hg₁ : g₁ = pre ++ r ++ suf) (hs : CollapseSteps n g₁ g') : CollapseSteps (n + 1) g g' := by
  subst hg hg₁
  exact .step h hs

/-- The number of conference steps in a deterministic word. -/
def confCount : List DetLetter → ℕ
  | [] => 0
  | .confStep :: g => confCount g + 1
  | .mask _ _ :: g => confCount g
  | .perm _ :: g => confCount g

/-- The number of conference steps in an open path. -/
def openConfCount : OpenPath → ℕ
  | [] => 0
  | .det .confStep :: w => openConfCount w + 1
  | _ :: w => openConfCount w

theorem openConfCount_map_det (g : List DetLetter) :
    openConfCount (g.map OpenLetter.det) = confCount g := by
  induction g with
  | nil => rfl
  | cons l g ih => cases l <;> simp [openConfCount, confCount, ih]

end Calculus

/-! ## Section 2: the normal form is invariant -/

section NormalForm

theorem permRj_mul_self : permRj * permRj = 1 := Equiv.swap_mul_self 0 1

theorem detNormalForm_perm_perm (π₁ π₂ : Equiv.Perm (Fin 3)) :
    detNormalForm [.perm π₁, .perm π₂] = detNormalForm [.perm (π₁ * π₂)] := by
  simp only [detNormalForm, detNormalFormMul, detNormalFormOfLetter, detNormalFormOne,
    actMask_mul, xorFin4_zero_left, mul_one, List.map_nil, List.nil_append,
    AppendixACofactor.reduceWord]

/-- **Every rule of the collapse calculus preserves the semidirect-product normal form.** -/
theorem detNormalForm_eq_of_collapseRel {l r : List DetLetter} (h : CollapseRel l r) :
    detNormalForm l = detNormalForm r := by
  induction h with
  | base h =>
    cases h with
    | conf => decide
    | mask b₀ b₁ c₀ c₁ => revert b₀ b₁ c₀ c₁; decide
    | perm π₁ π₂ => exact detNormalForm_perm_perm π₁ π₂
    | permOne => decide +kernel
    | jMask b₀ b₁ =>
      simp only [detNormalForm, detNormalFormMul, detNormalFormOfLetter, detNormalFormOne,
        mul_one, DetNormalForm.mk.injEq]
      revert b₀ b₁
      decide
    | jConf =>
      simp only [detNormalForm, detNormalFormMul, detNormalFormOfLetter, detNormalFormOne,
        mul_one, DetNormalForm.mk.injEq]
      decide
  | rConf => decide
  | jConf => decide
  | rMask b₀ b₁ => revert b₀ b₁; decide
  | jMask b₀ b₁ => revert b₀ b₁; decide
  | maskOne => decide
  | symm _ ih => exact ih.symm

theorem detNormalForm_eq_of_collapseSteps {n : ℕ} {g g' : List DetLetter}
    (h : CollapseSteps n g g') : detNormalForm g = detNormalForm g' := by
  induction h with
  | refl => rfl
  | @step n pre l r suf g' hr _ ih =>
    rw [← ih]
    simp only [detNormalForm_append, detNormalForm_eq_of_collapseRel hr]

/-- The reduced conference word has at most one label per conference step. -/
theorem length_confWord_le (g : List DetLetter) :
    (detNormalForm g).confWord.length ≤ confCount g := by
  induction g with
  | nil => exact Nat.zero_le _
  | cons l g ih =>
    refine (AppendixACofactor.reduceWord_length_le _).trans ?_
    cases l <;> simp [detNormalFormOfLetter, confCount, ih]

/-- **A two-step collapse needs a cancellation in the normal form**: if `g` rewrites to `g'`
with at least two fewer conference steps, then the reduced conference word of `g` is at least
two letters shorter than `confCount g`. -/
theorem length_confWord_add_two_le {n : ℕ} {g g' : List DetLetter} (h : CollapseSteps n g g')
    (hc : confCount g' + 2 ≤ confCount g) :
    (detNormalForm g).confWord.length + 2 ≤ confCount g := by
  rw [detNormalForm_eq_of_collapseSteps h]
  exact (Nat.add_le_add_right (length_confWord_le g') 2).trans hc

end NormalForm

/-! ## Section 3: puncture remainders of the collapse calculus -/

section Remainders

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem matOpNormLe_permTorusMat' (π : Equiv.Perm (Fin 3)) :
    Quartet.matOpNormLe (permTorusMat K π) 1 :=
  matOpNormLe_permTorusMat K π

/-- `R_r U - U R_r = (R_r U R_r - U) R_r + R_r U E₁`, from `R_r² = 1 - E₁`. -/
theorem permRr_conf_sub_eq :
    permTorusMat K permRr * confTorusOp K - confTorusOp K * permTorusMat K permRr =
      (permTorusMat K permRr * confTorusOp K * permTorusMat K permRr - confTorusOp K) *
          permTorusMat K permRr +
        permTorusMat K permRr * confTorusOp K * unitPunct K := by
  have h : permTorusMat K permRr * permTorusMat K permRr = 1 - unitPunct K :=
    permR_mul_permR
  simp only [Matrix.sub_mul, Matrix.mul_assoc, h, Matrix.mul_sub, Matrix.mul_one]
  abel

/-- **`R_r` commutes with `U` up to the punctures**: `R_r U - U R_r` has weight at most three,
supported on the row and column of `x = 1`. -/
theorem remBound_permRr_conf_sub (hq : Fintype.card K % 4 = 1) :
    RemBound (permTorusMat K permRr * confTorusOp K - confTorusOp K * permTorusMat K permRr)
      3 := by
  rw [permRr_conf_sub_eq]
  have h1 := (remBound_permR_confTorusOp_permR (K := K) hq).mul_right
    (matOpNormLe_permTorusMat' permRr)
  have h2 := (remBound_unitPunct (K := K)).mul_left
    (Quartet.matOpNormLe_mul (matOpNormLe_permTorusMat' permRr) (matOpNormLe_confTorusOp hq))
  exact (h1.add h2).mono (by norm_num)

/-- **`R_j U = d₀ U d₀ R_j` exactly on `Kˣ`.** -/
theorem permRj_conf_eq (hq : Fintype.card K % 4 = 1) :
    permTorusMat K permRj * confTorusOp K =
      maskMat K true false * confTorusOp K * maskMat K true false * permTorusMat K permRj := by
  have h1 : permTorusMat K permRj * permTorusMat K permRj = 1 := permJ_mul_permJ
  have h2 : permTorusMat K permRj * confTorusOp K * permTorusMat K permRj =
      maskMat K true false * confTorusOp K * maskMat K true false :=
    permJ_confTorusOp_permJ hq
  calc permTorusMat K permRj * confTorusOp K =
        permTorusMat K permRj * confTorusOp K *
          (permTorusMat K permRj * permTorusMat K permRj) := by
        rw [h1, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h2]

theorem maskPermB_permRr (b₀ b₁ : Bool) : maskPermB permRr b₀ b₁ = (b₁, b₀) := by
  revert b₀ b₁
  decide

theorem maskPermB_permRj (b₀ b₁ : Bool) : maskPermB permRj b₀ b₁ = (xor b₀ b₁, b₁) := by
  revert b₀ b₁
  decide

/-- **Every rule of the collapse calculus costs a remainder of weight at most three.** -/
theorem remBound_collapseRel (hq : Fintype.card K % 4 = 1) {l r : List DetLetter}
    (h : CollapseRel l r) :
    RemBound (evalOpenPath K hq (l.map OpenLetter.det) -
      evalOpenPath K hq (r.map OpenLetter.det)) 3 := by
  induction h with
  | base h => exact (remBound_detRel hq h).mono (by norm_num)
  | rConf =>
    simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
      Matrix.mul_one]
    exact remBound_permRr_conf_sub hq
  | jConf =>
    simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
      Matrix.mul_one, ← Matrix.mul_assoc, permRj_conf_eq hq, sub_self]
    exact remBound_zero.mono (by norm_num)
  | rMask b₀ b₁ =>
    simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
      Matrix.mul_one, permTorusMat_mul_maskMat hq, maskPermB_permRr, sub_self]
    exact remBound_zero.mono (by norm_num)
  | jMask b₀ b₁ =>
    simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
      Matrix.mul_one, permTorusMat_mul_maskMat hq, maskPermB_permRj, sub_self]
    exact remBound_zero.mono (by norm_num)
  | maskOne =>
    simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
      Matrix.mul_one, Row5RuleAndCenterClosing.maskMat_false_false, sub_self]
    exact remBound_zero.mono (by norm_num)
  | symm _ ih => simpa using ih.neg

/-- A rule inside arbitrary deterministic context costs weight at most three. -/
theorem remBound_collapseRel_context (hq : Fintype.card K % 4 = 1)
    {pre l r suf : List DetLetter} (h : CollapseRel l r) :
    RemBound (evalOpenPath K hq ((pre ++ l ++ suf).map OpenLetter.det) -
      evalOpenPath K hq ((pre ++ r ++ suf).map OpenLetter.det)) 3 := by
  rw [evalOpenPath_map_det_append3, evalOpenPath_map_det_append3, ← Matrix.sub_mul,
    ← Matrix.mul_sub]
  have h2 := ((remBound_collapseRel hq h).mul_left (matOpNormLe_evalDetPath hq pre)).mul_right
    (matOpNormLe_evalDetPath hq suf)
  simpa using h2

/-- **Master comparison for the collapse calculus.** `n` steps cost weight at most `3 n`. -/
theorem remBound_of_collapseSteps (hq : Fintype.card K % 4 = 1) {n : ℕ}
    {g g' : List DetLetter} (h : CollapseSteps n g g') :
    RemBound (evalOpenPath K hq (g.map OpenLetter.det) -
      evalOpenPath K hq (g'.map OpenLetter.det)) (3 * n) := by
  induction h with
  | refl g => simpa using (remBound_zero (ι := Kˣ))
  | @step n pre l r suf g' hr _ ih =>
    have e : evalOpenPath K hq ((pre ++ l ++ suf).map OpenLetter.det) -
        evalOpenPath K hq (g'.map OpenLetter.det) =
        (evalOpenPath K hq ((pre ++ l ++ suf).map OpenLetter.det) -
          evalOpenPath K hq ((pre ++ r ++ suf).map OpenLetter.det)) +
        (evalOpenPath K hq ((pre ++ r ++ suf).map OpenLetter.det) -
          evalOpenPath K hq (g'.map OpenLetter.det)) := by abel
    rw [e]
    refine ((remBound_collapseRel_context hq hr).add ih).mono ?_
    push_cast
    linarith

/-- **Trace comparison inside any open path**: rewriting a deterministic block in `n` steps of
the collapse calculus changes `openPathNormTrace` by at most `3 n ‖w₁‖ ‖w₂‖ / (q - 1)`, for all
open paths `w₁, w₂` (ordinary and Mellin insertions allowed), unconditionally. -/
theorem abs_openPathNormTrace_sub_le_of_collapseSteps (hq : Fintype.card K % 4 = 1) {n : ℕ}
    {g g' : List DetLetter} (h : CollapseSteps n g g') (w₁ w₂ : OpenPath) :
    |openPathNormTrace K hq (w₁ ++ g.map OpenLetter.det ++ w₂) -
      openPathNormTrace K hq (w₁ ++ g'.map OpenLetter.det ++ w₂)| ≤
      3 * n * openPathNormBound w₁ * openPathNormBound w₂ / ((Fintype.card K : ℝ) - 1) := by
  have hR := (remBound_of_collapseSteps hq h).abs_normTrace_mul_mul_le
    (matOpNormLe_evalOpenPath_uncond hq w₁) (matOpNormLe_evalOpenPath_uncond hq w₂)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_div, card_units_eq_sub_one] at hR
  simp only [openPathNormTrace, evalOpenPath_append, card_units_eq_sub_one]
  exact hR.trans_eq (by ring)

/-- **Deleting `U U` anywhere** costs at most `3 ‖w₁‖ ‖w₂‖ / (q - 1)`, unconditionally. -/
theorem abs_openPathNormTrace_drop_conf_sq_le (hq : Fintype.card K % 4 = 1)
    (w₁ w₂ : OpenPath) :
    |openPathNormTrace K hq (w₁ ++ [.det .confStep, .det .confStep] ++ w₂) -
      openPathNormTrace K hq (w₁ ++ w₂)| ≤
      3 * openPathNormBound w₁ * openPathNormBound w₂ / ((Fintype.card K : ℝ) - 1) := by
  have h : CollapseSteps 1 [DetLetter.confStep, .confStep] [] :=
    .step' [] [] (.base .conf) rfl rfl (.refl _)
  simpa using abs_openPathNormTrace_sub_le_of_collapseSteps hq h w₁ w₂

end Remainders

/-! ## Section 4: normalized Frobenius norms -/

section Frobenius

variable {α : Type*} [Fintype α]

/-- The squared Frobenius norm as a dot product over `α × α`. -/
theorem frobSq_eq_dotProduct (M : Matrix α α ℝ) :
    frobSq M = (fun p : α × α => M p.1 p.2) ⬝ᵥ (fun p : α × α => M p.1 p.2) := by
  simp only [frobSq, dotProduct, ← sq]
  rw [← Fintype.sum_prod_type']

theorem sqrt_frobSq_add_le (M N : Matrix α α ℝ) :
    Real.sqrt (frobSq (M + N)) ≤ Real.sqrt (frobSq M) + Real.sqrt (frobSq N) := by
  have hM : Real.sqrt (frobSq M) = vecNorm (fun p : α × α => M p.1 p.2) := by
    rw [frobSq_eq_dotProduct]
    rfl
  have hN : Real.sqrt (frobSq N) = vecNorm (fun p : α × α => N p.1 p.2) := by
    rw [frobSq_eq_dotProduct]
    rfl
  have hMN : Real.sqrt (frobSq (M + N)) =
      vecNorm ((fun p : α × α => M p.1 p.2) + fun p : α × α => N p.1 p.2) := by
    rw [frobSq_eq_dotProduct]
    rfl
  rw [hM, hN, hMN]
  exact vecNorm_add_le _ _

theorem sqrt_frobSq_vecMulVec (u v : α → ℝ) :
    Real.sqrt (frobSq (Matrix.vecMulVec u v)) = vecNorm u * vecNorm v := by
  have e : frobSq (Matrix.vecMulVec u v) = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    rw [frobSq, dotProduct, dotProduct, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.vecMulVec_apply]
    ring
  rw [e, vecNorm, vecNorm, Real.sqrt_mul (Quartet.dotProduct_self_nonneg u)]

theorem sqrt_frobSq_rankOneSum_le (L : List ((α → ℝ) × (α → ℝ))) :
    Real.sqrt (frobSq (rankOneSum L)) ≤ rankOneWeight L := by
  induction L with
  | nil => simp [frobSq]
  | cons t L ih =>
    rw [rankOneSum_cons, rankOneWeight_cons]
    refine (sqrt_frobSq_add_le _ _).trans (add_le_add ?_ ih)
    rw [sqrt_frobSq_vecMulVec]
    rfl

/-- **A low-rank remainder is small in normalized Frobenius norm**: `RemBound R W` gives
`‖R‖_F ≤ W / √|α|`. -/
theorem normFrob_le_of_remBound {R : Matrix α α ℝ} {W : ℝ} (h : RemBound R W) :
    normFrob R ≤ W / Real.sqrt (Fintype.card α) := by
  obtain ⟨L, rfl, hL⟩ := h
  rw [normFrob, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), Real.sqrt_inv,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((sqrt_frobSq_rankOneSum_le L).trans hL)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

end Frobenius

/-! ## Section 5: the `S₃` table in normalized Frobenius norm -/

section Table

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- `n` steps of the collapse calculus move a matrix by at most `3 n / √(q - 1)` in normalized
Frobenius norm. -/
theorem normFrob_sub_le_of_collapseSteps (hq : Fintype.card K % 4 = 1) {n : ℕ}
    {g g' : List DetLetter} (h : CollapseSteps n g g') :
    normFrob (evalOpenPath K hq (g.map OpenLetter.det) -
      evalOpenPath K hq (g'.map OpenLetter.det)) ≤
      3 * n / Real.sqrt ((Fintype.card K : ℝ) - 1) := by
  have := normFrob_le_of_remBound (remBound_of_collapseSteps hq h)
  rwa [card_units_eq_sub_one] at this

/-- **`U² = 1` in normalized Frobenius norm**: `‖U² - 1‖_F ≤ 2 / √(q - 1)`. -/
theorem normFrob_conf_sq_sub_one_le (hq : Fintype.card K % 4 = 1) :
    normFrob (confTorusOp K * confTorusOp K - 1) ≤ 2 / Real.sqrt ((Fintype.card K : ℝ) - 1) := by
  have h := normFrob_le_of_remBound (remBound_confRem (K := K) hq).neg
  rw [card_units_eq_sub_one] at h
  rwa [confTorusOp_mul_self hq, sub_sub_cancel_left]

/-- **`R_r U = U R_r` in normalized Frobenius norm**: `‖R_r U - U R_r‖_F ≤ 3 / √(q - 1)`. -/
theorem normFrob_permRr_conf_sub_le (hq : Fintype.card K % 4 = 1) :
    normFrob (permTorusMat K permRr * confTorusOp K - confTorusOp K * permTorusMat K permRr) ≤
      3 / Real.sqrt ((Fintype.card K : ℝ) - 1) := by
  have h := normFrob_le_of_remBound (remBound_permRr_conf_sub (K := K) hq)
  rwa [card_units_eq_sub_one] at h

/-- **`R_j U = d₀ U d₀ R_j` exactly**, so the normalized Frobenius error is zero. -/
theorem normFrob_permRj_conf_sub_eq_zero (hq : Fintype.card K % 4 = 1) :
    normFrob (permTorusMat K permRj * confTorusOp K -
      maskMat K true false * confTorusOp K * maskMat K true false * permTorusMat K permRj) = 0 := by
  rw [permRj_conf_eq hq, sub_self]
  simp [normFrob, frobSq]

/-- A table entry `R_π U ≈ m U m R_π` from a derivation in the collapse calculus. -/
theorem normFrob_perm_conf_of_steps (hq : Fintype.card K % 4 = 1) {π : Equiv.Perm (Fin 3)}
    {b₀ b₁ : Bool} {n : ℕ}
    (h : CollapseSteps n [.perm π, .confStep] [.mask b₀ b₁, .confStep, .mask b₀ b₁, .perm π]) :
    normFrob (permTorusMat K π * confTorusOp K -
      maskMat K b₀ b₁ * confTorusOp K * maskMat K b₀ b₁ * permTorusMat K π) ≤
      3 * n / Real.sqrt ((Fintype.card K : ℝ) - 1) := by
  have := normFrob_sub_le_of_collapseSteps (K := K) hq h
  simpa [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_assoc] using this

/-- `R_1 U = 1 U 1 R_1`. -/
theorem steps_one :
    CollapseSteps 4 [.perm 1, .confStep]
      [.mask false false, .confStep, .mask false false, .perm 1] :=
  .step' [] [.confStep] (.base .permOne) rfl rfl <|
  .step' [.confStep] [] (.symm (.base .permOne)) rfl rfl <|
  .step' [] [.confStep, .perm 1] (.symm .maskOne) rfl rfl <|
  .step' [.mask false false, .confStep] [.perm 1] (.symm .maskOne) rfl rfl <| .refl' rfl

/-- `R_r U ≈ 1 U 1 R_r`. -/
theorem steps_Rr :
    CollapseSteps 3 [.perm permRr, .confStep]
      [.mask false false, .confStep, .mask false false, .perm permRr] :=
  .step' [] [] .rConf rfl rfl <|
  .step' [] [.confStep, .perm permRr] (.symm .maskOne) rfl rfl <|
  .step' [.mask false false, .confStep] [.perm permRr] (.symm .maskOne) rfl rfl <| .refl' rfl

/-- `R_j U = d₀ U d₀ R_j`. -/
theorem steps_Rj :
    CollapseSteps 1 [.perm permRj, .confStep]
      [.mask true false, .confStep, .mask true false, .perm permRj] :=
  .step' [] [] .jConf rfl rfl <| .refl' rfl

/-- `R_j R_r U ≈ d₀ U d₀ R_j R_r`. -/
theorem steps_RjRr :
    CollapseSteps 4 [.perm (permRj * permRr), .confStep]
      [.mask true false, .confStep, .mask true false, .perm (permRj * permRr)] :=
  .step' [] [.confStep] (.symm (.base (.perm _ _))) rfl rfl <|
  .step' [.perm permRj] [] .rConf rfl rfl <|
  .step' [] [.perm permRr] .jConf rfl rfl <|
  .step' [.mask true false, .confStep, .mask true false] [] (.base (.perm _ _)) rfl rfl <|
  .refl' rfl

/-- `R_r R_j U ≈ d₁ U d₁ R_r R_j`. -/
theorem steps_RrRj :
    CollapseSteps 6 [.perm (permRr * permRj), .confStep]
      [.mask false true, .confStep, .mask false true, .perm (permRr * permRj)] :=
  .step' [] [.confStep] (.symm (.base (.perm _ _))) rfl rfl <|
  .step' [.perm permRr] [] .jConf rfl rfl <|
  .step' [] [.confStep, .mask true false, .perm permRj] (.rMask true false) rfl rfl <|
  .step' [.mask false true] [.mask true false, .perm permRj] .rConf rfl rfl <|
  .step' [.mask false true, .confStep] [.perm permRj] (.rMask true false) rfl rfl <|
  .step' [.mask false true, .confStep, .mask false true] [] (.base (.perm _ _)) rfl rfl <|
  .refl' rfl

/-- `R_x U ≈ d₁ U d₁ R_x`, with `R_x = R_j R_r R_j`. -/
theorem steps_Rx :
    CollapseSteps 13 [.perm permRx, .confStep]
      [.mask false true, .confStep, .mask false true, .perm permRx] :=
  .step' [] [.confStep] (.symm (.base (.perm (permRj * permRr) permRj))) rfl rfl <|
  .step' [.perm (permRj * permRr)] [] .jConf rfl rfl <|
  .step' [] [.mask true false, .confStep, .mask true false, .perm permRj]
    (.symm (.base (.perm _ _))) rfl rfl <|
  .step' [.perm permRj] [.confStep, .mask true false, .perm permRj] (.rMask true false)
    rfl rfl <|
  .step' [.perm permRj, .mask false true] [.mask true false, .perm permRj] .rConf rfl rfl <|
  .step' [.perm permRj, .mask false true, .confStep] [.perm permRj] (.rMask true false)
    rfl rfl <|
  .step' [] [.confStep, .mask false true, .perm permRr, .perm permRj] (.jMask false true)
    rfl rfl <|
  .step' [.mask true true] [.mask false true, .perm permRr, .perm permRj] .jConf rfl rfl <|
  .step' [] [.confStep, .mask true false, .perm permRj, .mask false true, .perm permRr,
    .perm permRj] (.base (.mask true true true false)) rfl rfl <|
  .step' [.mask false true, .confStep, .mask true false] [.perm permRr, .perm permRj]
    (.jMask false true) rfl rfl <|
  .step' [.mask false true, .confStep] [.perm permRj, .perm permRr, .perm permRj]
    (.base (.mask true false true true)) rfl rfl <|
  .step' [.mask false true, .confStep, .mask false true] [.perm permRj]
    (.base (.perm _ _)) rfl rfl <|
  .step' [.mask false true, .confStep, .mask false true] [] (.base (.perm _ _)) rfl rfl <|
  .refl' rfl

theorem three_mul_div_le {n : ℕ} (hn : n ≤ 13) (x : ℝ) (hx : 0 ≤ x) :
    3 * (n : ℝ) / x ≤ 39 / x :=
  div_le_div_of_nonneg_right (by
    have : (n : ℝ) ≤ 13 := by exact_mod_cast hn
    linarith) hx

/-- **The `S₃` table.** For every mark permutation `π` there is a Klein mask `m` with
`‖R_π U - m U m R_π‖_F ≤ 39 / √(q - 1)`: `m = 1` for `π ∈ {1, R_r}`, `m = d₀` for
`π ∈ {R_j, R_j R_r}`, and `m = d₁` for `π ∈ {R_r R_j, R_x}`. -/
theorem normFrob_perm_conf_sub_le (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3)) :
    ∃ b₀ b₁ : Bool, normFrob (permTorusMat K π * confTorusOp K -
      maskMat K b₀ b₁ * confTorusOp K * maskMat K b₀ b₁ * permTorusMat K π) ≤
      39 / Real.sqrt ((Fintype.card K : ℝ) - 1) := by
  have hs := Real.sqrt_nonneg ((Fintype.card K : ℝ) - 1)
  rcases perm_cases π with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, (normFrob_perm_conf_of_steps hq steps_one).trans
      (three_mul_div_le (by norm_num) _ hs)⟩
  · exact ⟨_, _, (normFrob_perm_conf_of_steps hq steps_Rj).trans
      (three_mul_div_le (by norm_num) _ hs)⟩
  · exact ⟨_, _, (normFrob_perm_conf_of_steps hq steps_Rr).trans
      (three_mul_div_le (by norm_num) _ hs)⟩
  · exact ⟨_, _, (normFrob_perm_conf_of_steps hq steps_RjRr).trans
      (three_mul_div_le (by norm_num) _ hs)⟩
  · exact ⟨_, _, (normFrob_perm_conf_of_steps hq steps_RrRj).trans
      (three_mul_div_le (by norm_num) _ hs)⟩
  · exact ⟨_, _, (normFrob_perm_conf_of_steps hq steps_Rx).trans
      (three_mul_div_le (by norm_num) _ hs)⟩

end Table

/-! ## Section 6: the two-`U` collapse shapes -/

section Shapes

/-- Every letter has operator-norm bound at most `64^L` of its complexity. -/
theorem openLetterNormBound_le (s : OpenLetter) :
    openLetterNormBound s ≤ 64 ^ s.complexity := by
  cases s with
  | det l => simp [openLetterNormBound, OpenLetter.complexity]
  | ordinary d =>
    have h1 : max d 1 ≤ 2 ^ d := max_le (Nat.lt_two_pow_self).le Nat.one_le_two_pow
    have h2 : 2 ^ d ≤ 64 ^ d := Nat.pow_le_pow_left (by norm_num) d
    simp only [openLetterNormBound, OpenLetter.complexity]
    exact_mod_cast h1.trans h2
  | mellin a b =>
    simp only [openLetterNormBound]
    push_cast
    exact mellin_factor_le_sixtyFour a b

theorem openPathNormBound_le (w : OpenPath) :
    0 ≤ openPathNormBound w ∧ openPathNormBound w ≤ 64 ^ wordComplexity w := by
  induction w with
  | nil => simp [openPathNormBound, wordComplexity_nil]
  | cons s w ih =>
    have e : openPathNormBound (s :: w) = openLetterNormBound s * openPathNormBound w := by
      simp [openPathNormBound]
    rw [e, wordComplexity_cons, pow_add]
    exact ⟨mul_nonneg (openLetterNormBound_nonneg s) ih.1, mul_le_mul (openLetterNormBound_le s)
      ih.2 ih.1 (by positivity)⟩

/-- **The two-`U` collapse shapes over a family `P`**: a deterministic block `g` of the word
rewrites in the collapse calculus, in at most `64^{|g|}` steps and without growing, to a block
`g'` with at least two fewer conference steps, and the rewritten word lies in `P`. -/
def TwoUCollapseShape (P : OpenPath → Prop) (w : OpenPath) : Prop :=
  ∃ (w₁ w₂ : OpenPath) (g g' : List DetLetter) (n : ℕ),
    w = w₁ ++ g.map OpenLetter.det ++ w₂ ∧ CollapseSteps n g g' ∧ (n : ℝ) ≤ 64 ^ g.length ∧
      g'.length ≤ g.length ∧ confCount g' + 2 ≤ confCount g ∧
      P (w₁ ++ g'.map OpenLetter.det ++ w₂)

/-- **`thm:open` passes through a two-`U` collapse**: if `P` satisfies `thm:open`, so do the
words that collapse into `P`, with `C` replaced by `C + 3` and `C_Q` by `max C_Q 64`. -/
theorem openWordCancellationOn_twoUCollapseShape {P : OpenPath → Prop}
    (hP : OpenWordCancellationOn P) : OpenWordCancellationOn (TwoUCollapseShape P) := by
  obtain ⟨C, Cq, hC, hCq, hall⟩ := hP
  refine ⟨C + 3, max Cq 64, by positivity, hCq.trans (le_max_left _ _), ?_⟩
  rintro w ⟨w₁, w₂, g, g', n, rfl, hs, hn, hlen, -, hP'⟩ F _ _ _ hq hchar
  set M := max Cq 64 with hMdef
  have hM1 : 1 ≤ M := hCq.trans (le_max_left _ _)
  have hL : wordComplexity (w₁ ++ g.map OpenLetter.det ++ w₂) =
      wordComplexity w₁ + g.length + wordComplexity w₂ := by
    simp only [wordComplexity_append, wordComplexity_map_det]
  have hL' : wordComplexity (w₁ ++ g'.map OpenLetter.det ++ w₂) ≤
      wordComplexity (w₁ ++ g.map OpenLetter.det ++ w₂) := by
    simp only [wordComplexity_append, wordComplexity_map_det]
    omega
  set L := wordComplexity (w₁ ++ g.map OpenLetter.det ++ w₂)
  have h1 := hall _ hP' F hq hchar
  have h2 := abs_openPathNormTrace_sub_le_of_collapseSteps hq hs w₁ w₂
  have hpow : Cq ^ wordComplexity (w₁ ++ g'.map OpenLetter.det ++ w₂) ≤ M ^ L :=
    (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _).trans (pow_le_pow_right₀ hM1 hL')
  obtain ⟨hB₁0, hB₁⟩ := openPathNormBound_le w₁
  obtain ⟨hB₂0, hB₂⟩ := openPathNormBound_le w₂
  have hnorm : 3 * (n : ℝ) * openPathNormBound w₁ * openPathNormBound w₂ ≤ 3 * M ^ L := by
    have h64 : (64 : ℝ) ^ L ≤ M ^ L := pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _
    have hprod : (n : ℝ) * openPathNormBound w₁ * openPathNormBound w₂ ≤ 64 ^ L := by
      rw [hL, pow_add, pow_add]
      calc (n : ℝ) * openPathNormBound w₁ * openPathNormBound w₂
          ≤ 64 ^ g.length * 64 ^ wordComplexity w₁ * 64 ^ wordComplexity w₂ := by gcongr
        _ = _ := by ring
    nlinarith
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hs0 : 0 < Real.sqrt (Fintype.card F : ℝ) := Real.sqrt_pos.mpr hq0
  have hsq : Real.sqrt (Fintype.card F : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
    have := sqrt_card_le_card_units hq
    rwa [AppendixAMellinStep.card_units_real hq] at this
  have hX0 : 0 ≤ 3 * (n : ℝ) * openPathNormBound w₁ * openPathNormBound w₂ := by positivity
  have h3 : 3 * (n : ℝ) * openPathNormBound w₁ * openPathNormBound w₂ /
      ((Fintype.card F : ℝ) - 1) ≤ 3 * M ^ L / Real.sqrt (Fintype.card F : ℝ) :=
    (div_le_div_of_nonneg_left hX0 hs0 hsq).trans (div_le_div_of_nonneg_right hnorm hs0.le)
  have h4 : C * Cq ^ wordComplexity (w₁ ++ g'.map OpenLetter.det ++ w₂) /
      Real.sqrt (Fintype.card F : ℝ) ≤ C * M ^ L / Real.sqrt (Fintype.card F : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) hs0.le
  calc |openPathNormTrace F hq (w₁ ++ g.map OpenLetter.det ++ w₂)|
      ≤ |openPathNormTrace F hq (w₁ ++ g'.map OpenLetter.det ++ w₂)| +
          |openPathNormTrace F hq (w₁ ++ g.map OpenLetter.det ++ w₂) -
            openPathNormTrace F hq (w₁ ++ g'.map OpenLetter.det ++ w₂)| := by
        have := abs_add_le (openPathNormTrace F hq (w₁ ++ g'.map OpenLetter.det ++ w₂))
          (openPathNormTrace F hq (w₁ ++ g.map OpenLetter.det ++ w₂) -
            openPathNormTrace F hq (w₁ ++ g'.map OpenLetter.det ++ w₂))
        rwa [add_sub_cancel] at this
    _ ≤ C * M ^ L / Real.sqrt (Fintype.card F : ℝ) +
          3 * M ^ L / Real.sqrt (Fintype.card F : ℝ) := add_le_add (h1.trans h4) (h2.trans h3)
    _ = (C + 3) * M ^ L / Real.sqrt (Fintype.card F : ℝ) := by ring

/-- `thm:open` passes to cyclic rotations. -/
theorem openWordCancellationOn_rotClosure {P : OpenPath → Prop}
    (h : OpenWordCancellationOn P) : OpenWordCancellationOn (RotClosure P) := by
  obtain ⟨C, Cq, hC, hCq, hall⟩ := h
  refine ⟨C, Cq, hC, hCq, ?_⟩
  rintro w ⟨x, y, rfl, hw⟩ F _ _ _ hq hchar
  rw [openPathNormTrace_append_comm, wordComplexity_append_comm]
  exact hall _ hw F hq hchar

/-- The Mellin-only paths already closed with no hypothesis by the earlier modules: closed
shapes, collapse shapes, mask lists and non-degenerate single-`U` gaps, up to rotation. -/
def IsKnownClosedMellinOnlyPath (w : OpenPath) : Prop :=
  IsClosedMellinOnlyPath w ∨ IsCollapseMellinOnlyPath w ∨ IsMaskListMellinOnlyPath w ∨
    IsSingleUClosedShape w

theorem openWordCancellationOn_knownClosed :
    OpenWordCancellationOn IsKnownClosedMellinOnlyPath :=
  openWordCancellationOn_or openWordCancellationOn_closed
    (openWordCancellationOn_or openWordCancellationOn_collapse
      (openWordCancellationOn_or openWordCancellationOn_maskList
        openWordCancellationOn_singleUClosedShape))

/-- **The two-`U` collapsed paths**: some rotation collapses two conference steps into a path
that is already closed. -/
def IsTwoUCollapsedShape (w : OpenPath) : Prop :=
  RotClosure (TwoUCollapseShape IsKnownClosedMellinOnlyPath) w

/-- **`thm:open` holds on every two-`U` collapsed path, with no hypothesis.** -/
theorem openWordCancellationOn_twoUCollapsed : OpenWordCancellationOn IsTwoUCollapsedShape :=
  openWordCancellationOn_rotClosure
    (openWordCancellationOn_twoUCollapseShape openWordCancellationOn_knownClosed)

/-- **The post-two-`U` residual family**: the post-single-`U` residual family minus the two-`U`
collapsed paths. -/
def IsPostTwoUCollapseResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostSingleUResidualMellinOnlyPath w ∧ ¬ IsTwoUCollapsedShape w

/-- `thm:open` on the post-two-`U` residual family gives it on the post-single-`U` family. -/
theorem openWordCancellationOn_postSingleU_of_postTwoU
    (hres : OpenWordCancellationOn IsPostTwoUCollapseResidualMellinOnlyPath) :
    OpenWordCancellationOn IsPostSingleUResidualMellinOnlyPath := by
  refine (openWordCancellationOn_or openWordCancellationOn_twoUCollapsed hres).mono
    fun w hw => ?_
  by_cases h : IsTwoUCollapsedShape w
  · exact .inl h
  · exact .inr ⟨hw, h⟩

end Shapes

/-! ## Section 7: deterministic blocks and an obstruction to collapsing -/

section Blocks

/-- The deterministic words `g` such that `g.map det` is a prefix of the path. -/
def detPrefixes : OpenPath → List (List DetLetter)
  | [] => [[]]
  | .det l :: w => [] :: (detPrefixes w).map (l :: ·)
  | .ordinary _ :: _ => [[]]
  | .mellin _ _ :: _ => [[]]

/-- The deterministic words `g` such that `g.map det` is a contiguous block of the path. -/
def detBlocks : OpenPath → List (List DetLetter)
  | [] => [[]]
  | s :: w => detPrefixes (s :: w) ++ detBlocks w

theorem nil_mem_detPrefixes (w : OpenPath) : [] ∈ detPrefixes w := by
  rcases w with _ | ⟨s, w⟩
  · simp [detPrefixes]
  · cases s <;> simp [detPrefixes]

theorem mem_detPrefixes (g : List DetLetter) (w : OpenPath) :
    g ∈ detPrefixes (g.map OpenLetter.det ++ w) := by
  induction g with
  | nil => exact nil_mem_detPrefixes w
  | cons l g ih =>
    simp only [List.map_cons, List.cons_append, detPrefixes, List.mem_cons, List.mem_map,
      reduceCtorEq, false_or]
    exact ⟨g, ih, rfl⟩

theorem mem_detBlocks (w₁ : OpenPath) (g : List DetLetter) (w₂ : OpenPath) :
    g ∈ detBlocks (w₁ ++ g.map OpenLetter.det ++ w₂) := by
  induction w₁ with
  | nil =>
    rw [List.nil_append]
    rcases h : g.map OpenLetter.det ++ w₂ with _ | ⟨s, w⟩
    · rw [List.append_eq_nil_iff, List.map_eq_nil_iff] at h
      rw [h.1]
      simp [detBlocks]
    · rw [detBlocks, ← h]
      exact List.mem_append_left _ (mem_detPrefixes g w₂)
  | cons s w₁ ih =>
    rw [List.cons_append, List.cons_append, detBlocks]
    exact List.mem_append_right _ (by simpa using ih)

/-- **An obstruction to two-`U` collapse**: if every deterministic block `g` of `r` has a
reduced conference word of length more than `confCount g - 2`, then no two-`U` collapse applies
to `r`, whatever the target family. The normal form is invariant under the calculus, so a block
that loses two conference steps must show a cancellation in its normal form. -/
theorem not_twoUCollapseShape_of_blocks {P : OpenPath → Prop} {r : OpenPath}
    (h : ∀ g ∈ detBlocks r, confCount g < (detNormalForm g).confWord.length + 2) :
    ¬ TwoUCollapseShape P r := by
  rintro ⟨w₁, w₂, g, g', n, rfl, hs, -, -, hc, -⟩
  have h1 := h g (mem_detBlocks w₁ g w₂)
  have h2 := length_confWord_add_two_le hs hc
  omega

end Blocks

/-! ## Section 8: excluding the earlier shapes, rotation by rotation -/

section Exclusion

open MellinOpenWord

theorem confCount_splitMasks : ∀ g : List DetLetter, confCount (splitMasks g).2 = confCount g
  | [] => rfl
  | .mask _ _ :: g => by simp only [splitMasks, confCount]; exact confCount_splitMasks g
  | .perm _ :: _ => rfl
  | .confStep :: _ => rfl

/-- A mask-list gap has exactly one conference step. -/
theorem confCount_of_isMaskListGap {g : List DetLetter} {k₁ k₂ : Bool × Bool}
    {π : Equiv.Perm (Fin 3)} (h : IsMaskListGap g k₁ k₂ π) : confCount g = 1 := by
  obtain ⟨g', h1, h2⟩ := h
  have e1 := confCount_splitMasks g
  rw [h1] at e1
  have e2 := confCount_splitMasks g'
  rcases h2 with ⟨h2, -⟩ | h2 <;> rw [h2] at e2 <;> simp only [confCount] at e1 e2 <;> omega

/-- A list containing `E_{1,0}`, or with a number of conference steps other than one. -/
def TailOK (l : OpenPath) : Prop := OpenLetter.mellin 1 0 ∈ l ∨ openConfCount l ≠ 1

theorem ne_map_det_of_tailOK {l : OpenPath} (hl : TailOK l) {g : List DetLetter}
    {k₁ k₂ : Bool × Bool} {π : Equiv.Perm (Fin 3)} (hg : IsMaskListGap g k₁ k₂ π) :
    l ≠ g.map OpenLetter.det := by
  rintro rfl
  rcases hl with h | h
  · simp at h
  · rw [openConfCount_map_det, confCount_of_isMaskListGap hg] at h
    exact h rfl

theorem getLast?_cons_append_singleton (s : OpenLetter) (l : OpenPath) (x : OpenLetter) :
    (s :: (l ++ [x])).getLast? = some x := by
  rw [← List.cons_append, List.getLast?_concat]

theorem not_maskListShape_of' {r : OpenPath} (h₁ : TailOK r.tail)
    (h₂ : TailOK r.tail.dropLast ∨ ∀ c d : ℕ, r.getLast? ≠ some (.mellin c d)) :
    ¬ MaskListShape r := by
  rintro ⟨g, ⟨k₁, k₂, π, hg, -⟩, ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩⟩
  · exact ne_map_det_of_tailOK h₁ hg rfl
  · rcases h₂ with h₂ | h₂
    · exact ne_map_det_of_tailOK h₂ hg (by simp)
    · exact h₂ c d List.getLast?_concat

theorem not_singleUClosedShape_of' {r : OpenPath} (h₁ : TailOK r.tail)
    (h₂ : TailOK r.tail.dropLast ∨ ∀ c d : ℕ, r.getLast? ≠ some (.mellin c d)) :
    ¬ SingleUClosedShape r := by
  rintro ⟨_, ⟨g, rfl, ⟨k₁, k₂, π, hg, -⟩⟩, ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩⟩
  · exact ne_map_det_of_tailOK h₁ hg rfl
  · rcases h₂ with h₂ | h₂
    · exact ne_map_det_of_tailOK h₂ hg (by simp)
    · exact h₂ c d (getLast?_cons_append_singleton _ _ _)

/-- A rotation that lies in none of the shapes closed by the earlier modules. -/
def Excluded (r : OpenPath) : Prop :=
  (¬ ClosedShape r ∧ ¬ MarginalShape r) ∧ ¬ CollapseShape r ∧ ¬ MaskListShape r ∧
    ¬ SingleUClosedShape r

theorem excluded_of_core {r : OpenPath} (hcm : ¬ ClosedShape r ∧ ¬ MarginalShape r)
    (h₁ : r.tail ∉ collapsingGaps) (h₂ : r.tail.dropLast ∉ collapsingGaps) (k₁ : TailOK r.tail)
    (k₂ : TailOK r.tail.dropLast ∨ ∀ c d : ℕ, r.getLast? ≠ some (.mellin c d)) : Excluded r :=
  ⟨hcm, not_collapseShape_of h₁ h₂, not_maskListShape_of' k₁ k₂,
    not_singleUClosedShape_of' k₁ k₂⟩

/-- A single-Mellin rotation whose cyclic gap has odd labels and nontrivial permutation. -/
theorem excluded_single {r : OpenPath} {π : Equiv.Perm (Fin 3)} {nf : DetNormalForm}
    (hnfE : ¬ EvenLabels nf) (hnfp : nf.perm ≠ 1) (hperm : .det (.perm π) ∈ r)
    (hcount : countMellin r = 1)
    (hsingle : ∀ G : ℕ → ℕ → DetNormalForm → Prop, SingleGapShape G r → G 1 0 nf)
    {t : OpenLetter} (ht : ¬ dilationLetter t) (hmem : t ∈ r.dropLast.dropLast)
    (h₁ : r.tail ∉ collapsingGaps) (h₂ : r.tail.dropLast ∉ collapsingGaps) (k₁ : TailOK r.tail)
    (k₂ : TailOK r.tail.dropLast ∨ ∀ c d : ℕ, r.getLast? ≠ some (.mellin c d)) : Excluded r :=
  excluded_of_core (not_closed_marginal_of_single hnfE hnfp hperm hcount hsingle
    (not_dilationPermShape_of_mem ht hmem)) h₁ h₂ k₁ k₂

/-- A multi-Mellin rotation containing `R_j` and a conference step. -/
theorem excluded_multi {r : OpenPath} (hperm : .det (.perm permRj) ∈ r)
    (hconf : .det .confStep ∈ r) (hcount : countMellin r ≠ 1) {t : OpenLetter}
    (ht : ¬ dilationLetter t) (hmem : t ∈ r.dropLast.dropLast) (h₁ : r.tail ∉ collapsingGaps)
    (h₂ : r.tail.dropLast ∉ collapsingGaps) (k₁ : TailOK r.tail)
    (k₂ : TailOK r.tail.dropLast ∨ ∀ c d : ℕ, r.getLast? ≠ some (.mellin c d)) : Excluded r :=
  excluded_of_core (openMulti_rot_aux hperm hconf hcount ht hmem h₁ h₂).1 h₁ h₂ k₁ k₂

/-- **Membership in the post-single-`U` residual family** from exclusion on every rotation. -/
theorem isPostSingleUResidual_of {w : OpenPath} (hmo : IsMellinOnlyPath w)
    (hadm : AdmissibleOpenPath w) (hcount : countMellin w = 1 ∨ 2 ≤ countMellin w)
    (hex : ∀ x y : OpenPath, w = x ++ y → Excluded (y ++ x)) :
    IsPostSingleUResidualMellinOnlyPath w := by
  have nC : ¬ IsClosedMellinOnlyPath w := fun ⟨x, y, e, h⟩ => (hex x y e).1.1 h
  have nM : ¬ IsMarginalMellinOnlyPath w := fun ⟨x, y, e, h⟩ => (hex x y e).1.2 h
  have nK : ¬ IsCollapseMellinOnlyPath w := fun ⟨x, y, e, h⟩ => (hex x y e).2.1 h
  have nL : ¬ IsMaskListMellinOnlyPath w := fun ⟨x, y, e, h⟩ => (hex x y e).2.2.1 h
  have nS : ¬ IsSingleUClosedShape w := fun ⟨x, y, e, h⟩ => (hex x y e).2.2.2 h
  refine ⟨?_, nS⟩
  rcases hcount with h | h
  · exact .inl ⟨⟨⟨hmo, hadm, nC, nM⟩, nK, h⟩, nL⟩
  · exact .inr ⟨⟨⟨hmo, hadm, nC, nM⟩, nK, h⟩, nL⟩

/-- The cyclic rotations of a seven-letter path. -/
theorem rotClosure_seven {P : OpenPath → Prop} {s₁ s₂ s₃ s₄ s₅ s₆ s₇ : OpenLetter} :
    RotClosure P [s₁, s₂, s₃, s₄, s₅, s₆, s₇] →
      P [s₁, s₂, s₃, s₄, s₅, s₆, s₇] ∨ P [s₂, s₃, s₄, s₅, s₆, s₇, s₁] ∨
        P [s₃, s₄, s₅, s₆, s₇, s₁, s₂] ∨ P [s₄, s₅, s₆, s₇, s₁, s₂, s₃] ∨
          P [s₅, s₆, s₇, s₁, s₂, s₃, s₄] ∨ P [s₆, s₇, s₁, s₂, s₃, s₄, s₅] ∨
            P [s₇, s₁, s₂, s₃, s₄, s₅, s₆] := by
  rintro ⟨x, y, h, hP⟩
  rcases x with
    _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | ⟨x₆, _ | ⟨x₇, _ | ⟨x₈, x⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
  · subst h; simp_all
  · obtain ⟨rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; simp_all
  · simp at h

end Exclusion

/-! ## Section 9: witnesses -/

section Witness

open MellinOpenWord

/-! ### Closed witnesses -/

/-- `[E_{1,0}, d₁, U, R_j, U, U]`: three conference steps, one Mellin letter. -/
abbrev twoUSinglePath : OpenPath :=
  [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.perm permRj), .det .confStep,
    .det .confStep]

/-- `[E_{1,0}, d₁, U, R_j, U, U, E_{1,0}]`: three conference steps, two Mellin letters. -/
abbrev twoUMultiPath : OpenPath :=
  [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.perm permRj), .det .confStep,
    .det .confStep, .mellin 1 0]

/-- `[E_{1,0}, d₁, U, R_j, U, R_r, U]`: the last two conference steps collapse through `R_r`. -/
abbrev twoURrPath : OpenPath :=
  [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.perm permRj), .det .confStep,
    .det (.perm permRr), .det .confStep]

theorem not_evenLabels_of_one_mem {nf : DetNormalForm} (h : (1 : Fin 4) ∈ nf.confWord) :
    ¬ EvenLabels nf := by
  intro he
  rcases he 1 h with h1 | h1 <;> exact absurd h1 (by decide)

theorem excluded_rot_twoUSinglePath :
    ∀ x y : OpenPath, twoUSinglePath = x ++ y → Excluded (y ++ x) := by
  have hE : ¬ EvenLabels (detNormalForm
      [.mask false true, .confStep, .perm permRj, .confStep, .confStep]) :=
    not_evenLabels_of_one_mem (by decide)
  have hp : (detNormalForm
      [.mask false true, .confStep, .perm permRj, .confStep, .confStep]).perm ≠ 1 := by decide
  intro x y e
  by_contra hne
  rcases rotClosure_six (P := fun r => ¬ Excluded r) ⟨x, y, e, hne⟩ with h | h | h | h | h | h
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split (p := [])
        (s := [.mask false true, .confStep, .perm permRj, .confStep, .confStep]) h)
      (t := .det (.mask false true)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inr (by decide)) (.inl (.inr (by decide))))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split
        (p := [.mask false true, .confStep, .perm permRj, .confStep, .confStep]) (s := []) h)
      (t := .det (.mask false true)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inr (by decide))))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split (p := [.confStep, .perm permRj, .confStep, .confStep])
        (s := [.mask false true]) h)
      (t := .det (.perm permRj)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split (p := [.perm permRj, .confStep, .confStep])
        (s := [.mask false true, .confStep]) h)
      (t := .det (.perm permRj)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split (p := [.confStep, .confStep])
        (s := [.mask false true, .confStep, .perm permRj]) h)
      (t := .det (.mask false true)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split (p := [.confStep])
        (s := [.mask false true, .confStep, .perm permRj, .confStep]) h)
      (t := .det (.mask false true)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))

/-- **`[E_{1,0}, d₁, U, R_j, U, U]` was post-single-`U` residual.** -/
theorem isPostSingleUResidual_twoUSinglePath :
    IsPostSingleUResidualMellinOnlyPath twoUSinglePath :=
  isPostSingleUResidual_of (fun s hs d h => by subst h; simp at hs)
    ⟨⟨.mellin 1 0, List.mem_cons_self, rfl⟩, by simp [AdmissibleFrom]⟩ (.inl rfl)
    excluded_rot_twoUSinglePath

theorem excluded_rot_twoUMultiPath :
    ∀ x y : OpenPath, twoUMultiPath = x ++ y → Excluded (y ++ x) := by
  have hd1 : ¬ dilationLetter (.det (.mask false true)) := id
  have hRj : ¬ dilationLetter (.det (.perm permRj)) := id
  intro x y e
  by_contra hne
  rcases rotClosure_seven (P := fun r => ¬ Excluded r) ⟨x, y, e, hne⟩ with
    h | h | h | h | h | h | h
  · exact h (excluded_multi (by simp) (by simp) (by decide) hd1 (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inr (by decide))))
  · exact h (excluded_multi (by simp) (by simp) (by decide) hd1 (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))
  · exact h (excluded_multi (by simp) (by simp) (by decide) hRj (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))
  · exact h (excluded_multi (by simp) (by simp) (by decide) hRj (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))
  · exact h (excluded_multi (by simp) (by simp) (by decide) hd1 (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))
  · exact h (excluded_multi (by simp) (by simp) (by decide) hd1 (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))
  · exact h (excluded_multi (by simp) (by simp) (by decide) hd1 (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))

/-- **`[E_{1,0}, d₁, U, R_j, U, U, E_{1,0}]` was post-single-`U` residual.** -/
theorem isPostSingleUResidual_twoUMultiPath :
    IsPostSingleUResidualMellinOnlyPath twoUMultiPath := by
  refine isPostSingleUResidual_of (fun s hs d h => by subst h; simp at hs)
    ⟨⟨.mellin 1 0, List.mem_cons_self, rfl⟩, ?_⟩ (.inr (by decide)) excluded_rot_twoUMultiPath
  simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append,
    List.cons_append]
  decide

theorem excluded_rot_twoURrPath :
    ∀ x y : OpenPath, twoURrPath = x ++ y → Excluded (y ++ x) := by
  have hE : ¬ EvenLabels (detNormalForm
      [.mask false true, .confStep, .perm permRj, .confStep, .perm permRr, .confStep]) :=
    not_evenLabels_of_one_mem (by decide)
  have hp : (detNormalForm
      [.mask false true, .confStep, .perm permRj, .confStep, .perm permRr, .confStep]).perm ≠
        1 := by decide
  intro x y e
  by_contra hne
  rcases rotClosure_seven (P := fun r => ¬ Excluded r) ⟨x, y, e, hne⟩ with
    h | h | h | h | h | h | h
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split (p := [])
        (s := [.mask false true, .confStep, .perm permRj, .confStep, .perm permRr, .confStep]) h)
      (t := .det (.mask false true)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inr (by decide)) (.inl (.inr (by decide))))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split
        (p := [.mask false true, .confStep, .perm permRj, .confStep, .perm permRr, .confStep])
        (s := []) h)
      (t := .det (.mask false true)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inr (by decide))))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split
        (p := [.confStep, .perm permRj, .confStep, .perm permRr, .confStep])
        (s := [.mask false true]) h)
      (t := .det (.perm permRj)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split (p := [.perm permRj, .confStep, .perm permRr, .confStep])
        (s := [.mask false true, .confStep]) h)
      (t := .det (.perm permRj)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split (p := [.confStep, .perm permRr, .confStep])
        (s := [.mask false true, .confStep, .perm permRj]) h)
      (t := .det (.perm permRr)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split (p := [.perm permRr, .confStep])
        (s := [.mask false true, .confStep, .perm permRj, .confStep]) h)
      (t := .det (.perm permRr)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split (p := [.confStep])
        (s := [.mask false true, .confStep, .perm permRj, .confStep, .perm permRr]) h)
      (t := .det (.mask false true)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))

/-- **`[E_{1,0}, d₁, U, R_j, U, R_r, U]` was post-single-`U` residual.** -/
theorem isPostSingleUResidual_twoURrPath :
    IsPostSingleUResidualMellinOnlyPath twoURrPath :=
  isPostSingleUResidual_of (fun s hs d h => by subst h; simp at hs)
    ⟨⟨.mellin 1 0, List.mem_cons_self, rfl⟩, by simp [AdmissibleFrom]⟩ (.inl rfl)
    excluded_rot_twoURrPath

/-- `[d₁, U, R_j R_r]` has Klein triple `(d₁, 1, R_j R_r)`, which is not degenerate. -/
theorem nonDegenerate_d1_conf_RjRr :
    IsNonDegenerateSingleUGap [.mask false true, .confStep, .perm (permRj * permRr)] :=
  ⟨(false, true), (false, false), permRj * permRr, ⟨[.perm (permRj * permRr)], rfl, .inr rfl⟩,
    by decide⟩

/-- **`[E_{1,0}, d₁, U, R_j, U, U]` collapses** to the closed single-`U` word
`[E_{1,0}, d₁, U, R_j]` by `U U → 1`. -/
theorem isTwoUCollapsed_twoUSinglePath : IsTwoUCollapsedShape twoUSinglePath :=
  RotClosure.self ⟨[.mellin 1 0, .det (.mask false true), .det .confStep, .det (.perm permRj)],
    [], [.confStep, .confStep], [], 1, rfl, .step' [] [] (.base .conf) rfl rfl (.refl' rfl),
    by norm_num, by decide, by decide, .inr (.inr (.inr isSingleUClosed_openSinglePath))⟩

/-- **`[E_{1,0}, d₁, U, R_j, U, U, E_{1,0}]` collapses** to the closed word
`[E_{1,0}, d₁, U, R_j, E_{1,0}]`. -/
theorem isTwoUCollapsed_twoUMultiPath : IsTwoUCollapsedShape twoUMultiPath :=
  RotClosure.self ⟨[.mellin 1 0, .det (.mask false true), .det .confStep, .det (.perm permRj)],
    [.mellin 1 0], [.confStep, .confStep], [], 1, rfl,
    .step' [] [] (.base .conf) rfl rfl (.refl' rfl), by norm_num, by decide, by decide,
    .inr (.inr (.inr isSingleUClosed_openMultiPath))⟩

/-- **`[E_{1,0}, d₁, U, R_j, U, R_r, U]` collapses** through `R_r U ≈ U R_r`, `U U → 1` and
`R_j R_r → R_{j r}` to the closed single-`U` word `[E_{1,0}, d₁, U, R_j R_r]`. -/
theorem isTwoUCollapsed_twoURrPath : IsTwoUCollapsedShape twoURrPath :=
  RotClosure.self ⟨[.mellin 1 0, .det (.mask false true), .det .confStep], [],
    [.perm permRj, .confStep, .perm permRr, .confStep], [.perm (permRj * permRr)], 3, rfl,
    .step' [.perm permRj, .confStep] [] .rConf rfl rfl <|
      .step' [.perm permRj] [.perm permRr] (.base .conf) rfl rfl <|
      .step' [] [] (.base (.perm _ _)) rfl rfl <| .refl' rfl,
    by norm_num, by decide, by decide,
    .inr (.inr (.inr (RotClosure.self ⟨_, ⟨_, rfl, nonDegenerate_d1_conf_RjRr⟩,
      .inl ⟨1, 0, rfl⟩⟩)))⟩

/-- **Strict shrinkage**: the three witnesses were post-single-`U` residual and are not
post-two-`U` residual. -/
theorem twoUWitnesses_closed :
    (IsPostSingleUResidualMellinOnlyPath twoUSinglePath ∧
      ¬ IsPostTwoUCollapseResidualMellinOnlyPath twoUSinglePath) ∧
    (IsPostSingleUResidualMellinOnlyPath twoUMultiPath ∧
      ¬ IsPostTwoUCollapseResidualMellinOnlyPath twoUMultiPath) ∧
    (IsPostSingleUResidualMellinOnlyPath twoURrPath ∧
      ¬ IsPostTwoUCollapseResidualMellinOnlyPath twoURrPath) :=
  ⟨⟨isPostSingleUResidual_twoUSinglePath, fun h => h.2 isTwoUCollapsed_twoUSinglePath⟩,
    ⟨isPostSingleUResidual_twoUMultiPath, fun h => h.2 isTwoUCollapsed_twoUMultiPath⟩,
    ⟨isPostSingleUResidual_twoURrPath, fun h => h.2 isTwoUCollapsed_twoURrPath⟩⟩

/-! ### Witnesses that stay residual -/

/-- `[E_{1,0}, d₁, U, R_j, U]`: the interior mask between the two conference steps is `d₀`
after pushing `R_j`, so there is nothing to cancel. -/
abbrev residualTwoUPath : OpenPath :=
  [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.perm permRj), .det .confStep]

theorem excluded_rot_residualTwoUPath :
    ∀ x y : OpenPath, residualTwoUPath = x ++ y → Excluded (y ++ x) := by
  have hE : ¬ EvenLabels (detNormalForm [.mask false true, .confStep, .perm permRj, .confStep]) :=
    not_evenLabels_of_one_mem (by decide)
  have hp : (detNormalForm [.mask false true, .confStep, .perm permRj, .confStep]).perm ≠ 1 := by
    decide
  intro x y e
  by_contra hne
  rcases rotClosure_five (P := fun r => ¬ Excluded r) ⟨x, y, e, hne⟩ with h | h | h | h | h
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split (p := [])
        (s := [.mask false true, .confStep, .perm permRj, .confStep]) h)
      (t := .det (.mask false true)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath, permRj_ne]) (.inr (by decide))
      (.inr fun c d => by simp))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split
        (p := [.mask false true, .confStep, .perm permRj, .confStep]) (s := []) h)
      (t := .det (.mask false true)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inr (by decide))))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split (p := [.confStep, .perm permRj, .confStep])
        (s := [.mask false true]) h)
      (t := .det (.perm permRj)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split (p := [.perm permRj, .confStep])
        (s := [.mask false true, .confStep]) h)
      (t := .det (.perm permRj)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))
  · exact h (excluded_single hE hp (π := permRj) (by simp) rfl
      (fun _ h => singleGapShape_split (p := [.confStep])
        (s := [.mask false true, .confStep, .perm permRj]) h)
      (t := .det (.mask false true)) id (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]) (.inl (by simp)) (.inl (.inl (by simp))))

theorem isPostSingleUResidual_residualTwoUPath :
    IsPostSingleUResidualMellinOnlyPath residualTwoUPath :=
  isPostSingleUResidual_of (fun s hs d h => by subst h; simp at hs)
    ⟨⟨.mellin 1 0, List.mem_cons_self, rfl⟩, by simp [AdmissibleFrom]⟩ (.inl rfl)
    excluded_rot_residualTwoUPath

/-- No rotation of `[E_{1,0}, d₁, U, R_j, U]` collapses: its only block with two conference
steps has reduced conference word `[1, 3]` (or `[0, 2]`), with no cancellation. -/
theorem not_isTwoUCollapsed_residualTwoUPath : ¬ IsTwoUCollapsedShape residualTwoUPath := by
  intro h
  rcases rotClosure_five h with h | h | h | h | h <;>
    exact not_twoUCollapseShape_of_blocks (by decide) h

/-- **An honest boundary**: `[E_{1,0}, d₁, U, R_j, U]` is post-two-`U` residual. -/
theorem isPostTwoUResidual_residualTwoUPath :
    IsPostTwoUCollapseResidualMellinOnlyPath residualTwoUPath :=
  ⟨isPostSingleUResidual_residualTwoUPath, not_isTwoUCollapsed_residualTwoUPath⟩

/-- No rotation of `[E_{1,0}, d₁, U, R_j, E_{1,0}, U]` collapses: every deterministic block has
at most one conference step. -/
theorem not_isTwoUCollapsed_postWitnessPath : ¬ IsTwoUCollapsedShape postWitnessPath := by
  intro h
  rcases rotClosure_six h with h | h | h | h | h | h <;>
    exact not_twoUCollapseShape_of_blocks (by decide) h

/-- **An honest boundary**: witness `[E_{1,0}, d₁, U, R_j, E_{1,0}, U]`, with its
two conference steps separated by a Mellin letter, is post-two-`U` residual. -/
theorem isPostTwoUResidual_postWitnessPath :
    IsPostTwoUCollapseResidualMellinOnlyPath postWitnessPath :=
  ⟨isPostSingleUResidual_postWitnessPath, not_isTwoUCollapsed_postWitnessPath⟩

end Witness

/-! ## Section 10: the frozen Row 5 conjunction from the post-two-`U` residual family -/

section FrozenRow5

/-- **The literal frozen Row 5 conjunction** from `lem:marginal` and `thm:open` on the
post-two-`U` residual family. -/
theorem cliqueBound_c68634297_of_marginal_and_postTwoUCollapseResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostTwoUCollapseResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_marginal_and_postSingleUResidual hmarg
    (openWordCancellationOn_postSingleU_of_postTwoU hres)

/-- The same with the decimal literals `0.35330` and `0.68634297`. -/
theorem cliqueBound_c68634297_of_marginal_and_postTwoUCollapseResidual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostTwoUCollapseResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr
    (cliqueBound_c68634297_of_marginal_and_postTwoUCollapseResidual hmarg hres)

end FrozenRow5

/-! ## Section 11: words that were never residual -/

section NeverResidual

theorem not_isPostSingleU_of_closed {w : OpenPath} (h : IsClosedMellinOnlyPath w) :
    ¬ IsPostSingleUResidualMellinOnlyPath w := by
  rintro ⟨⟨⟨⟨-, -, hc, -⟩, -, -⟩, -⟩ | ⟨⟨⟨-, -, hc, -⟩, -, -⟩, -⟩, -⟩ <;> exact hc h

theorem not_isPostSingleU_of_marginal {w : OpenPath} (h : IsMarginalMellinOnlyPath w) :
    ¬ IsPostSingleUResidualMellinOnlyPath w := by
  rintro ⟨⟨⟨⟨-, -, -, hm⟩, -, -⟩, -⟩ | ⟨⟨⟨-, -, -, hm⟩, -, -⟩, -⟩, -⟩ <;> exact hm h

/-- `[E_{1,0}, d₁, U, R_r, U]` was never residual: its gap has normal form with empty
conference word (`R_r` fixes the label of `U`, so the two labels cancel), hence it is a
marginal shape. -/
theorem not_isPostSingleU_E10_d1_U_Rr_U :
    ¬ IsPostSingleUResidualMellinOnlyPath
      [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.perm permRr),
        .det .confStep] := by
  refine not_isPostSingleU_of_marginal (RotClosure.self (.inl ⟨[],
    [.mask false true, .confStep, .perm permRr, .confStep], 1, 0, by norm_num, ?_, rfl⟩))
  have h : (detNormalForm [.mask false true, .confStep, .perm permRr, .confStep]).confWord =
      [] := by decide
  intro d hd
  simp [h] at hd

/-- `[E_{1,0}, d₁, U, d₀, U]` was never residual: its gap has normal form
`T₁ T₃ · d₀ d₁`, an odd tail, hence a closed shape. -/
theorem not_isPostSingleU_E10_d1_U_d0_U :
    ¬ IsPostSingleUResidualMellinOnlyPath
      [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.mask true false),
        .det .confStep] := by
  refine not_isPostSingleU_of_closed (RotClosure.self (.inl ⟨[],
    [.mask false true, .confStep, .mask true false, .confStep], 1, 0, by norm_num,
      .inr (.inr ⟨by decide, .inr (by decide), [], [2, 0], by decide, by decide⟩), rfl⟩))

/-- `[E_{1,0}, d₁, U, d₀, U, E_{1,0}]` was never residual: every letter but `d₁` is a dilation
letter, so it is a one-`d₁` shape. -/
theorem not_isPostSingleU_E10_d1_U_d0_U_E10 :
    ¬ IsPostSingleUResidualMellinOnlyPath
      [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.mask true false),
        .det .confStep, .mellin 1 0] :=
  not_isPostSingleU_of_closed (RotClosure.self (.inr (.inl ⟨[.mellin 1 0],
    [.det .confStep, .det (.mask true false), .det .confStep, .mellin 1 0], false,
    by simp [MellinOpenWord.dilationLetter],
    by simp [MellinOpenWord.dilationLetter], rfl⟩)))

end NeverResidual

end Paley.Arithmetic.Row5TwoUCollapse
