/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row5RuleAndCenterClosing
public import Paley.FreeProb.Row5CenteringAndRule
import Mathlib.Tactic

/-!
# Row 5: the counting identity of `lem:rule` and the open-path lift of `lem:center`

for the Row 5 amalgamated model (the manuscript lines 1215–1335).
It builds on `Row5RuleAndCenterClosing` (mask commutation, `R_r` relations) and
`Row5CenteringAndRule` (`DetWordRuleStmt`, `CenteredOpenPathLiftStmt`).

* Sections 1–5 (`Near`, `Labels`, `Letters`, `Perms`, `NormalForm`): with `T_a = m_a U m_a`,
 `R_π T_a = T_{actConf π a} R_π` up to `RemBound 20` for all six `π ∈ S₃` (`conjGood_all`).
 The conference cocycle `actConf π 0` is `U` for `1, r`, `d₀ U d₀` for `j, j r` and `d₁ U d₁`
 for `r j, j r j`. Every deterministic gap `g` is within `RemBound (22 |g|²)` of
 `T_w m R_π`, where `(w, m, π) = detNormalForm g` (`near_evalDetPath_nfMat`).
* Section 6 (`Group`): the reduced normal forms form a group `RNF`; the pair stabilizer
 `⟨U, d₀, R_j⟩` is the subgroup `stabH`, and `inPairStabGap g ↔ nfG g ∈ stabH`
 (`inPairStabGap_iff_mem`).
* Sections 7–11 (`GroupAlgebra` to `Counting`): in `GA = ℝ[RNF]`, the projection `projS S` onto
 a subgroup is bimodular over `ℝ[S]`. The sign projection is the sign idempotent `e` of
 `K₄ ⋊ S₃ ≅ S₄`, so `e x e = Tw(x) e` with `Tw` the twirl over the finite part. With
 `J = Q₊ (1 - R_j) / 2` and the spine elements `σ_k = T_k(σ₁)`: `Tw(σ_j)` is the tree pair
 average `pairAvg(T_j)` (`twirl_sigA`), the tree reduction is `reduceWord`, and the tree
 spine is the stabilizer. **Counting identity** (`projH_wordA`): the stabilizer projection
 of the image of `w(P, s)` is the image of `E_s w = detExpOfInner detInnerExp w`.
* Sections 12–15 (`Realize`, `ALift`, `RuleReduction`, `RuleStatement`): `realize` sends `GA`
 to `Kˣ` matrices, and a deterministic combination is near the realization of its image. Hence
 a centered deterministic word is, up to a remainder of weight `66 (8 d + 6)² 3^d`, the sum of
 its non-retained paths. **`lem:rule` is reduced** to the arithmetic statement
 `NonRetainedDetTraceStmt` and `lem:marginal` (`detWordRuleStmt_of_nonRetained`).
* Sections 16–18 (`Admissible`, `LetterLifts`, `CenterLift`): a centered deterministic letter
 lifts to non-retained paths and a Mellin letter to Mellin insertions flanked by stabilizer
 paths. In an alternating word every gap between consecutive insertions is
 stabilizer · non-retained · stabilizer, so it leaves the stabilizer.
 **`CenteredOpenPathLiftStmt` is proved unconditionally**
 (`centeredOpenPathLiftStmt_unconditional`), with weight `(2β)^n`, complexity `16 n` and
 trace remainder `6 (2β)^n / √p`, `β = 2^{13}`. Row 5 then follows from `lem:marginal`,
 `thm:open` and `NonRetainedDetTraceStmt`
 (`paleyCliqueConst_lt_c68634297_of_marginal_open_det`).

What is not proved here. `NonRetainedDetTraceStmt` (the `O(C_Q^{length} / √p)` trace bound
for deterministic paths outside the pair stabilizer, the rank induction and `lem:curve` of the
paper), `Mellin.MellinMarginalStmt` (`lem:marginal`) and `Rows6To23.OpenWordCancellationStmt`
(`thm:open`) remain hypotheses. `lem:center` itself is `CenteredOpenPathLiftStmt` together with
`thm:open`, so only its reduction to `thm:open` is unconditional. `AdmissibleOpenPath` checks the
gaps of the open path only, not the cyclic gap from the last insertion back to the first. In the
lift built here that gap also contains exactly one non-retained path, because the word
alternates cyclically, but this is not recorded in the formal predicate.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row5DetRuleAndCenterComplete

open Paley Paley.Arithmetic Paley.Arithmetic.AppendixAAdmissible Paley.Arithmetic.AppendixACofactor
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
open Paley.FreeProb.Row5RuleAndCenterClosing Paley.Tree Paley.FreeProb.Row5SineSpaceModel
open Paley.FreeProb.Row5DetAndAltOpenPaths Paley.FreeProb.Row5FiniteFieldChart
open scoped Matrix

/-! ## Section 1: remainders as an approximate equality -/

section Near

variable {ι : Type*} [Fintype ι]

/-- `Near A B W`: the difference `A - B` is a low-rank remainder of weight at most `W`. -/
def Near (A B : Matrix ι ι ℝ) (W : ℝ) : Prop := RemBound (A - B) W

theorem Near.of_eq {A B : Matrix ι ι ℝ} (h : A = B) : Near A B 0 := by
  rw [Near, h, sub_self]
  exact remBound_zero

theorem Near.mono {A B : Matrix ι ι ℝ} {W W' : ℝ} (h : Near A B W) (hW : W ≤ W') :
    Near A B W' :=
  RemBound.mono h hW

theorem Near.nonneg {A B : Matrix ι ι ℝ} {W : ℝ} (h : Near A B W) : 0 ≤ W :=
  RemBound.nonneg h

theorem Near.symm {A B : Matrix ι ι ℝ} {W : ℝ} (h : Near A B W) : Near B A W := by
  have h' := RemBound.neg h
  rwa [neg_sub] at h'

theorem Near.trans {A B C : Matrix ι ι ℝ} {W V : ℝ} (h₁ : Near A B W) (h₂ : Near B C V) :
    Near A C (W + V) := by
  have h := RemBound.add h₁ h₂
  rwa [sub_add_sub_cancel] at h

theorem Near.trans_eq {A B C : Matrix ι ι ℝ} {W : ℝ} (h₁ : Near A B W) (h₂ : B = C) :
    Near A C W := h₂ ▸ h₁

theorem Near.eq_trans {A B C : Matrix ι ι ℝ} {W : ℝ} (h₁ : A = B) (h₂ : Near B C W) :
    Near A C W := h₁ ▸ h₂

theorem Near.mul_left {A B X : Matrix ι ι ℝ} {W x : ℝ} (h : Near A B W)
    (hX : Quartet.matOpNormLe X x) : Near (X * A) (X * B) (x * W) := by
  have h' := RemBound.mul_left h hX
  rwa [Matrix.mul_sub] at h'

theorem Near.mul_right {A B X : Matrix ι ι ℝ} {W x : ℝ} (h : Near A B W)
    (hX : Quartet.matOpNormLe X x) : Near (A * X) (B * X) (W * x) := by
  have h' := RemBound.mul_right h hX
  rwa [Matrix.sub_mul] at h'

theorem Near.mul_left_one {A B X : Matrix ι ι ℝ} {W : ℝ} (h : Near A B W)
    (hX : Quartet.matOpNormLe X 1) : Near (X * A) (X * B) W := by
  simpa using h.mul_left hX

theorem Near.mul_right_one {A B X : Matrix ι ι ℝ} {W : ℝ} (h : Near A B W)
    (hX : Quartet.matOpNormLe X 1) : Near (A * X) (B * X) W := by
  simpa using h.mul_right hX

theorem Near.add {A B A' B' : Matrix ι ι ℝ} {W V : ℝ} (h₁ : Near A B W) (h₂ : Near A' B' V) :
    Near (A + A') (B + B') (W + V) := by
  rw [Near, add_sub_add_comm]
  exact RemBound.add h₁ h₂

theorem Near.neg {A B : Matrix ι ι ℝ} {W : ℝ} (h : Near A B W) : Near (-A) (-B) W := by
  rw [Near, neg_sub_neg]
  exact h.symm

theorem Near.sub {A B A' B' : Matrix ι ι ℝ} {W V : ℝ} (h₁ : Near A B W) (h₂ : Near A' B' V) :
    Near (A - A') (B - B') (W + V) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem Near.smul {A B : Matrix ι ι ℝ} {W : ℝ} (h : Near A B W) (c : ℝ) :
    Near (c • A) (c • B) (|c| * W) := by
  classical
  have h' := remBound_smul h c
  rwa [smul_sub] at h'

end Near

/-! ## Section 2: labels of masks and conference letters -/

section Labels

/-- Decode a `Fin 4` mask label (`0 = 1`, `1 = d₁`, `2 = d₀`, `3 = d₀ d₁`, as in `maskToFin4`). -/
def fin4ToMask (a : Fin 4) : Bool × Bool := (decide (a.val / 2 = 1), decide (a.val % 2 = 1))

theorem fin4ToMask_xorFin4 (a b : Fin 4) :
    fin4ToMask (xorFin4 a b) =
      (xor (fin4ToMask a).1 (fin4ToMask b).1, xor (fin4ToMask a).2 (fin4ToMask b).2) := by
  revert a b
  decide

theorem fin4ToMask_maskToFin4 (b₀ b₁ : Bool) : fin4ToMask (maskToFin4 b₀ b₁) = (b₀, b₁) := by
  revert b₀ b₁
  decide

theorem maskPermB_fin4ToMask (π : Equiv.Perm (Fin 3)) (a : Fin 4) :
    maskPermB π (fin4ToMask a).1 (fin4ToMask a).2 = fin4ToMask (actMask π a) := by
  revert π a
  decide

theorem actConf_eq_xorFin4 (π : Equiv.Perm (Fin 3)) (a : Fin 4) :
    actConf π a = xorFin4 (actMask π a) (actConf π 0) := by
  revert π a
  decide

theorem xorFin4_xorFin4_cancel (m a : Fin 4) : xorFin4 (xorFin4 m a) m = a := by
  revert m a
  decide

theorem xorFin4_comm (a b : Fin 4) : xorFin4 a b = xorFin4 b a := by
  revert a b
  decide

theorem actConf_permJ_zero : actConf permJ 0 = 2 := by decide

theorem actMask_zero' (π : Equiv.Perm (Fin 3)) : actMask π 0 = 0 := rfl

theorem actMask_mul_inv_self (π : Equiv.Perm (Fin 3)) (m : Fin 4) :
    actMask π (actMask π⁻¹ m) = m := by
  rw [← actMask_mul, mul_inv_cancel, actMask_one]

theorem actConf_permR_zero : actConf permR 0 = 0 := by decide

end Labels

/-! ## Section 3: masks, conference letters and their words on `Kˣ` -/

section Letters

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

variable (K) in
/-- The Klein mask `d₀^{b₀} d₁^{b₁}` with label `a : Fin 4`. -/
def maskOf (a : Fin 4) : Matrix Kˣ Kˣ ℝ := maskMat K (fin4ToMask a).1 (fin4ToMask a).2

variable (K) in
/-- The conference involution `T_a = m_a U m_a` of `detNormalForm`, `m_a` the mask with label
`a`; `T₀ = U`, `T₂ = d₀ U d₀`. -/
def confLetter (a : Fin 4) : Matrix Kˣ Kˣ ℝ := maskOf K a * confTorusOp K * maskOf K a

variable (K) in
/-- The product `T_{a₁} ⋯ T_{a_k}` of a conference word. -/
def confWordMat : List (Fin 4) → Matrix Kˣ Kˣ ℝ
  | [] => 1
  | a :: w => confLetter K a * confWordMat w

variable (K) in
/-- The matrix `T_{w} · m · R_π` of a normal form `(w, m, π)`. -/
def nfMat (nf : DetNormalForm) : Matrix Kˣ Kˣ ℝ :=
  confWordMat K nf.confWord * maskOf K nf.mask * permTorusMat K nf.perm

theorem maskOf_zero : maskOf K 0 = 1 := maskMat_false_false

theorem maskOf_two : maskOf K 2 = maskMat K true false := rfl

theorem maskOf_maskToFin4 (b₀ b₁ : Bool) : maskOf K (maskToFin4 b₀ b₁) = maskMat K b₀ b₁ := by
  rw [maskOf, fin4ToMask_maskToFin4]

theorem confLetter_zero : confLetter K 0 = confTorusOp K := by
  rw [confLetter, maskOf_zero, Matrix.one_mul, Matrix.mul_one]

theorem matOpNormLe_maskOf (a : Fin 4) : Quartet.matOpNormLe (maskOf K a) 1 :=
  matOpNormLe_maskMat K _ _

variable (hq : Fintype.card K % 4 = 1)
include hq

theorem matOpNormLe_confLetter (a : Fin 4) : Quartet.matOpNormLe (confLetter K a) 1 := by
  unfold confLetter
  simpa using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul (matOpNormLe_maskOf a)
    (matOpNormLe_confTorusOp hq)) (matOpNormLe_maskOf a)

theorem matOpNormLe_confWordMat (w : List (Fin 4)) :
    Quartet.matOpNormLe (confWordMat K w) 1 := by
  induction w with
  | nil => exact Quartet.matOpNormLe_one
  | cons a w ih =>
    unfold confWordMat
    simpa using Quartet.matOpNormLe_mul (matOpNormLe_confLetter hq a) ih

theorem matOpNormLe_nfMat (nf : DetNormalForm) : Quartet.matOpNormLe (nfMat K nf) 1 := by
  unfold nfMat
  simpa using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul (matOpNormLe_confWordMat hq _)
    (matOpNormLe_maskOf _)) (matOpNormLe_permTorusMat K _)

omit hq in
theorem near_maskOf_mul_maskOf (a b : Fin 4) :
    Near (maskOf K a * maskOf K b) (maskOf K (xorFin4 a b)) 1 := by
  have e : maskOf K a * maskOf K b - maskOf K (xorFin4 a b) =
      -(if (fin4ToMask a).2 && (fin4ToMask b).2 then unitPunct K else 0) := by
    rw [maskOf, maskOf, maskMat_mul_maskMat, maskOf, fin4ToMask_xorFin4]
    abel
  rw [Near, e]
  exact (remBound_maskRem _ _).neg

/-- `m T_a = T_{m ⊕ a} m` up to the point `x = 1`. -/
theorem near_maskOf_mul_confLetter (m a : Fin 4) :
    Near (maskOf K m * confLetter K a) (confLetter K (xorFin4 m a) * maskOf K m) 2 := by
  have hU := matOpNormLe_confTorusOp hq
  have h1 : Near (maskOf K m * (maskOf K a * (confTorusOp K * maskOf K a)))
      (maskOf K (xorFin4 m a) * (confTorusOp K * maskOf K a)) 1 := by
    simpa only [Matrix.mul_assoc, one_mul] using (near_maskOf_mul_maskOf m a).mul_right
      (Quartet.matOpNormLe_mul hU (matOpNormLe_maskOf a))
  have h2 : Near (maskOf K (xorFin4 m a) * (confTorusOp K *
      (maskOf K (xorFin4 m a) * maskOf K m)))
      (maskOf K (xorFin4 m a) * (confTorusOp K * maskOf K a)) 1 := by
    have h := (near_maskOf_mul_maskOf (K := K) (xorFin4 m a) m).mul_left
      (Quartet.matOpNormLe_mul (matOpNormLe_maskOf (xorFin4 m a)) hU)
    rw [xorFin4_xorFin4_cancel] at h
    simpa only [Matrix.mul_assoc, one_mul] using h
  refine (Near.eq_trans ?_ ((h1.trans h2.symm).trans_eq ?_)).mono (by norm_num)
  · simp only [confLetter, Matrix.mul_assoc]
  · simp only [confLetter, Matrix.mul_assoc]

theorem near_maskOf_mul_confWordMat (m : Fin 4) (w : List (Fin 4)) :
    Near (maskOf K m * confWordMat K w) (confWordMat K (w.map (xorFin4 m)) * maskOf K m)
      (2 * w.length) := by
  induction w with
  | nil => exact (Near.of_eq (by simp [confWordMat])).mono (by simp)
  | cons a w ih =>
    have h1 : Near (maskOf K m * confLetter K a * confWordMat K w)
        (confLetter K (xorFin4 m a) * maskOf K m * confWordMat K w) 2 := by
      simpa using (near_maskOf_mul_confLetter hq m a).mul_right (matOpNormLe_confWordMat hq w)
    have h2 : Near (confLetter K (xorFin4 m a) * (maskOf K m * confWordMat K w))
        (confLetter K (xorFin4 m a) * (confWordMat K (w.map (xorFin4 m)) * maskOf K m))
        (2 * w.length) := ih.mul_left_one (matOpNormLe_confLetter hq _)
    refine (Near.eq_trans ?_ ((h1.trans (Near.eq_trans ?_ h2)).trans_eq ?_)).mono ?_
    · simp only [confWordMat, Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]
    · simp only [List.map_cons, confWordMat, Matrix.mul_assoc]
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

end Letters

/-! ## Section 4: conjugation of conference letters by all six mark permutations -/

section Perms

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem permTorusMat_mul_maskOf (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (a : Fin 4) :
    permTorusMat K π * maskOf K a = maskOf K (actMask π a) * permTorusMat K π := by
  rw [maskOf, permTorusMat_mul_maskMat hq, maskPermB_fin4ToMask, maskOf]

variable (K) in
/-- `R_π T_a = T_{actConf π a} R_π` for every conference letter, up to a remainder of weight
`W`. -/
def ConjGood (π : Equiv.Perm (Fin 3)) (W : ℝ) : Prop :=
  ∀ a : Fin 4, Near (permTorusMat K π * confLetter K a)
    (confLetter K (actConf π a) * permTorusMat K π) W

variable (hq : Fintype.card K % 4 = 1)
include hq

theorem near_maskOf_confLetter_maskOf (m c : Fin 4) :
    Near (maskOf K m * confLetter K c * maskOf K m) (confLetter K (xorFin4 m c)) 2 := by
  have hU := matOpNormLe_confTorusOp hq
  have h1 : Near (maskOf K m * maskOf K c * (confTorusOp K * (maskOf K c * maskOf K m)))
      (maskOf K (xorFin4 m c) * (confTorusOp K * (maskOf K c * maskOf K m))) 1 := by
    simpa using (near_maskOf_mul_maskOf m c).mul_right
      (Quartet.matOpNormLe_mul hU (Quartet.matOpNormLe_mul (matOpNormLe_maskOf (K := K) c)
        (matOpNormLe_maskOf m)))
  have h2 : Near (maskOf K (xorFin4 m c) * confTorusOp K * (maskOf K c * maskOf K m))
      (maskOf K (xorFin4 m c) * confTorusOp K * maskOf K (xorFin4 m c)) 1 := by
    have h := (near_maskOf_mul_maskOf (K := K) c m).mul_left
      (Quartet.matOpNormLe_mul (matOpNormLe_maskOf (xorFin4 m c)) hU)
    rw [xorFin4_comm c m] at h
    simpa using h
  refine (Near.eq_trans ?_ ((h1.trans (Near.eq_trans ?_ h2)).trans_eq ?_)).mono (by norm_num)
  · simp only [confLetter, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
  · rfl

/-- From the conjugation of `U` alone to every conference letter. -/
theorem conjGood_of_base {π : Equiv.Perm (Fin 3)} {W₀ : ℝ}
    (h : Near (permTorusMat K π * confTorusOp K)
      (confLetter K (actConf π 0) * permTorusMat K π) W₀) :
    ConjGood K π (W₀ + 2) := by
  intro a
  set a' := actMask π a
  set c := actConf π 0
  have e1 : permTorusMat K π * confLetter K a =
      maskOf K a' * (permTorusMat K π * confTorusOp K) * maskOf K a := by
    rw [confLetter, ← Matrix.mul_assoc, ← Matrix.mul_assoc, permTorusMat_mul_maskOf hq,
      Matrix.mul_assoc (maskOf K a')]
  have h1 : Near (maskOf K a' * (permTorusMat K π * confTorusOp K) * maskOf K a)
      (maskOf K a' * (confLetter K c * permTorusMat K π) * maskOf K a) W₀ :=
    (h.mul_left_one (matOpNormLe_maskOf a')).mul_right_one (matOpNormLe_maskOf a)
  have e2 : maskOf K a' * (confLetter K c * permTorusMat K π) * maskOf K a =
      maskOf K a' * confLetter K c * maskOf K a' * permTorusMat K π := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, permTorusMat_mul_maskOf hq, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  have h2 : Near (maskOf K a' * confLetter K c * maskOf K a' * permTorusMat K π)
      (confLetter K (xorFin4 a' c) * permTorusMat K π) 2 :=
    (near_maskOf_confLetter_maskOf hq a' c).mul_right_one (matOpNormLe_permTorusMat K π)
  rw [actConf_eq_xorFin4]
  exact Near.eq_trans e1 (h1.trans (Near.eq_trans e2 h2))

omit hq in
theorem conjGood_one : ConjGood K 1 0 := by
  intro a
  rw [permTorusMat_one, actConf_one, Matrix.one_mul, Matrix.mul_one]
  exact Near.of_eq rfl

/-- `R_j U = d₀ U d₀ R_j` exactly. -/
theorem conjGood_permJ : ConjGood K permJ 2 := by
  have e : permTorusMat K permJ * confTorusOp K =
      confLetter K (actConf permJ 0) * permTorusMat K permJ := by
    rw [actConf_permJ_zero, confLetter, maskOf_two, ← permJ_confTorusOp_permJ hq,
      Matrix.mul_assoc _ (permTorusMat K permJ), permJ_mul_permJ, Matrix.mul_one]
  simpa using conjGood_of_base hq (Near.of_eq e)

/-- `R_r U = U R_r` up to the point `x = 1`, which `r` sends to the puncture `0`. -/
theorem near_permR_confTorusOp :
    Near (permTorusMat K permR * confTorusOp K) (confTorusOp K * permTorusMat K permR) 3 := by
  set R := permTorusMat K permR
  set U := confTorusOp K
  set E := unitPunct K
  have hU := matOpNormLe_confTorusOp hq
  have hR := matOpNormLe_permTorusMat K permR
  have hd : delOne K = 1 - E := rfl
  have h1 : R * R = 1 - E := by rw [permR_mul_permR, hd]
  have h2 : R * U * R = (1 - E) * U * (1 - E) := by rw [permR_confTorusOp_permR hq, hd]
  have e : R * U - U * R = -(E * (U * (1 - E) * R)) + -(U * E * R) + R * U * E := by
    have e1 : R * U = R * U * R * R + R * U * E := by
      calc R * U = R * U * (R * R + E) := by rw [h1, sub_add_cancel, Matrix.mul_one]
        _ = R * U * R * R + R * U * E := by rw [Matrix.mul_add, ← Matrix.mul_assoc]
    calc R * U - U * R = R * U * R * R + R * U * E - U * R := by rw [← e1]
      _ = _ := by
        rw [h2]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc]
        abel
  have hE : RemBound E 1 := remBound_unitPunct
  have hδ : Quartet.matOpNormLe (1 - E) 1 := by rw [← hd]; exact matOpNormLe_delOne
  have t1 : RemBound (E * (U * (1 - E) * R)) 1 := by
    simpa using hE.mul_right (Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul hU hδ) hR)
  have t2 : RemBound (U * E * R) 1 := by
    simpa using (hE.mul_left hU).mul_right hR
  have t3 : RemBound (R * U * E) 1 := by
    simpa using hE.mul_left (Quartet.matOpNormLe_mul hR hU)
  rw [Near, e]
  exact ((t1.neg.add t2.neg).add t3).mono (by norm_num)

theorem conjGood_permR : ConjGood K permR 5 := by
  have h : Near (permTorusMat K permR * confTorusOp K)
      (confLetter K (actConf permR 0) * permTorusMat K permR) 3 := by
    rw [actConf_permR_zero, confLetter_zero]
    exact near_permR_confTorusOp hq
  have h' := conjGood_of_base hq h
  intro a
  exact (h' a).mono (by norm_num)

theorem conjGood_mul {π₁ π₂ : Equiv.Perm (Fin 3)} {W₁ W₂ : ℝ} (h₁ : ConjGood K π₁ W₁)
    (h₂ : ConjGood K π₂ W₂) : ConjGood K (π₁ * π₂) (W₁ + W₂ + 4) := by
  intro a
  have hR₁ := matOpNormLe_permTorusMat K π₁
  have hR₂ := matOpNormLe_permTorusMat K π₂
  have hT (b : Fin 4) := matOpNormLe_confLetter hq (K := K) b
  have e₀ : permTorusMat K (π₁ * π₂) =
      permTorusMat K π₁ * permTorusMat K π₂ + permRem K π₁ π₂ := by
    rw [permTorusMat_mul_permTorusMat, sub_add_cancel]
  have s1 : Near (permTorusMat K (π₁ * π₂) * confLetter K a)
      (permTorusMat K π₁ * permTorusMat K π₂ * confLetter K a) 2 := by
    rw [Near, e₀, Matrix.add_mul, add_sub_cancel_left]
    simpa using (remBound_permRem (K := K) π₁ π₂).mul_right (hT a)
  have s2 : Near (permTorusMat K π₁ * (permTorusMat K π₂ * confLetter K a))
      (permTorusMat K π₁ * (confLetter K (actConf π₂ a) * permTorusMat K π₂)) W₂ :=
    (h₂ a).mul_left_one hR₁
  have s3 : Near (permTorusMat K π₁ * confLetter K (actConf π₂ a) * permTorusMat K π₂)
      (confLetter K (actConf π₁ (actConf π₂ a)) * permTorusMat K π₁ * permTorusMat K π₂) W₁ :=
    (h₁ _).mul_right_one hR₂
  have s4 : Near (confLetter K (actConf π₁ (actConf π₂ a)) *
      (permTorusMat K π₁ * permTorusMat K π₂))
      (confLetter K (actConf π₁ (actConf π₂ a)) * permTorusMat K (π₁ * π₂)) 2 := by
    rw [Near, ← Matrix.mul_sub, permTorusMat_mul_permTorusMat, sub_sub_cancel_left]
    simpa using (remBound_permRem (K := K) π₁ π₂).neg.mul_left (hT _)
  rw [actConf_mul]
  refine (((s1.trans (Near.eq_trans ?_ s2)).trans (Near.eq_trans ?_ s3)).trans
    (Near.eq_trans ?_ s4)).mono (by linarith)
  · rw [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc]

/-- **Conjugation by every mark permutation**: `R_π T_a = T_{actConf π a} R_π` up to a
remainder of weight `20`, for all six `π ∈ S₃` and all four conference letters. -/
theorem conjGood_all (π : Equiv.Perm (Fin 3)) : ConjGood K π 20 := by
  have hJ := conjGood_permJ hq (K := K)
  have hR := conjGood_permR hq (K := K)
  have mono : ∀ {σ : Equiv.Perm (Fin 3)} {W : ℝ}, ConjGood K σ W → W ≤ 20 → ConjGood K σ 20 :=
    fun h hW a => (h a).mono hW
  rcases perm_fin_three_cases π with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mono conjGood_one (by norm_num)
  · exact mono hJ (by norm_num)
  · exact mono hR (by norm_num)
  · exact mono (conjGood_mul hq hJ hR) (by norm_num)
  · exact mono (conjGood_mul hq hR hJ) (by norm_num)
  · exact mono (conjGood_mul hq (conjGood_mul hq hJ hR) hJ) (by norm_num)

theorem near_permTorusMat_mul_confWordMat (π : Equiv.Perm (Fin 3)) (w : List (Fin 4)) :
    Near (permTorusMat K π * confWordMat K w)
      (confWordMat K (w.map (actConf π)) * permTorusMat K π) (20 * w.length) := by
  induction w with
  | nil => exact (Near.of_eq (by simp [confWordMat])).mono (by simp)
  | cons a w ih =>
    have h1 : Near (permTorusMat K π * confLetter K a * confWordMat K w)
        (confLetter K (actConf π a) * permTorusMat K π * confWordMat K w) 20 := by
      simpa using (conjGood_all hq π a).mul_right (matOpNormLe_confWordMat hq w)
    have h2 : Near (confLetter K (actConf π a) * (permTorusMat K π * confWordMat K w))
        (confLetter K (actConf π a) * (confWordMat K (w.map (actConf π)) * permTorusMat K π))
        (20 * w.length) := ih.mul_left_one (matOpNormLe_confLetter hq _)
    refine (Near.eq_trans ?_ ((h1.trans (Near.eq_trans ?_ h2)).trans_eq ?_)).mono ?_
    · simp only [confWordMat, Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]
    · simp only [List.map_cons, confWordMat, Matrix.mul_assoc]
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

end Perms

/-! ## Section 5: every deterministic gap is near the matrix of its normal form -/

section NormalForm

theorem reducedWord_map {f : Fin 4 → Fin 4} (hf : Function.Injective f) :
    ∀ {w : List (Fin 4)}, Paley.Arithmetic.ReducedWord w →
      Paley.Arithmetic.ReducedWord (w.map f)
  | [], _ => trivial
  | [_], _ => ⟨by simp, trivial⟩
  | a :: b :: w, ⟨hab, hw⟩ => by
    refine ⟨?_, reducedWord_map hf hw⟩
    simp only [List.map_cons, List.head?_cons] at hab ⊢
    intro h
    exact hab (by rw [hf (Option.some.inj h)])

theorem xorFin4_injective' (m : Fin 4) : Function.Injective (xorFin4 m) := by
  intro a b h
  have h2 := congrArg (fun x => xorFin4 x m) h
  simp only [xorFin4_xorFin4_cancel] at h2
  exact h2

theorem actConf_injective' (π : Equiv.Perm (Fin 3)) : Function.Injective (actConf π) := by
  intro a b h
  have h2 := congrArg (actConf π⁻¹) h
  rwa [← actConf_mul, ← actConf_mul, inv_mul_cancel, actConf_one, actConf_one] at h2

theorem detNormalFormMul_mask (b₀ b₁ : Bool) (nf : DetNormalForm)
    (hred : Paley.Arithmetic.ReducedWord nf.confWord) :
    detNormalFormMul (detNormalFormOfLetter (.mask b₀ b₁)) nf =
      ⟨nf.confWord.map (xorFin4 (maskToFin4 b₀ b₁)), xorFin4 (maskToFin4 b₀ b₁) nf.mask,
        nf.perm⟩ := by
  simp only [detNormalFormMul, detNormalFormOfLetter, actConf_one, actMask_one, one_mul,
    List.nil_append]
  rw [reduceWord_eq_of_reduced (reducedWord_map (xorFin4_injective' _) hred)]

theorem detNormalFormMul_perm (π : Equiv.Perm (Fin 3)) (nf : DetNormalForm)
    (hred : Paley.Arithmetic.ReducedWord nf.confWord) :
    detNormalFormMul (detNormalFormOfLetter (.perm π)) nf =
      ⟨nf.confWord.map (actConf π), actMask π nf.mask, π * nf.perm⟩ := by
  simp only [detNormalFormMul, detNormalFormOfLetter, xorFin4_zero_left, List.nil_append]
  rw [reduceWord_eq_of_reduced (reducedWord_map (actConf_injective' π) hred)]

theorem detNormalFormMul_conf (nf : DetNormalForm)
    (hred : Paley.Arithmetic.ReducedWord nf.confWord) :
    detNormalFormMul (detNormalFormOfLetter .confStep) nf =
      ⟨reduceStep 0 nf.confWord, nf.mask, nf.perm⟩ := by
  simp only [detNormalFormMul, detNormalFormOfLetter, actConf_one, actMask_one, one_mul,
    xorFin4_zero_left, List.map_id', List.singleton_append, reduceWord,
    reduceWord_eq_of_reduced hred]

theorem length_reduceStep_le (a : Fin 4) (w : List (Fin 4)) :
    (reduceStep a w).length ≤ w.length + 1 := by
  cases w with
  | nil => simp [reduceStep]
  | cons b w =>
    simp only [reduceStep]
    split_ifs
    · simp only [List.length_cons]
      omega
    · simp

theorem length_detNormalForm_confWord_le (g : List DetLetter) :
    (detNormalForm g).confWord.length ≤ g.length := by
  induction g with
  | nil => simp [detNormalForm, detNormalFormOne]
  | cons l g ih =>
    have hred := detNormalForm_reduced g
    simp only [detNormalForm, List.length_cons]
    cases l with
    | mask b₀ b₁ => rw [detNormalFormMul_mask _ _ _ hred]; simp only [List.length_map]; omega
    | perm π => rw [detNormalFormMul_perm _ _ hred]; simp only [List.length_map]; omega
    | confStep =>
      rw [detNormalFormMul_conf _ hred]
      exact (length_reduceStep_le _ _).trans (by omega)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1)
include hq

theorem near_conf_mul_confWordMat {w : List (Fin 4)} (hw : Paley.Arithmetic.ReducedWord w) :
    Near (confTorusOp K * confWordMat K w) (confWordMat K (reduceStep 0 w)) 2 := by
  cases w with
  | nil =>
    refine (Near.of_eq ?_).mono (by norm_num)
    simp [reduceStep, confWordMat, confLetter_zero]
  | cons b w =>
    simp only [reduceStep]
    split_ifs with hb
    · subst hb
      have e : confTorusOp K * confWordMat K (0 :: w) - confWordMat K w =
          -(confRem K * confWordMat K w) := by
        rw [confWordMat, confLetter_zero, ← Matrix.mul_assoc, confTorusOp_mul_self hq,
          Matrix.sub_mul, Matrix.one_mul]
        abel
      rw [Near, e]
      simpa using ((remBound_confRem hq).mul_right (matOpNormLe_confWordMat hq w)).neg
    · refine (Near.of_eq ?_).mono (by norm_num)
      change _ = confLetter K 0 * _
      rw [confLetter_zero]

/-- **One letter of the normal form on `Kˣ`.** -/
theorem near_letter_mul_nfMat (l : DetLetter) (nf : DetNormalForm)
    (hred : Paley.Arithmetic.ReducedWord nf.confWord) :
    Near (evalDetLetter K l * nfMat K nf)
      (nfMat K (detNormalFormMul (detNormalFormOfLetter l) nf))
      (22 * (nf.confWord.length + 1)) := by
  obtain ⟨w, n, ρ⟩ := nf
  have hw : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  cases l with
  | mask b₀ b₁ =>
    rw [detNormalFormMul_mask _ _ _ hred]
    set m := maskToFin4 b₀ b₁
    have h1 : Near (maskOf K m * confWordMat K w * (maskOf K n * permTorusMat K ρ))
        (confWordMat K (w.map (xorFin4 m)) * maskOf K m * (maskOf K n * permTorusMat K ρ))
        (2 * w.length) := by
      simpa using (near_maskOf_mul_confWordMat hq m w).mul_right
        (Quartet.matOpNormLe_mul (matOpNormLe_maskOf n) (matOpNormLe_permTorusMat K ρ))
    have h2 : Near (confWordMat K (w.map (xorFin4 m)) * (maskOf K m * maskOf K n) *
        permTorusMat K ρ)
        (confWordMat K (w.map (xorFin4 m)) * maskOf K (xorFin4 m n) * permTorusMat K ρ) 1 :=
      ((near_maskOf_mul_maskOf m n).mul_left_one (matOpNormLe_confWordMat hq _)).mul_right_one
        (matOpNormLe_permTorusMat K ρ)
    refine (Near.eq_trans ?_ (h1.trans (Near.eq_trans ?_ h2))).mono ?_
    · simp only [evalDetLetter, nfMat, ← maskOf_maskToFin4, Matrix.mul_assoc, m]
    · simp only [Matrix.mul_assoc]
    · linarith
  | perm π =>
    rw [detNormalFormMul_perm _ _ hred]
    have h1 : Near (permTorusMat K π * confWordMat K w * (maskOf K n * permTorusMat K ρ))
        (confWordMat K (w.map (actConf π)) * permTorusMat K π * (maskOf K n * permTorusMat K ρ))
        (20 * w.length) := by
      simpa using (near_permTorusMat_mul_confWordMat hq π w).mul_right
        (Quartet.matOpNormLe_mul (matOpNormLe_maskOf n) (matOpNormLe_permTorusMat K ρ))
    have e : confWordMat K (w.map (actConf π)) * permTorusMat K π *
        (maskOf K n * permTorusMat K ρ) = confWordMat K (w.map (actConf π)) *
          maskOf K (actMask π n) * (permTorusMat K π * permTorusMat K ρ) := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (permTorusMat K π),
        permTorusMat_mul_maskOf hq, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (permTorusMat K ρ)]
    have h2 : Near (confWordMat K (w.map (actConf π)) * maskOf K (actMask π n) *
        (permTorusMat K π * permTorusMat K ρ))
        (confWordMat K (w.map (actConf π)) * maskOf K (actMask π n) *
          permTorusMat K (π * ρ)) 2 := by
      rw [Near, ← Matrix.mul_sub, permTorusMat_mul_permTorusMat, sub_sub_cancel_left]
      simpa using (remBound_permRem (K := K) π ρ).neg.mul_left
        (Quartet.matOpNormLe_mul (matOpNormLe_confWordMat hq _) (matOpNormLe_maskOf _))
    refine (Near.eq_trans ?_ (h1.trans (Near.eq_trans e h2))).mono ?_
    · simp only [evalDetLetter, nfMat, Matrix.mul_assoc]
    · linarith
  | confStep =>
    rw [detNormalFormMul_conf _ hred]
    have h := ((near_conf_mul_confWordMat hq hred).mul_right_one
      (matOpNormLe_maskOf n)).mul_right_one (matOpNormLe_permTorusMat K ρ)
    refine (Near.eq_trans ?_ h).mono ?_
    · simp only [evalDetLetter, nfMat, Matrix.mul_assoc]
    · linarith

/-- **Normal form of a deterministic gap on `Kˣ`**: the full-torus matrix of any deterministic
path `g` is within a remainder of weight `22 |g|²` of `T_w m R_π`, where `(w, m, π)` is the
semidirect normal form `detNormalForm g`. -/
theorem near_evalDetPath_nfMat (g : List DetLetter) :
    Near (evalOpenPath K hq (g.map OpenLetter.det)) (nfMat K (detNormalForm g))
      (22 * g.length ^ 2) := by
  induction g with
  | nil =>
    refine (Near.of_eq ?_).mono (by simp)
    simp [detNormalForm, detNormalFormOne, nfMat, confWordMat, maskOf_zero, permTorusMat_one]
  | cons l g ih =>
    have h1 : Near (evalDetLetter K l * evalOpenPath K hq (g.map OpenLetter.det))
        (evalDetLetter K l * nfMat K (detNormalForm g)) (22 * g.length ^ 2) :=
      ih.mul_left_one (matOpNormLe_evalDetLetter hq l)
    have h2 := near_letter_mul_nfMat hq l (detNormalForm g) (detNormalForm_reduced g)
    have hlen : ((detNormalForm g).confWord.length : ℝ) ≤ g.length := by
      exact_mod_cast length_detNormalForm_confWord_le g
    refine (Near.eq_trans ?_ (h1.trans h2)).mono ?_
    · simp [evalOpenPath, evalOpenLetter]
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith

end NormalForm

/-! ## Section 6: the group of reduced normal forms and the pair stabilizer -/

section Group

theorem reduceWord_append_reduceWord_right' (u v : List (Fin 4)) :
    reduceWord (u ++ reduceWord v) = reduceWord (u ++ v) := by
  induction u with
  | nil => simp [reduceWord_eq_of_reduced (reduceWord_reduced v)]
  | cons a u ih => simp only [List.cons_append, reduceWord, ih]

theorem reduceWord_reduceWord_append_left' (u v : List (Fin 4)) :
    reduceWord (reduceWord u ++ v) = reduceWord (u ++ v) := by
  induction u with
  | nil => simp [reduceWord]
  | cons a u ih =>
    rw [reduceWord, List.cons_append, reduceWord, ← ih]
    cases hu : reduceWord u with
    | nil => simp [reduceStep, reduceWord]
    | cons b rest =>
      simp only [reduceStep]
      split_ifs with hab
      · subst hab
        exact (reduceWord_cons_self a (rest ++ v)).symm
      · simp only [List.cons_append, reduceWord]
        rfl

theorem reduceWord_append_reduceWord (u v : List (Fin 4)) :
    reduceWord (reduceWord u ++ reduceWord v) = reduceWord (u ++ v) := by
  rw [reduceWord_reduceWord_append_left', reduceWord_append_reduceWord_right']

theorem mem_of_mem_reduceStep {a x : Fin 4} {w : List (Fin 4)} (h : x ∈ reduceStep a w) :
    x = a ∨ x ∈ w := by
  cases w with
  | nil => simpa [reduceStep] using h
  | cons b rest =>
    simp only [reduceStep] at h
    split_ifs at h
    · exact Or.inr (List.mem_cons_of_mem b h)
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl h
      · exact Or.inr h

theorem mem_of_mem_reduceWord {x : Fin 4} : ∀ {w : List (Fin 4)}, x ∈ reduceWord w → x ∈ w
  | [], h => h
  | a :: w, h => by
    rcases mem_of_mem_reduceStep h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (mem_of_mem_reduceWord h')

theorem reduceWord_map_injective {f : Fin 4 → Fin 4} (hf : Function.Injective f)
    (w : List (Fin 4)) : reduceWord (w.map f) = (reduceWord w).map f := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, reduceWord, ih]
    cases reduceWord w with
    | nil => rfl
    | cons b rest =>
      simp only [List.map_cons, reduceStep]
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab, hf.ne hab]

deriving instance DecidableEq for DetNormalForm

/-- The reduced semidirect normal forms: the group generated by the deterministic letters
modulo the relations of `detNormalForm`. -/
def RNF : Type := {nf : DetNormalForm // Paley.Arithmetic.ReducedWord nf.confWord}

instance : DecidableEq RNF :=
  inferInstanceAs (DecidableEq {nf : DetNormalForm // Paley.Arithmetic.ReducedWord nf.confWord})

instance : Group RNF where
  mul x y := ⟨detNormalFormMul x.val y.val, reduceWord_reduced _⟩
  one := ⟨detNormalFormOne, trivial⟩
  inv x := ⟨detNormalFormInv x.val, detNormalFormInv_reduced x.property⟩
  mul_assoc x y z := Subtype.ext (detNormalFormMul_assoc _ _ _)
  one_mul x := Subtype.ext (detNormalFormMul_one_left _ x.property)
  mul_one x := Subtype.ext (detNormalFormMul_one_right _ x.property)
  inv_mul_cancel x := Subtype.ext (detNormalFormMul_inv_left _)

theorem RNF.mul_val (x y : RNF) : (x * y).val = detNormalFormMul x.val y.val := rfl

theorem RNF.one_val : (1 : RNF).val = detNormalFormOne := rfl

theorem RNF.inv_val (x : RNF) : x⁻¹.val = detNormalFormInv x.val := rfl

/-- The normal form of a deterministic path as a group element. -/
def nfG (g : List DetLetter) : RNF := ⟨detNormalForm g, detNormalForm_reduced g⟩

theorem nfG_append (g₁ g₂ : List DetLetter) : nfG (g₁ ++ g₂) = nfG g₁ * nfG g₂ :=
  Subtype.ext (detNormalForm_append g₁ g₂)

theorem nfG_nil : nfG [] = 1 := rfl

/-- The finite part `(m, π)` (empty conference word). -/
def fF (m : Fin 4) (π : Equiv.Perm (Fin 3)) : RNF := ⟨⟨[], m, π⟩, trivial⟩

/-- The conference part: the reduced conference word `w` with trivial mask and permutation. -/
def tW (w : List (Fin 4)) : RNF := ⟨⟨reduceWord w, 0, 1⟩, reduceWord_reduced w⟩

theorem fF_mul_fF (m m' : Fin 4) (π π' : Equiv.Perm (Fin 3)) :
    fF m π * fF m' π' = fF (xorFin4 m (actMask π m')) (π * π') := rfl

theorem tW_mul_tW (u v : List (Fin 4)) : tW u * tW v = tW (u ++ v) := by
  apply Subtype.ext
  change detNormalFormMul _ _ = _
  simp only [detNormalFormMul, actConf_one, xorFin4_zero_left, List.map_id', actMask_one,
    mul_one, tW, reduceWord_append_reduceWord]

theorem tW_nil : tW [] = 1 := rfl

theorem tW_mul_fF (w : List (Fin 4)) (m : Fin 4) (π : Equiv.Perm (Fin 3)) :
    (tW w * fF m π).val = ⟨reduceWord w, m, π⟩ := by
  change detNormalFormMul _ _ = _
  simp only [detNormalFormMul, tW, fF, List.map_nil, List.append_nil, actMask_one,
    xorFin4_zero_left, one_mul, reduceWord_eq_of_reduced (reduceWord_reduced w)]

theorem eq_tW_mul_fF (x : RNF) : x = tW x.val.confWord * fF x.val.mask x.val.perm := by
  apply Subtype.ext
  rw [tW_mul_fF, reduceWord_eq_of_reduced x.property]

theorem reduceWord_eq_iff_tW {u v : List (Fin 4)} : tW u = tW v ↔ reduceWord u = reduceWord v :=
  ⟨fun h => congrArg (fun x : RNF => x.val.confWord) h, fun h => Subtype.ext (by
    change (⟨reduceWord u, 0, 1⟩ : DetNormalForm) = ⟨reduceWord v, 0, 1⟩
    rw [h])⟩

/-- Conjugation of a conference word by a finite element: the affine relabeling
`a ↦ m ⊕ actConf π a`. -/
theorem fF_mul_tW_mul_inv (m : Fin 4) (π : Equiv.Perm (Fin 3)) (w : List (Fin 4)) :
    fF m π * tW w * (fF m π)⁻¹ = tW (w.map fun a => xorFin4 m (actConf π a)) := by
  have hinj : Function.Injective fun a => xorFin4 m (actConf π a) :=
    (xorFin4_injective' m).comp (actConf_injective' π)
  apply Subtype.ext
  change detNormalFormMul (detNormalFormMul _ _) (detNormalFormInv _) = _
  simp only [detNormalFormMul, detNormalFormInv, fF, tW, List.nil_append, List.reverse_nil,
    List.map_nil, List.append_nil, actMask_zero', xorFin4_zero_right, mul_one]
  rw [reduceWord_eq_of_reduced (reducedWord_map hinj (reduceWord_reduced w)),
    reduceWord_map_injective hinj, actMask_mul_inv_self, xorFin4_self, mul_inv_cancel,
    reduceWord_eq_of_reduced (reduceWord_reduced w), reduceWord_map_injective hinj]

/-- The pair-chart stabilizer `⟨U, d₀, R_j⟩`: conference letters in `{T₀, T₂}`, mask in
`{1, d₀}` and permutation in `{1, j}`. -/
def InStab (nf : DetNormalForm) : Prop :=
  (nf.perm = 1 ∨ nf.perm = permJ) ∧ (nf.mask = 0 ∨ nf.mask = 2) ∧
    ∀ a ∈ nf.confWord, a = 0 ∨ a = 2

theorem stab_letter (m : Fin 4) (π : Equiv.Perm (Fin 3)) (a : Fin 4)
    (hπ : π = 1 ∨ π = permJ) (hm : m = 0 ∨ m = 2) (ha : a = 0 ∨ a = 2) :
    xorFin4 m (actConf π a) = 0 ∨ xorFin4 m (actConf π a) = 2 := by
  rcases hπ with rfl | rfl <;> rcases hm with rfl | rfl <;> rcases ha with rfl | rfl <;> decide

theorem stab_mask (m m' : Fin 4) (π : Equiv.Perm (Fin 3)) (hπ : π = 1 ∨ π = permJ)
    (hm : m = 0 ∨ m = 2) (hm' : m' = 0 ∨ m' = 2) :
    xorFin4 m (actMask π m') = 0 ∨ xorFin4 m (actMask π m') = 2 := by
  rcases hπ with rfl | rfl <;> rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl <;> decide

/-- The pair stabilizer as a subgroup of `RNF`. -/
def stabH : Subgroup RNF where
  carrier := {x | InStab x.val}
  mul_mem' {x y} hx hy := by
    obtain ⟨hπx, hmx, hwx⟩ := hx
    obtain ⟨hπy, hmy, hwy⟩ := hy
    refine ⟨?_, stab_mask _ _ _ hπx hmx hmy, fun a ha => ?_⟩
    · change x.val.perm * y.val.perm = 1 ∨ x.val.perm * y.val.perm = permJ
      rcases hπx with h | h <;> rcases hπy with h' | h' <;> rw [h, h'] <;> decide
    · rcases List.mem_append.mp (mem_of_mem_reduceWord ha) with ha | ha
      · exact hwx a ha
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact stab_letter _ _ _ hπx hmx (hwy b hb)
  one_mem' := ⟨Or.inl rfl, Or.inl rfl, fun _ h => absurd h List.not_mem_nil⟩
  inv_mem' {x} hx := by
    obtain ⟨hπ, hm, hw⟩ := hx
    have hπ' : x.val.perm⁻¹ = 1 ∨ x.val.perm⁻¹ = permJ := by
      rcases hπ with h | h <;> rw [h] <;> decide
    refine ⟨hπ', ?_, fun a ha => ?_⟩
    · change actMask x.val.perm⁻¹ x.val.mask = 0 ∨ actMask x.val.perm⁻¹ x.val.mask = 2
      have := stab_mask 0 x.val.mask x.val.perm⁻¹ hπ' (Or.inl rfl) hm
      rwa [xorFin4_zero_left] at this
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have h1 := stab_letter x.val.mask 1 b (Or.inl rfl) hm (hw b (List.mem_reverse.mp hb))
      rw [actConf_one] at h1
      have h2 := stab_letter 0 _ _ hπ' (Or.inl rfl) h1
      rwa [xorFin4_zero_left] at h2

theorem mem_stabH {x : RNF} : x ∈ stabH ↔ InStab x.val := Iff.rfl

theorem stripStabilizer_eq_nil_iff' (w : List (Fin 4)) :
    StabilizerStripping.stripStabilizer 1 0 w = [] ↔ ∀ a ∈ w, a = 0 ∨ a = 2 := by
  have hl : ∀ a : Fin 4, StabilizerStripping.letterSign a 1 = 0 ↔ (a = 0 ∨ a = 2) := by decide
  induction w with
  | nil => simp [StabilizerStripping.stripStabilizer]
  | cons a w ih =>
    simp only [StabilizerStripping.stripStabilizer, List.mem_cons, forall_eq_or_imp]
    split_ifs with ha
    · have h := (hl a).mp ha
      simp [ih, h]
    · have h : ¬ (a = 0 ∨ a = 2) := fun h => ha ((hl a).mpr h)
      simp [h]

/-- `inPairStabGap` is membership of the normal form in the pair stabilizer `stabH`. -/
theorem inPairStabGap_iff_mem (g : List DetLetter) : inPairStabGap g ↔ nfG g ∈ stabH := by
  have hπ : ∀ π : Equiv.Perm (Fin 3), π 2 = 2 ↔ (π = 1 ∨ π = permJ) := by decide
  rw [inPairStabGap, mem_stabH, InStab, stripStabilizer_eq_nil_iff', hπ]
  rfl

theorem isOutsidePairStabGap_iff (g : List DetLetter) :
    isOutsidePairStabGap g ↔ nfG g ∉ stabH :=
  not_congr (inPairStabGap_iff_mem g)

end Group

/-! ## Section 7: the group algebra, the sign idempotent and the twirl -/

section GroupAlgebra

open MonoidAlgebra

/-- The real group algebra of the reduced normal forms. -/
abbrev GA := MonoidAlgebra ℝ RNF

/-- The basis element of a group element. -/
def sg (x : RNF) : GA := MonoidAlgebra.single x 1

theorem sg_mul_sg (x y : RNF) : sg x * sg y = sg (x * y) := by
  simp [sg, single_mul_single]

theorem sg_one : sg 1 = 1 := rfl

theorem sg_mul_sg_inv (x : RNF) : sg x * sg x⁻¹ = 1 := by
  rw [sg_mul_sg, mul_inv_cancel, sg_one]

theorem sg_inv_mul_sg (x : RNF) : sg x⁻¹ * sg x = 1 := by
  rw [sg_mul_sg, inv_mul_cancel, sg_one]

open Classical in
/-- The projection of the group algebra onto a subgroup `S` (the conditional expectation onto
`ℝ[S]`): keep the coefficients of the elements of `S`. -/
def projS (S : Subgroup RNF) : GA →ₗ[ℝ] GA where
  toFun x := MonoidAlgebra.ofCoeff (x.coeff.filter (· ∈ S))
  map_add' x y := by
    rw [MonoidAlgebra.coeff_add, Finsupp.filter_add, MonoidAlgebra.ofCoeff_add]
  map_smul' r x := by
    rw [MonoidAlgebra.coeff_smul, Finsupp.filter_smul]
    rfl

open Classical in
theorem projS_single (S : Subgroup RNF) (g : RNF) (r : ℝ) :
    projS S (MonoidAlgebra.single g r) = if g ∈ S then MonoidAlgebra.single g r else 0 := by
  classical
  change MonoidAlgebra.ofCoeff ((Finsupp.single g r).filter (· ∈ S)) = _
  split_ifs with h
  · rw [Finsupp.filter_single_of_pos _ h]
    rfl
  · rw [Finsupp.filter_single_of_neg _ h]
    rfl

open Classical in
theorem projS_sg (S : Subgroup RNF) (g : RNF) : projS S (sg g) = if g ∈ S then sg g else 0 :=
  projS_single S g 1

theorem projS_single_mul_left (S : Subgroup RNF) {h : RNF} (hh : h ∈ S) (r : ℝ) (y : GA) :
    projS S (MonoidAlgebra.single h r * y) = MonoidAlgebra.single h r * projS S y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | single g c =>
    rw [single_mul_single, projS_single, projS_single]
    by_cases hg : g ∈ S
    · simp [hg, S.mul_mem_cancel_left hh, single_mul_single]
    · simp [hg, S.mul_mem_cancel_left hh]

theorem projS_single_mul_right (S : Subgroup RNF) {h : RNF} (hh : h ∈ S) (r : ℝ) (y : GA) :
    projS S (y * MonoidAlgebra.single h r) = projS S y * MonoidAlgebra.single h r := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | single g c =>
    rw [single_mul_single, projS_single, projS_single]
    by_cases hg : g ∈ S
    · simp [hg, S.mul_mem_cancel_right hh, single_mul_single]
    · simp [hg, S.mul_mem_cancel_right hh]

theorem projS_projS_mul (S : Subgroup RNF) (a y : GA) :
    projS S (projS S a * y) = projS S a * projS S y := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x z hx hz => rw [map_add, add_mul, map_add, hx, hz, add_mul]
  | single g c =>
    rw [projS_single]
    split_ifs with hg
    · exact projS_single_mul_left S hg c y
    · simp

theorem projS_mul_projS (S : Subgroup RNF) (a y : GA) :
    projS S (y * projS S a) = projS S y * projS S a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x z hx hz => rw [map_add, mul_add, map_add, hx, hz, mul_add]
  | single g c =>
    rw [projS_single]
    split_ifs with hg
    · exact projS_single_mul_right S hg c y
    · simp

/-- An element supported in the subgroup `S`. -/
def SuppS (S : Subgroup RNF) (a : GA) : Prop := projS S a = a

/-- **Bimodularity of the projection** over `ℝ[S]`. -/
theorem projS_mul_left {S : Subgroup RNF} {a : GA} (ha : SuppS S a) (y : GA) :
    projS S (a * y) = a * projS S y := by
  rw [← ha, projS_projS_mul, ha]

theorem projS_mul_right {S : Subgroup RNF} {a : GA} (ha : SuppS S a) (y : GA) :
    projS S (y * a) = projS S y * a := by
  rw [← ha, projS_mul_projS, ha]

theorem SuppS.mul {S : Subgroup RNF} {a b : GA} (ha : SuppS S a) (hb : SuppS S b) :
    SuppS S (a * b) := by
  rw [SuppS, projS_mul_left ha, hb]

theorem SuppS.add {S : Subgroup RNF} {a b : GA} (ha : SuppS S a) (hb : SuppS S b) :
    SuppS S (a + b) := by
  rw [SuppS, map_add, ha, hb]

theorem SuppS.sub {S : Subgroup RNF} {a b : GA} (ha : SuppS S a) (hb : SuppS S b) :
    SuppS S (a - b) := by
  rw [SuppS, map_sub, ha, hb]

theorem SuppS.smul {S : Subgroup RNF} {a : GA} (ha : SuppS S a) (r : ℝ) : SuppS S (r • a) := by
  rw [SuppS, map_smul, ha]

theorem SuppS.zero (S : Subgroup RNF) : SuppS S 0 := map_zero _

theorem SuppS.sg {S : Subgroup RNF} {g : RNF} (hg : g ∈ S) : SuppS S (sg g) := by
  rw [SuppS, projS_sg]
  simp [hg]

theorem SuppS.one (S : Subgroup RNF) : SuppS S 1 := SuppS.sg S.one_mem

theorem SuppS.sum {S : Subgroup RNF} {ι : Type*} (s : Finset ι) {f : ι → GA}
    (hf : ∀ i ∈ s, SuppS S (f i)) : SuppS S (∑ i ∈ s, f i) := by
  rw [SuppS, map_sum]
  exact Finset.sum_congr rfl hf

/-- The sign of a mark permutation, as a real number. -/
def sgnR (π : Equiv.Perm (Fin 3)) : ℝ := ((Equiv.Perm.sign π : ℤ) : ℝ)

theorem sgnR_mul (π σ : Equiv.Perm (Fin 3)) : sgnR (π * σ) = sgnR π * sgnR σ := by
  simp [sgnR, Equiv.Perm.sign_mul]

theorem sgnR_mul_self (π : Equiv.Perm (Fin 3)) : sgnR π * sgnR π = 1 := by
  rw [sgnR]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

theorem xorFin4_cancel_left (m a : Fin 4) : xorFin4 m (xorFin4 m a) = a := by
  revert m a
  decide

theorem actMask_inv_mul_self (π : Equiv.Perm (Fin 3)) (m : Fin 4) :
    actMask π⁻¹ (actMask π m) = m := by
  rw [← actMask_mul, inv_mul_cancel, actMask_one]

/-- Left multiplication by `(m, π)` on the finite part. -/
def leftF (m : Fin 4) (π : Equiv.Perm (Fin 3)) :
    Fin 4 × Equiv.Perm (Fin 3) ≃ Fin 4 × Equiv.Perm (Fin 3) where
  toFun q := (xorFin4 m (actMask π q.1), π * q.2)
  invFun q := (actMask π⁻¹ (xorFin4 m q.1), π⁻¹ * q.2)
  left_inv q := by
    simp only [xorFin4_cancel_left, actMask_inv_mul_self, inv_mul_cancel_left]
  right_inv q := by
    simp only [actMask_mul_inv_self, xorFin4_cancel_left, mul_inv_cancel_left]

theorem fF_mul_fF_leftF (m : Fin 4) (π : Equiv.Perm (Fin 3)) (q : Fin 4 × Equiv.Perm (Fin 3)) :
    fF m π * fF q.1 q.2 = fF (leftF m π q).1 (leftF m π q).2 := rfl

/-- Right multiplication by `(m, π)` on the finite part. -/
def rightF (m : Fin 4) (π : Equiv.Perm (Fin 3)) :
    Fin 4 × Equiv.Perm (Fin 3) ≃ Fin 4 × Equiv.Perm (Fin 3) where
  toFun q := (xorFin4 q.1 (actMask q.2 m), q.2 * π)
  invFun q := (xorFin4 q.1 (actMask (q.2 * π⁻¹) m), q.2 * π⁻¹)
  left_inv q := by
    simp only [mul_inv_cancel_right, xorFin4_assoc, xorFin4_self, xorFin4_zero_right]
  right_inv q := by
    simp only [inv_mul_cancel_right, xorFin4_assoc, xorFin4_self, xorFin4_zero_right]

theorem fF_mul_fF_rightF (m : Fin 4) (π : Equiv.Perm (Fin 3)) (q : Fin 4 × Equiv.Perm (Fin 3)) :
    fF q.1 q.2 * fF m π = fF (rightF m π q).1 (rightF m π q).2 := rfl

/-- **The sign idempotent** `e = (1/24) ∑_{(m, π)} sgn(π) (m, π)` of the finite group
`K₄ ⋊ S₃ ≅ S₄`; it is the image of the sign projection `(1/6) ∑ sgn(π) D₊ R_π D₊`. -/
def eSgn : GA := ∑ q : Fin 4 × Equiv.Perm (Fin 3), (sgnR q.2 / 24) • sg (fF q.1 q.2)

theorem sg_fF_mul_eSgn (m : Fin 4) (π : Equiv.Perm (Fin 3)) :
    sg (fF m π) * eSgn = sgnR π • eSgn := by
  rw [eSgn, Finset.mul_sum, Finset.smul_sum]
  simp_rw [mul_smul_comm, sg_mul_sg, fF_mul_fF_leftF, smul_smul]
  rw [← Equiv.sum_comp (leftF m π) (fun q => (sgnR π * (sgnR q.2 / 24)) • sg (fF q.1 q.2))]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  change sgnR q.2 / 24 = sgnR π * (sgnR (π * q.2) / 24)
  rw [sgnR_mul, ← mul_div_assoc, ← mul_assoc, sgnR_mul_self, one_mul]

theorem eSgn_mul_sg_fF (m : Fin 4) (π : Equiv.Perm (Fin 3)) :
    eSgn * sg (fF m π) = sgnR π • eSgn := by
  rw [eSgn, Finset.sum_mul, Finset.smul_sum]
  simp_rw [smul_mul_assoc, sg_mul_sg, fF_mul_fF_rightF, smul_smul]
  rw [← Equiv.sum_comp (rightF m π) (fun q => (sgnR π * (sgnR q.2 / 24)) • sg (fF q.1 q.2))]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  change sgnR q.2 / 24 = sgnR π * (sgnR (q.2 * π) / 24)
  rw [sgnR_mul, mul_comm (sgnR q.2), ← mul_div_assoc, ← mul_assoc, sgnR_mul_self, one_mul]

/-- **The twirl** `Tw(x) = (1/24) ∑_{f} f x f⁻¹` over the finite part. -/
def twirl (x : GA) : GA :=
  ∑ q : Fin 4 × Equiv.Perm (Fin 3), (1 / 24 : ℝ) • (sg (fF q.1 q.2) * x * sg (fF q.1 q.2)⁻¹)

/-- **Twirl identity**: `e x e = Tw(x) e`. -/
theorem eSgn_mul_mul_eSgn (x : GA) : eSgn * x * eSgn = twirl x * eSgn := by
  have hsum : eSgn * x * eSgn = ∑ q : Fin 4 × Equiv.Perm (Fin 3),
      (sgnR q.2 / 24) • (sg (fF q.1 q.2) * x * eSgn) := by
    nth_rewrite 1 [eSgn]
    rw [Finset.sum_mul, Finset.sum_mul]
    simp only [smul_mul_assoc]
  rw [hsum, twirl, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e1 : sg (fF q.1 q.2) * x * eSgn =
      sg (fF q.1 q.2) * x * sg (fF q.1 q.2)⁻¹ * (sg (fF q.1 q.2) * eSgn) := by
    rw [mul_assoc (sg (fF q.1 q.2) * x), ← mul_assoc (sg _⁻¹), sg_inv_mul_sg, one_mul]
  rw [e1, sg_fF_mul_eSgn, mul_smul_comm, smul_smul, smul_mul_assoc]
  congr 1
  rw [div_mul_eq_mul_div, sgnR_mul_self]

theorem sg_fF_inv (m : Fin 4) (π : Equiv.Perm (Fin 3)) :
    (fF m π)⁻¹ = fF (actMask π⁻¹ m) π⁻¹ := rfl

/-- The twirl commutes with the finite part. -/
theorem sg_fF_mul_twirl (m : Fin 4) (π : Equiv.Perm (Fin 3)) (x : GA) :
    sg (fF m π) * twirl x = twirl x * sg (fF m π) := by
  have key : sg (fF m π) * twirl x * sg (fF m π)⁻¹ = twirl x := by
    rw [twirl, Finset.mul_sum, Finset.sum_mul]
    simp_rw [mul_smul_comm, smul_mul_assoc]
    have h : ∀ q : Fin 4 × Equiv.Perm (Fin 3),
        sg (fF m π) * (sg (fF q.1 q.2) * x * sg (fF q.1 q.2)⁻¹) * sg (fF m π)⁻¹ =
          sg (fF (leftF m π q).1 (leftF m π q).2) * x *
            sg (fF (leftF m π q).1 (leftF m π q).2)⁻¹ := fun q => by
      rw [← fF_mul_fF_leftF, mul_inv_rev, ← sg_mul_sg, ← sg_mul_sg (fF q.1 q.2)⁻¹]
      simp only [mul_assoc]
    simp_rw [h]
    exact Equiv.sum_comp (leftF m π) (fun q => (1 / 24 : ℝ) •
      (sg (fF q.1 q.2) * x * sg (fF q.1 q.2)⁻¹))
  calc sg (fF m π) * twirl x = sg (fF m π) * twirl x * sg (fF m π)⁻¹ * sg (fF m π) := by
        rw [mul_assoc _ (sg _⁻¹), sg_inv_mul_sg, mul_one]
    _ = twirl x * sg (fF m π) := by rw [key]

/-- An element commuting with the finite part. -/
def CommF (y : GA) : Prop := ∀ (m : Fin 4) (π : Equiv.Perm (Fin 3)),
  sg (fF m π) * y = y * sg (fF m π)

theorem commF_twirl (x : GA) : CommF (twirl x) := fun m π => sg_fF_mul_twirl m π x

theorem CommF.mul {y z : GA} (hy : CommF y) (hz : CommF z) : CommF (y * z) := fun m π => by
  rw [← mul_assoc, hy, mul_assoc, hz, mul_assoc]

theorem commF_one : CommF 1 := fun _ _ => by rw [one_mul, mul_one]

theorem twirl_mul_of_commF (x : GA) {y : GA} (hy : CommF y) : twirl (x * y) = twirl x * y := by
  rw [twirl, twirl, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc]
  congr 1
  have h1 : y * sg (fF q.1 q.2)⁻¹ = sg (fF q.1 q.2)⁻¹ * y := by
    rw [sg_fF_inv, hy]
  simp only [mul_assoc]
  rw [h1]

theorem eSgn_mul_commF {y : GA} (hy : CommF y) : eSgn * y = y * eSgn := by
  rw [eSgn, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, hy]

end GroupAlgebra

/-! ## Section 8: the corner elements `J`, `σ_k` and the sign idempotent -/

section Corner

/-- The mask `d₀` in the group algebra. -/
def d0A : GA := sg (fF 2 1)

/-- The inversion `R_j` in the group algebra. -/
def rjA : GA := sg (fF 0 permJ)

/-- `Q₊ = (1 + d₀) / 2`. -/
def qA : GA := (1 / 2 : ℝ) • (1 + d0A)

/-- `(1 - R_j) / 2`. -/
def jrA : GA := (1 / 2 : ℝ) • (1 - rjA)

/-- The image `J = Q₊ (1 - R_j) / 2` of the sine projection. -/
def jA : GA := qA * jrA

/-- The basis element of a conference word. -/
def tA (w : List (Fin 4)) : GA := sg (tW w)

/-- The spine element `σ_k = (T₀ T₂ T₀ ⋯ + T₂ T₀ T₂ ⋯) / 2` (`k` letters each). -/
def sigA (k : ℕ) : GA := (1 / 2 : ℝ) • (tA (altWordList 0 2 k) + tA (altWordList 2 0 k))

theorem fF_two_one_inv : (fF 2 1)⁻¹ = fF 2 1 := by decide

theorem fF_zero_permJ_inv : (fF 0 permJ)⁻¹ = fF 0 permJ := by decide

theorem d0A_mul_self : d0A * d0A = 1 := by
  rw [d0A, sg_mul_sg, show fF 2 1 * fF 2 1 = 1 by decide, sg_one]

theorem fF_congr {m m' : Fin 4} {π π' : Equiv.Perm (Fin 3)} (h₁ : m = m') (h₂ : π = π') :
    fF m π = fF m' π' := by
  subst h₁ h₂
  rfl

theorem rjA_mul_self : rjA * rjA = 1 := by
  rw [rjA, sg_mul_sg, fF_mul_fF, fF_congr (m' := 0) (π' := 1) (by decide) (by decide)]
  rfl

theorem d0A_mul_rjA : d0A * rjA = rjA * d0A := by
  rw [d0A, rjA, sg_mul_sg, sg_mul_sg, show fF 2 1 * fF 0 permJ = fF 0 permJ * fF 2 1 by decide]

theorem qA_mul_self : qA * qA = qA := by
  simp only [qA, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, d0A_mul_self]
  module

theorem jrA_mul_self : jrA * jrA = jrA := by
  simp only [jrA, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, rjA_mul_self]
  module

theorem qA_mul_jrA : qA * jrA = jrA * qA := by
  simp only [qA, jrA, smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    d0A_mul_rjA]
  module

theorem jA_mul_self : jA * jA = jA := by
  rw [jA, mul_assoc, ← mul_assoc jrA, ← qA_mul_jrA, mul_assoc, jrA_mul_self, ← mul_assoc,
    qA_mul_self]

theorem sgnR_one : sgnR 1 = 1 := by simp [sgnR]

theorem sgnR_permJ : sgnR permJ = -1 := by
  simp [sgnR, permJ, Equiv.Perm.sign_swap (show (0 : Fin 3) ≠ 1 by decide)]

theorem d0A_mul_eSgn : d0A * eSgn = eSgn := by
  rw [d0A, sg_fF_mul_eSgn, sgnR_one, one_smul]

theorem rjA_mul_eSgn : rjA * eSgn = -eSgn := by
  rw [rjA, sg_fF_mul_eSgn, sgnR_permJ, neg_one_smul]

theorem eSgn_mul_d0A : eSgn * d0A = eSgn := by
  rw [d0A, eSgn_mul_sg_fF, sgnR_one, one_smul]

theorem eSgn_mul_rjA : eSgn * rjA = -eSgn := by
  rw [rjA, eSgn_mul_sg_fF, sgnR_permJ, neg_one_smul]

theorem jA_mul_eSgn : jA * eSgn = eSgn := by
  simp only [jA, qA, jrA, smul_mul_assoc, add_mul, sub_mul, one_mul, mul_assoc, d0A_mul_eSgn,
    rjA_mul_eSgn, mul_smul_comm, mul_sub, mul_neg, mul_one]
  module

theorem eSgn_mul_jA : eSgn * jA = eSgn := by
  simp only [jA, qA, jrA, mul_smul_comm, mul_add, mul_sub, mul_one, ← mul_assoc, eSgn_mul_d0A,
    eSgn_mul_rjA, smul_mul_assoc, add_mul]
  module

theorem qA_mul_d0A : qA * d0A = qA := by
  simp only [qA, smul_mul_assoc, add_mul, one_mul, d0A_mul_self]
  rw [add_comm]

theorem d0A_mul_qA : d0A * qA = qA := by
  simp only [qA, mul_smul_comm, mul_add, mul_one, d0A_mul_self]
  rw [add_comm]

theorem jrA_mul_d0A : jrA * d0A = d0A * jrA := by
  simp only [jrA, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, d0A_mul_rjA]

theorem jA_mul_d0A : jA * d0A = jA := by
  rw [jA, mul_assoc, jrA_mul_d0A, ← mul_assoc, qA_mul_d0A]

theorem d0A_mul_jA : d0A * jA = jA := by
  rw [jA, ← mul_assoc, d0A_mul_qA]

theorem altWordList_map (f : Fin 4 → Fin 4) (a b : Fin 4) (k : ℕ) :
    (altWordList a b k).map f = altWordList (f a) (f b) k := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp [altWordList, ih]

theorem d0A_mul_tA_mul_d0A (w : List (Fin 4)) :
    d0A * tA w * d0A = tA (w.map (xorFin4 2)) := by
  have h := fF_mul_tW_mul_inv 2 1 w
  rw [fF_two_one_inv] at h
  simp only [actConf_one] at h
  rw [d0A, tA, sg_mul_sg, sg_mul_sg, h, tA]

theorem rjA_mul_tA_mul_rjA (w : List (Fin 4)) :
    rjA * tA w * rjA = tA (w.map (actConf permJ)) := by
  have h := fF_mul_tW_mul_inv 0 permJ w
  rw [fF_zero_permJ_inv] at h
  simp only [xorFin4_zero_left] at h
  rw [rjA, tA, sg_mul_sg, sg_mul_sg, h, tA]

theorem conj_sigA {x : GA} (hx : x * x = 1) (h02 : ∀ w, x * tA (altWordList 0 2 w) * x =
    tA (altWordList 2 0 w)) (k : ℕ) : x * sigA k = sigA k * x := by
  have h20 : x * tA (altWordList 2 0 k) * x = tA (altWordList 0 2 k) := by
    rw [← h02 k, ← mul_assoc, ← mul_assoc, hx, one_mul, mul_assoc, hx, mul_one]
  have key : x * sigA k * x = sigA k := by
    rw [sigA, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h02, h20, add_comm]
  calc x * sigA k = x * sigA k * x * x := by rw [mul_assoc _ x x, hx, mul_one]
    _ = sigA k * x := by rw [key]

theorem d0A_mul_sigA (k : ℕ) : d0A * sigA k = sigA k * d0A :=
  conj_sigA d0A_mul_self (fun w => by
    rw [d0A_mul_tA_mul_d0A, altWordList_map]
    rfl) k

theorem rjA_mul_sigA (k : ℕ) : rjA * sigA k = sigA k * rjA :=
  conj_sigA rjA_mul_self (fun w => by
    rw [rjA_mul_tA_mul_rjA, altWordList_map, actConf_permJ_zero,
      show actConf permJ 2 = 0 by decide]) k

theorem qA_mul_sigA (k : ℕ) : qA * sigA k = sigA k * qA := by
  simp only [qA, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, d0A_mul_sigA]

theorem jrA_mul_sigA (k : ℕ) : jrA * sigA k = sigA k * jrA := by
  simp only [jrA, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, rjA_mul_sigA]

theorem jA_mul_sigA (k : ℕ) : jA * sigA k = sigA k * jA := by
  rw [jA, mul_assoc, jrA_mul_sigA, ← mul_assoc, qA_mul_sigA, mul_assoc]

theorem tA_cons (a : Fin 4) (w : List (Fin 4)) : tA [a] * tA w = tA (a :: w) := by
  rw [tA, tA, sg_mul_sg, tW_mul_tW, List.singleton_append, tA]

theorem tA_cons_cons (a : Fin 4) (w : List (Fin 4)) : tA (a :: a :: w) = tA w := by
  rw [tA, tA, reduceWord_eq_iff_tW.mpr (reduceWord_cons_self a w)]

theorem sigA_zero : sigA 0 = 1 := by
  rw [sigA, altWordList, altWordList, tA, tW_nil, sg_one, ← two_smul ℝ (1 : GA), smul_smul]
  norm_num

theorem sigA_succ_rec (k : ℕ) :
    sigA 1 * sigA (k + 1) = (1 / 2 : ℝ) • sigA (k + 2) + (1 / 2 : ℝ) • sigA k := by
  have h1 : sigA 1 = (1 / 2 : ℝ) • (tA [0] + tA [2]) := rfl
  have a1 : tA [0] * tA (altWordList 0 2 (k + 1)) = tA (altWordList 2 0 k) := by
    rw [tA_cons, show altWordList 0 2 (k + 1) = 0 :: altWordList 2 0 k from rfl, tA_cons_cons]
  have a2 : tA [0] * tA (altWordList 2 0 (k + 1)) = tA (altWordList 0 2 (k + 2)) := by
    rw [tA_cons]
    rfl
  have a3 : tA [2] * tA (altWordList 0 2 (k + 1)) = tA (altWordList 2 0 (k + 2)) := by
    rw [tA_cons]
    rfl
  have a4 : tA [2] * tA (altWordList 2 0 (k + 1)) = tA (altWordList 0 2 k) := by
    rw [tA_cons, show altWordList 2 0 (k + 1) = 2 :: altWordList 0 2 k from rfl, tA_cons_cons]
  rw [h1, sigA, sigA, sigA, smul_mul_smul_comm, add_mul, mul_add, mul_add, a1, a2, a3, a4]
  module

/-- `σ_k = T_k(σ₁)`. -/
theorem sigA_eq_evalChebT (k : ℕ) : sigA k = evalChebT (sigA 1) k := by
  have key : ∀ k, sigA k = evalChebT (sigA 1) k ∧ sigA (k + 1) = evalChebT (sigA 1) (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by rw [sigA_zero, evalChebT_zero], by rw [evalChebT_one']⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [evalChebT_add_two, ← ih.1, ← ih.2, sigA_succ_rec]
      module
  exact (key k).1

end Corner

/-! ## Section 9: the twirl of a spine element is the pair average of the tree model -/

section Twirl

open Paley.FreeProb.Row5SineDiagonalization Paley.FreeProb.AmalgamatedCentering

/-- Relabel the tree letters so that the tree spine `{0, 1}` becomes `{T₀, T₂} = {U, d₀ U d₀}`. -/
def kap (a : Fin 4) : Fin 4 := ![0, 2, 1, 3] a

theorem kap_injective : Function.Injective kap := by decide

/-- The image of a tree string in the group algebra. -/
def treeA (w : List (Fin 4)) : GA := tA (w.map kap)

theorem treeA_append (u v : List (Fin 4)) : treeA (u ++ v) = treeA u * treeA v := by
  rw [treeA, treeA, treeA, tA, tA, tA, sg_mul_sg, tW_mul_tW, List.map_append]

theorem treeA_nil : treeA [] = 1 := rfl

/-- The pair `(φ 0, φ 2)` of images of the spine letters under the finite element `q`. -/
def gq (q : Fin 4 × Equiv.Perm (Fin 3)) : Fin 4 × Fin 4 :=
  (xorFin4 q.1 (actConf q.2 0), xorFin4 q.1 (actConf q.2 2))

theorem card_fiber_gq : ∀ y : Fin 4 × Fin 4,
    (Finset.univ.filter (fun q => gq q = y)).card = if y.1 = y.2 then 0 else 2 := by
  decide

theorem sum_gq {M : Type*} [AddCommMonoid M] (F : Fin 4 × Fin 4 → M) :
    ∑ q : Fin 4 × Equiv.Perm (Fin 3), F (gq q) =
      ∑ y : Fin 4 × Fin 4, (if y.1 = y.2 then 0 else 2) • F y := by
  rw [← Finset.sum_fiberwise' Finset.univ gq F]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_const, card_fiber_gq]

theorem sg_mul_tA_mul_inv (q : Fin 4 × Equiv.Perm (Fin 3)) (w : List (Fin 4)) :
    sg (fF q.1 q.2) * tA w * sg (fF q.1 q.2)⁻¹ =
      tA (w.map fun a => xorFin4 q.1 (actConf q.2 a)) := by
  rw [tA, sg_mul_sg, sg_mul_sg, fF_mul_tW_mul_inv, tA]

/-- The two alternating words of length `j` on the letters `a, b`. -/
def altPair (j : ℕ) (y : Fin 4 × Fin 4) : GA :=
  tA (altWordList y.1 y.2 j) + tA (altWordList y.2 y.1 j)

theorem sg_mul_sigA_mul_inv (q : Fin 4 × Equiv.Perm (Fin 3)) (j : ℕ) :
    sg (fF q.1 q.2) * sigA j * sg (fF q.1 q.2)⁻¹ = (1 / 2 : ℝ) • altPair j (gq q) := by
  rw [sigA, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, sg_mul_tA_mul_inv,
    sg_mul_tA_mul_inv, altWordList_map, altWordList_map]
  rfl

theorem twirl_sigA_eq_sum (j : ℕ) :
    twirl (sigA j) = ∑ y : Fin 4 × Fin 4,
      (if y.1 = y.2 then (0 : ℝ) else 1 / 24) • altPair j y := by
  rw [twirl]
  simp_rw [sg_mul_sigA_mul_inv, smul_smul]
  rw [sum_gq (fun y => ((1 / 24 : ℝ) * (1 / 2)) • altPair j y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp
  · rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num

theorem evalLin_treeA_pairAvgWords (j : ℕ) :
    evalLin treeA (pairAvgWords j) =
      ∑ i : Fin 6, (1 / 12 : ℝ) •
        altPair j (kap (Paley.FreeProb.pairOf i).1, kap (Paley.FreeProb.pairOf i).2) := by
  rw [pairAvgWords, evalLin_flatMap, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [evalLin_cons, evalLin_nil, add_zero, treeA, altWordList_map, altPair, smul_add]

/-- **The twirl of `σ_j` is the tree pair average** `pairAvg(T_j)`. -/
theorem twirl_sigA (j : ℕ) : twirl (sigA j) = evalLin treeA (pairAvgWords j) := by
  rw [twirl_sigA_eq_sum, evalLin_treeA_pairAvgWords]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_six]
  simp only [kap, Paley.FreeProb.pairOf, altPair]
  simp
  module

end Twirl

/-! ## Section 10: tree reduction, the spine coefficient and the stabilizer -/

section TreeBridge

theorem isReduced_iff : ∀ w : List (Fin 4), isReduced w = true ↔ Paley.Arithmetic.ReducedWord w
  | [] => by simp [isReduced, Paley.Arithmetic.ReducedWord]
  | [a] => by simp [isReduced, Paley.Arithmetic.ReducedWord]
  | a :: b :: t => by
    rw [isReduced, Bool.and_eq_true, isReduced_iff (b :: t), decide_eq_true_eq]
    simp only [Paley.Arithmetic.ReducedWord, List.head?_cons, ne_eq, Option.some.injEq]
    exact ⟨fun h => ⟨fun e => h.1 e.symm, h.2⟩, fun h => ⟨fun e => h.1 e.symm, h.2⟩⟩

theorem rightMul_val (u : FreeFourInv) (c : Fin 4) :
    (rightMul u c).val = reduceWord (u.val ++ [c]) := by
  by_cases h : u.val.getLast? = some c
  · have e : rightMul u c = ⟨u.val.dropLast, isReduced_dropLast u.property⟩ := by
      unfold rightMul
      exact dite_eq_left h
    obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.mp h
    have hred : Paley.Arithmetic.ReducedWord r := by
      have h1 := isReduced_dropLast u.property
      rw [hr, List.dropLast_concat] at h1
      exact (isReduced_iff r).mp h1
    have hcc : reduceWord ([c] ++ [c]) = [] := by simp [reduceWord, reduceStep]
    rw [e]
    change u.val.dropLast = _
    rw [hr, List.dropLast_concat, List.append_assoc, ← reduceWord_append_reduceWord_right', hcc,
      List.append_nil, reduceWord_eq_of_reduced hred]
  · have e : rightMul u c = ⟨u.val ++ [c], isReduced_append_singleton u.property h⟩ := by
      unfold rightMul
      exact dite_eq_right h
    rw [e]
    exact (reduceWord_eq_of_reduced ((isReduced_iff _).mp
      (isReduced_append_singleton u.property h))).symm

theorem rightMulList_val (u : FreeFourInv) (cs : List (Fin 4)) :
    (rightMulList u cs).val = reduceWord (u.val ++ cs) := by
  induction cs generalizing u with
  | nil =>
    rw [rightMulList, List.append_nil, reduceWord_eq_of_reduced ((isReduced_iff _).mp u.property)]
  | cons c cs ih =>
    rw [rightMulList, ih, rightMul_val, reduceWord_reduceWord_append_left', List.append_assoc,
      List.singleton_append]

theorem rightMulList_root_val (w : List (Fin 4)) :
    (rightMulList rootWord w).val = reduceWord w := by
  rw [rightMulList_val]
  rfl

theorem mem_altWordList {a b x : Fin 4} {n : ℕ} (h : x ∈ altWordList a b n) : x = a ∨ x = b := by
  induction n generalizing a b with
  | zero => simp [altWordList] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with h | h
    · exact Or.inl h
    · exact (ih h).symm

theorem eq_alt_of_reduced01 : ∀ r : List (Fin 4), Paley.Arithmetic.ReducedWord r →
    (∀ a ∈ r, a = 0 ∨ a = 1) → r = altWordList 0 1 r.length ∨ r = altWordList 1 0 r.length
  | [], _, _ => Or.inl rfl
  | [a], _, h => by
    rcases h a (by simp) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | a :: b :: t, hr, h => by
    obtain ⟨hab, hred⟩ := hr
    have ih := eq_alt_of_reduced01 (b :: t) hred fun x hx => h x (List.mem_cons_of_mem a hx)
    have hab' : b ≠ a := fun e => hab (by simp [e])
    have ha := h a (by simp)
    have hb := h b (by simp)
    simp only [List.length_cons] at ih ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab'
    · left
      rcases ih with e | e
      · simp [altWordList] at e
      · rw [e]
        rfl
    · right
      rcases ih with e | e
      · rw [e]
        rfl
      · simp [altWordList] at e
    · exact absurd rfl hab'

/-- The spine coefficient of the tree model reads off whether the reduced word lies in the
spine `{0, 1}`. -/
theorem spineCoeff_rightMulList (w : List (Fin 4)) :
    Row5SineDiagonalization.spineCoeff (rightMulList rootWord w) =
      if ∀ a ∈ reduceWord w, a = 0 ∨ a = 1 then 1 else 0 := by
  have hv := rightMulList_root_val w
  have hiff : (rightMulList rootWord w = altWord (by decide : (0 : Fin 4) ≠ 1)
      (rightMulList rootWord w).val.length ∨ rightMulList rootWord w =
        altWord (by decide : (1 : Fin 4) ≠ 0) (rightMulList rootWord w).val.length) ↔
      ∀ a ∈ reduceWord w, a = 0 ∨ a = 1 := by
    have hext : ∀ v u : FreeFourInv, v = u ↔ v.val = u.val :=
      fun v u => ⟨fun e => congrArg _ e, fun e => @Subtype.ext _ _ v u e⟩
    rw [hext, hext, hv]
    constructor
    · rintro (e | e) a ha <;> rw [e] at ha <;> rcases mem_altWordList ha with h | h <;> simp [h]
    · exact eq_alt_of_reduced01 _ (reduceWord_reduced w)
  rw [Row5SineDiagonalization.spineCoeff]
  exact if_congr hiff rfl rfl

theorem tA_reduceWord (w : List (Fin 4)) : tA (reduceWord w) = tA w := by
  rw [tA, tA, reduceWord_eq_iff_tW.mpr (reduceWord_eq_of_reduced (reduceWord_reduced w))]

theorem kap_mem_iff (a : Fin 4) : (kap a = 0 ∨ kap a = 2) ↔ (a = 0 ∨ a = 1) := by
  revert a
  decide

/-- A tree string lands in the pair stabilizer exactly when its reduced word is a spine word. -/
theorem tW_kap_mem_stabH_iff (w : List (Fin 4)) :
    tW (w.map kap) ∈ stabH ↔ ∀ a ∈ reduceWord w, a = 0 ∨ a = 1 := by
  rw [mem_stabH, InStab]
  change ((1 : Equiv.Perm (Fin 3)) = 1 ∨ (1 : Equiv.Perm (Fin 3)) = permJ) ∧
    ((0 : Fin 4) = 0 ∨ (0 : Fin 4) = 2) ∧ (∀ a ∈ reduceWord (w.map kap), a = 0 ∨ a = 2) ↔ _
  rw [reduceWord_map_injective kap_injective]
  simp only [true_or, true_and, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, kap_mem_iff]

theorem jA_sandwich_swap {x y : GA} (hx : d0A * x = x * d0A) (hy : d0A * y = y * d0A) (n : ℕ) :
    jA * x * tA (altWordList 0 2 n) * y * jA = jA * x * tA (altWordList 2 0 n) * y * jA := by
  have hc : d0A * tA (altWordList 0 2 n) * d0A = tA (altWordList 2 0 n) := by
    rw [d0A_mul_tA_mul_d0A, altWordList_map]
    rfl
  calc jA * x * tA (altWordList 0 2 n) * y * jA
      = jA * d0A * x * tA (altWordList 0 2 n) * y * (d0A * jA) := by
        rw [jA_mul_d0A, d0A_mul_jA]
    _ = jA * x * (d0A * tA (altWordList 0 2 n) * d0A) * y * jA := by
        simp only [mul_assoc]
        rw [← mul_assoc d0A x, hx, ← mul_assoc y d0A, ← hy]
        simp only [mul_assoc]
    _ = _ := by rw [hc]

/-- On a spine word, the sandwich by `J` turns the word into `σ_n`. -/
theorem jA_sandwich_treeA {x y : GA} (hx : d0A * x = x * d0A) (hy : d0A * y = y * d0A)
    {w : List (Fin 4)} (hw : ∀ a ∈ reduceWord w, a = 0 ∨ a = 1) :
    jA * x * treeA w * y * jA = jA * x * sigA (reduceWord w).length * y * jA := by
  have hsym := jA_sandwich_swap hx hy (reduceWord w).length
  have hsig : jA * x * sigA (reduceWord w).length * y * jA =
      (1 / 2 : ℝ) • (jA * x * tA (altWordList 0 2 (reduceWord w).length) * y * jA +
        jA * x * tA (altWordList 2 0 (reduceWord w).length) * y * jA) := by
    simp only [sigA, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  rw [hsig, ← hsym, ← two_smul ℝ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
    treeA, ← tA_reduceWord, reduceWord_map_injective kap_injective]
  rcases eq_alt_of_reduced01 _ (reduceWord_reduced w) hw with e | e
  · rw [e, altWordList_map, altWordList_length]
    rfl
  · rw [e, altWordList_map, altWordList_length, hsym]
    rfl

end TreeBridge

/-! ## Section 11: the counting identity of `lem:rule` -/

section Counting

open Paley.FreeProb.Row5SineDiagonalization Paley.FreeProb.AmalgamatedCentering

/-- The conference subgroup `N`: trivial mask and permutation. -/
def stabN : Subgroup RNF where
  carrier := {x | x.val.mask = 0 ∧ x.val.perm = 1}
  mul_mem' {x y} hx hy := by
    refine ⟨?_, ?_⟩
    · change xorFin4 x.val.mask (actMask x.val.perm y.val.mask) = 0
      rw [hx.1, hx.2, hy.1, actMask_one]
      rfl
    · change x.val.perm * y.val.perm = 1
      rw [hx.2, hy.2, one_mul]
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' {x} hx := by
    refine ⟨?_, ?_⟩
    · change actMask x.val.perm⁻¹ x.val.mask = 0
      rw [hx.1, hx.2, inv_one, actMask_one]
    · change x.val.perm⁻¹ = 1
      rw [hx.2, inv_one]

theorem tW_mem_stabN (w : List (Fin 4)) : tW w ∈ stabN := ⟨rfl, rfl⟩

theorem suppN_tA (w : List (Fin 4)) : SuppS stabN (tA w) := SuppS.sg (tW_mem_stabN w)

theorem suppN_evalLin_treeA (L : List (ℝ × List (Fin 4))) : SuppS stabN (evalLin treeA L) := by
  induction L with
  | nil => exact SuppS.zero _
  | cons t L ih =>
    rw [evalLin_cons]
    exact (SuppS.smul (suppN_tA _) _).add ih

theorem fF_mem_stabH_iff (m : Fin 4) (π : Equiv.Perm (Fin 3)) :
    fF m π ∈ stabH ↔ (π = 1 ∨ π = permJ) ∧ (m = 0 ∨ m = 2) := by
  rw [mem_stabH, InStab]
  change (π = 1 ∨ π = permJ) ∧ (m = 0 ∨ m = 2) ∧ (∀ a ∈ ([] : List (Fin 4)), a = 0 ∨ a = 2) ↔ _
  simp

theorem mem_stabH_mul_fF {g : RNF} (hg : g ∈ stabN) (m : Fin 4) (π : Equiv.Perm (Fin 3))
    (h : g * fF m π ∈ stabH) : fF m π ∈ stabH := by
  rw [fF_mem_stabH_iff]
  have hv : (g * fF m π).val = ⟨g.val.confWord, m, π⟩ := by
    change detNormalFormMul g.val ⟨[], m, π⟩ = _
    simp only [detNormalFormMul, List.map_nil, List.append_nil, hg.1, hg.2, actMask_one,
      xorFin4_zero_left, one_mul, reduceWord_eq_of_reduced g.property]
  have h' := h
  rw [mem_stabH, InStab, hv] at h'
  exact ⟨h'.1, h'.2.1⟩

theorem projH_projN_mul_fF (Z : GA) {m : Fin 4} {π : Equiv.Perm (Fin 3)}
    (hf : fF m π ∉ stabH) : projS stabH (projS stabN Z * sg (fF m π)) = 0 := by
  induction Z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, add_zero]
  | single g r =>
    rw [projS_single]
    split_ifs with hg
    · have hn : g * fF m π ∉ stabH := fun h => hf (mem_stabH_mul_fF hg m π h)
      rw [sg, MonoidAlgebra.single_mul_single, projS_single]
      simp [hn]
    · simp

theorem sg_fF_mul_sigA_of_mem {m : Fin 4} {π : Equiv.Perm (Fin 3)} (hf : fF m π ∈ stabH)
    (k : ℕ) : sg (fF m π) * sigA k = sigA k * sg (fF m π) := by
  rw [fF_mem_stabH_iff] at hf
  obtain ⟨hπ, hm⟩ := hf
  have hsplit : sg (fF m π) = sg (fF m 1) * sg (fF 0 π) := by
    rw [sg_mul_sg, fF_mul_fF, actMask_one, xorFin4_zero_right, one_mul]
  have hm' : sg (fF m 1) * sigA k = sigA k * sg (fF m 1) := by
    rcases hm with rfl | rfl
    · rw [show fF 0 1 = 1 from rfl, sg_one, one_mul, mul_one]
    · exact d0A_mul_sigA k
  have hπ' : sg (fF 0 π) * sigA k = sigA k * sg (fF 0 π) := by
    rcases hπ with rfl | rfl
    · rw [show fF 0 1 = 1 from rfl, sg_one, one_mul, mul_one]
    · exact rjA_mul_sigA k
  rw [hsplit, mul_assoc, hπ', ← mul_assoc, hm', mul_assoc]

theorem jA_expand : jA = (1 / 4 : ℝ) • (sg (fF 0 1) + sg (fF 2 1) - sg (fF 0 permJ) -
    sg (fF 2 permJ)) := by
  have h1 : d0A * rjA = sg (fF 2 permJ) := by rw [d0A, rjA, sg_mul_sg, fF_mul_fF]; rfl
  simp only [jA, qA, jrA, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, h1]
  rw [show sg (fF 0 1) = 1 from rfl, d0A, rjA]
  module

theorem sum_perm_ite_stab {M : Type*} [AddCommMonoid M] (P : Prop) [Decidable P]
    (f : Equiv.Perm (Fin 3) → M) :
    ∑ π : Equiv.Perm (Fin 3), (if (π = 1 ∨ π = permJ) ∧ P then f π else 0) =
      if P then f 1 + f permJ else 0 := by
  split_ifs with hP
  · simp only [and_iff_left hP]
    rw [← Finset.sum_filter, show (Finset.univ.filter fun π : Equiv.Perm (Fin 3) =>
      π = 1 ∨ π = permJ) = {1, permJ} by decide, Finset.sum_pair (by decide)]
  · simp [hP]

/-- The finite part of the sign idempotent inside the stabilizer is `J / 6`. -/
theorem sum_eSgn_stab : ∑ q : Fin 4 × Equiv.Perm (Fin 3),
    (if (q.2 = 1 ∨ q.2 = permJ) ∧ (q.1 = 0 ∨ q.1 = 2) then
      (sgnR q.2 / 24) • sg (fF q.1 q.2) else 0) = (1 / 6 : ℝ) • jA := by
  rw [Fintype.sum_prod_type]
  simp only [sum_perm_ite_stab (M := GA)]
  rw [Fin.sum_univ_four, jA_expand]
  simp only [sgnR_one, sgnR_permJ]
  norm_num
  module

/-- `T_j(s)` in the group algebra: `J σ_j`. -/
def chA (k : ℕ) : GA := jA * sigA k

/-- The tail `P T_{j₁}(s) P ⋯ P T_{j_k}(s)` in the group algebra, closed by the unit `J`. -/
def tailA : List ℕ → GA
  | [] => jA
  | j :: r => eSgn * chA j * tailA r

/-- The image of the deterministic word `T_{j₀}(s) P T_{j₁}(s) ⋯ P T_{j_k}(s)`. -/
def wordA (w : DetWord) : GA := chA w.1 * tailA w.2

/-- The product of the twirls `Tw(σ_{j₁}) ⋯ Tw(σ_{j_k})`. -/
def twP : List ℕ → GA
  | [] => 1
  | j :: r => twirl (sigA j) * twP r

/-- The chain `e σ_{j₁} e ⋯ σ_{j_k} e`. -/
def mA : List ℕ → GA
  | [] => eSgn
  | j :: r => eSgn * sigA j * mA r

theorem commF_twP : ∀ l : List ℕ, CommF (twP l)
  | [] => commF_one
  | j :: r => (commF_twirl (sigA j)).mul (commF_twP r)

/-- **Twirl chain**: `e σ_{j₁} e ⋯ σ_{j_k} e = Tw(σ_{j₁}) ⋯ Tw(σ_{j_k}) e`. -/
theorem mA_eq : ∀ l : List ℕ, mA l = twP l * eSgn
  | [] => by rw [mA, twP, one_mul]
  | j :: r => by
    rw [mA, mA_eq r, twP, ← mul_assoc, mul_assoc eSgn (sigA j) (twP r), eSgn_mul_mul_eSgn,
      twirl_mul_of_commF _ (commF_twP r)]

theorem tailA_append_last (mid : List ℕ) (last : ℕ) :
    tailA (mid ++ [last]) = mA mid * sigA last * jA := by
  induction mid with
  | nil => rw [List.nil_append, tailA, tailA, chA, mA, ← mul_assoc eSgn jA, eSgn_mul_jA]
  | cons j r ih =>
    rw [List.cons_append, tailA, ih, chA, mA, ← mul_assoc eSgn jA, eSgn_mul_jA]
    simp only [mul_assoc]

theorem evalLin_treeA_map_concat (c : ℝ) (w : List (Fin 4)) (M : List (ℝ × List (Fin 4))) :
    evalLin treeA (M.map fun u => (c * u.1, w ++ u.2)) = (c • treeA w) * evalLin treeA M := by
  induction M with
  | nil => simp
  | cons u M ih =>
    rw [List.map_cons, evalLin_cons, evalLin_cons, ih, treeA_append]
    simp only [mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm u.1 c]

theorem evalLin_treeA_wordsMul (L M : List (ℝ × List (Fin 4))) :
    evalLin treeA (wordsMul L M) = evalLin treeA L * evalLin treeA M := by
  induction L with
  | nil => simp [wordsMul]
  | cons t L ih =>
    unfold wordsMul at ih ⊢
    rw [List.flatMap_cons, evalLin_append, evalLin_treeA_map_concat, ih, evalLin_cons, add_mul]

theorem twP_eq : ∀ l : List ℕ, twP l = evalLin treeA (pairAvgProdWords l)
  | [] => by simp [twP, pairAvgProdWords, treeA_nil]
  | j :: r => by rw [twP, twP_eq r, pairAvgProdWords, evalLin_treeA_wordsMul, twirl_sigA]

theorem suppH_d0A : SuppS stabH d0A :=
  SuppS.sg ((fF_mem_stabH_iff 2 1).mpr ⟨Or.inl rfl, Or.inr rfl⟩)

theorem suppH_rjA : SuppS stabH rjA :=
  SuppS.sg ((fF_mem_stabH_iff 0 permJ).mpr ⟨Or.inr rfl, Or.inl rfl⟩)

theorem suppH_jA : SuppS stabH jA := by
  rw [jA, qA, jrA]
  exact ((SuppS.one _).add suppH_d0A).smul _ |>.mul (((SuppS.one _).sub suppH_rjA).smul _)

theorem tW_alt_mem_stabH (k : ℕ) {a b : Fin 4} (ha : a = 0 ∨ a = 2) (hb : b = 0 ∨ b = 2) :
    tW (altWordList a b k) ∈ stabH := by
  refine ⟨Or.inl rfl, Or.inl rfl, fun x hx => ?_⟩
  rcases mem_altWordList (mem_of_mem_reduceWord hx) with rfl | rfl
  · exact ha
  · exact hb

theorem suppH_sigA (k : ℕ) : SuppS stabH (sigA k) := by
  rw [sigA]
  exact ((SuppS.sg (tW_alt_mem_stabH k (Or.inl rfl) (Or.inr rfl))).add
    (SuppS.sg (tW_alt_mem_stabH k (Or.inr rfl) (Or.inl rfl)))).smul _

theorem suppN_conj_sigA (q : Fin 4 × Equiv.Perm (Fin 3)) (k : ℕ) :
    SuppS stabN (sg (fF q.1 q.2) * sigA k * sg (fF q.1 q.2)⁻¹) := by
  rw [sg_mul_sigA_mul_inv, altPair]
  exact ((suppN_tA _).add (suppN_tA _)).smul _

/-- **Projection of `Y e σ_k`** for `Y` in the conference algebra: only the four elements of the
finite part inside the stabilizer survive, and they assemble to `J / 6`. -/
theorem projH_mul_eSgn_mul_sigA {Y : GA} (hY : SuppS stabN Y) (k : ℕ) :
    projS stabH (Y * eSgn * sigA k) = projS stabH Y * sigA k * ((1 / 6 : ℝ) • jA) := by
  have key : ∀ q : Fin 4 × Equiv.Perm (Fin 3),
      projS stabH (Y * sg (fF q.1 q.2) * sigA k) =
        if (q.2 = 1 ∨ q.2 = permJ) ∧ (q.1 = 0 ∨ q.1 = 2) then
          projS stabH Y * sigA k * sg (fF q.1 q.2) else 0 := by
    intro q
    have e1 : Y * sg (fF q.1 q.2) * sigA k =
        (Y * (sg (fF q.1 q.2) * sigA k * sg (fF q.1 q.2)⁻¹)) * sg (fF q.1 q.2) := by
      simp only [mul_assoc, sg_inv_mul_sg, mul_one]
    have hZ : SuppS stabN (Y * (sg (fF q.1 q.2) * sigA k * sg (fF q.1 q.2)⁻¹)) :=
      hY.mul (suppN_conj_sigA q k)
    split_ifs with hq
    · have hf : fF q.1 q.2 ∈ stabH := (fF_mem_stabH_iff _ _).mpr hq
      rw [mul_assoc Y, sg_fF_mul_sigA_of_mem hf, ← mul_assoc, sg, projS_single_mul_right _ hf,
        ← sg, projS_mul_right (suppH_sigA k)]
    · have hf : fF q.1 q.2 ∉ stabH := fun h => hq ((fF_mem_stabH_iff _ _).mp h)
      rw [e1, ← hZ]
      exact projH_projN_mul_fF _ hf
  calc projS stabH (Y * eSgn * sigA k)
      = ∑ q : Fin 4 × Equiv.Perm (Fin 3),
          (sgnR q.2 / 24) • projS stabH (Y * sg (fF q.1 q.2) * sigA k) := by
        rw [eSgn, Finset.mul_sum, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [mul_smul_comm, smul_mul_assoc, map_smul]
    _ = ∑ q : Fin 4 × Equiv.Perm (Fin 3), projS stabH Y * sigA k *
          (if (q.2 = 1 ∨ q.2 = permJ) ∧ (q.1 = 0 ∨ q.1 = 2) then
            (sgnR q.2 / 24) • sg (fF q.1 q.2) else 0) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [key]
        split_ifs
        · rw [mul_smul_comm]
        · rw [smul_zero, mul_zero]
    _ = _ := by rw [← Finset.mul_sum, sum_eSgn_stab]

theorem wordA_append_last (j₀ : ℕ) (mid : List ℕ) (last : ℕ) :
    wordA (j₀, mid ++ [last]) = jA * sigA j₀ * (twP mid * eSgn * sigA last) * jA := by
  rw [wordA, tailA_append_last, mA_eq, chA]
  simp only [mul_assoc]

theorem projH_wordA_append_last (j₀ : ℕ) (mid : List ℕ) (last : ℕ) :
    projS stabH (wordA (j₀, mid ++ [last])) =
      (1 / 6 : ℝ) • (jA * sigA j₀ * projS stabH (twP mid) * sigA last * jA) := by
  have hY : SuppS stabN (twP mid) := by rw [twP_eq]; exact suppN_evalLin_treeA _
  rw [wordA_append_last, projS_mul_right suppH_jA, projS_mul_left (suppH_jA.mul (suppH_sigA j₀)),
    projH_mul_eSgn_mul_sigA hY]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, jA_mul_self]

theorem linear_evalLin {α : Type*} (f : GA →ₗ[ℝ] GA) (g : α → GA) (L : List (ℝ × α)) :
    f (evalLin g L) = evalLin (fun a => f (g a)) L := by
  induction L with
  | nil => simp
  | cons t L ih => rw [evalLin_cons, evalLin_cons, map_add, map_smul, ih]

open Classical in
theorem projH_treeA (w : List (Fin 4)) :
    projS stabH (treeA w) = if ∀ a ∈ reduceWord w, a = 0 ∨ a = 1 then treeA w else 0 := by
  rw [treeA, tA, projS_sg]
  exact if_congr (tW_kap_mem_stabH_iff w) rfl rfl

theorem smul_evalLin {α : Type*} (c : ℝ) (f : α → GA) (L : List (ℝ × α)) :
    c • evalLin f L = evalLin (fun a => c • f a) L := by
  induction L with
  | nil => simp
  | cons t L ih => rw [evalLin_cons, evalLin_cons, smul_add, ih, smul_comm]

theorem sigA_comm (a b : ℕ) : sigA a * sigA b = sigA b * sigA a := by
  rw [sigA_eq_evalChebT a, sigA_eq_evalChebT b, evalChebT_comm]

theorem sigA_mul_sigA (a b : ℕ) : sigA a * sigA b = evalLin sigA (chebBaseMul a b) := by
  have h := evalChebT_mul (sigA 1) a b
  rw [← sigA_eq_evalChebT, ← sigA_eq_evalChebT] at h
  rw [h]
  exact evalLin_congr fun t _ => (sigA_eq_evalChebT t.2).symm

/-- The deterministic rule, evaluated on the spine: `E_s(T_{j₀} P ⋯ P T_{j_k})` with the
bimodular factors `T_{j₀} T_{j_k}` pulled out. -/
theorem evalLin_sigA_bind (j₀ last : ℕ) (M : List (ℝ × ℕ)) :
    evalLin sigA (bindCombo (chebBaseMul j₀ last) fun a => bindCombo M fun b => chebBaseMul a b) =
      sigA j₀ * sigA last * evalLin sigA M := by
  rw [evalLin_bindCombo]
  have hstep : ∀ a ∈ chebBaseMul j₀ last,
      evalLin sigA (bindCombo M fun b => chebBaseMul a.2 b) = sigA a.2 * evalLin sigA M :=
    fun a _ => by
      rw [evalLin_bindCombo, evalLin_mul_left]
      exact evalLin_congr fun b _ => (sigA_mul_sigA a.2 b.2).symm
  rw [evalLin_congr (g := fun a => sigA a * evalLin sigA M) hstep, ← evalLin_mul_right,
    ← sigA_mul_sigA]

theorem jA_sandwich_sigA (a b c : ℕ) :
    jA * sigA a * sigA b * sigA c * jA = jA * (sigA a * sigA c * sigA b) := by
  have hc : ∀ k, sigA k * jA = jA * sigA k := fun k => (jA_mul_sigA k).symm
  calc jA * sigA a * sigA b * sigA c * jA = jA * sigA a * sigA b * (sigA c * jA) := by
        rw [mul_assoc]
    _ = jA * sigA a * (sigA b * jA) * sigA c := by rw [hc]; simp only [mul_assoc]
    _ = jA * (sigA a * jA) * sigA b * sigA c := by rw [hc]; simp only [mul_assoc]
    _ = jA * sigA a * sigA b * sigA c := by rw [hc, ← mul_assoc jA jA, jA_mul_self]
    _ = jA * (sigA a * sigA c * sigA b) := by
        rw [mul_assoc (jA * sigA a), sigA_comm b c]
        simp only [mul_assoc]

/-- The spine test of a tree string. -/
def spineTest (w : List (Fin 4)) : ℝ := if ∀ a ∈ reduceWord w, a = 0 ∨ a = 1 then 1 else 0

theorem evalLin_sigA_detInnerExp (mid : List ℕ) :
    evalLin sigA (detInnerExp mid) = evalLin (fun w => ((1 / 6 : ℝ) * spineTest w) •
      sigA (reduceWord w).length) (pairAvgProdWords mid) := by
  rw [detInnerExp]
  generalize pairAvgProdWords mid = L
  induction L with
  | nil => rfl
  | cons t L ih =>
    rw [List.map_cons, evalLin_cons, evalLin_cons, ih, spineCoeff_rightMulList,
      rightMulList_root_val, smul_smul, spineTest]
    congr 2
    ring

/-- **The counting identity of `lem:rule`** in the group algebra of the normal forms: the
projection onto the pair stabilizer `⟨U, d₀, R_j⟩` of the image of every deterministic word
`T_{j₀}(s) P T_{j₁}(s) ⋯ P T_{j_k}(s)` is the image of the tree-model rule
`E_s w = detExpOfInner detInnerExp w`. The proof: the sign projection is the sign idempotent
`e` of `K₄ ⋊ S₃ ≅ S₄`, the twirl turns `e σ_{j₁} e ⋯ e` into `pairAvg(T_{j₁}) ⋯ e`, the four
stabilizer elements of `e` give `J / 6`, and a spine word sandwiched by `J` is `T_n(s)`. -/
theorem projH_wordA (w : DetWord) :
    projS stabH (wordA w) = evalLin chA (detExpOfInner detInnerExp w) := by
  obtain ⟨j₀, l⟩ := w
  cases hs : splitInitLast l with
  | none =>
    have hl : l = [] := (splitInitLast_none_iff l).mp hs
    subst hl
    have hw : wordA (j₀, []) = chA j₀ := by
      rw [wordA, tailA, chA, mul_assoc, ← jA_mul_sigA, ← mul_assoc, jA_mul_self]
    have hsupp : SuppS stabH (chA j₀) := suppH_jA.mul (suppH_sigA j₀)
    rw [hw, hsupp, detExpOfInner, hs]
    simp
  | some p =>
    obtain ⟨mid, last⟩ := p
    have hl : l = mid ++ [last] := splitInitLast_some l mid last hs
    rw [detExpOfInner, hs]
    dsimp only
    subst hl
    have hchA : chA = fun k => jA * sigA k := rfl
    rw [projH_wordA_append_last, hchA, ← evalLin_mul_left, evalLin_sigA_bind,
      evalLin_sigA_detInnerExp, twP_eq, linear_evalLin]
    simp only [projH_treeA]
    have hd0 : ∀ k, d0A * sigA k = sigA k * d0A := d0A_mul_sigA
    rw [evalLin_mul_left, evalLin_mul_left, evalLin_mul_right, evalLin_mul_right, smul_evalLin,
      evalLin_mul_left]
    refine evalLin_congr fun t _ => ?_
    by_cases hc : ∀ a ∈ reduceWord t.2, a = 0 ∨ a = 1
    · rw [ite_eq_left hc, jA_sandwich_treeA (hd0 j₀) (hd0 last) hc, spineTest, ite_eq_left hc,
        mul_one,
        mul_smul_comm, mul_smul_comm, jA_sandwich_sigA]
    · rw [ite_eq_right hc, spineTest, ite_eq_right hc]
      simp

end Counting

/-! ## Section 12: realization of the group algebra on the full torus -/

section Realize

open Paley.FreeProb.AmalgamatedCentering

/-- The deterministic letters of an open path, in order. -/
def detPart (w : OpenPath) : List DetLetter :=
  w.filterMap fun s => match s with
    | .det l => some l
    | _ => none

theorem detPart_append (u v : OpenPath) : detPart (u ++ v) = detPart u ++ detPart v :=
  List.filterMap_append

theorem detPart_det_cons (l : DetLetter) (w : OpenPath) :
    detPart (.det l :: w) = l :: detPart w := rfl

theorem eq_map_detPart : ∀ {w : OpenPath}, IsDetPath w → w = (detPart w).map OpenLetter.det
  | [], _ => rfl
  | s :: w, hw => by
    obtain ⟨l, rfl⟩ := hw s List.mem_cons_self
    rw [detPart_det_cons, List.map_cons,
      ← eq_map_detPart (fun x hx => hw x (List.mem_cons_of_mem _ hx))]

theorem length_detPart {w : OpenPath} (hw : IsDetPath w) : (detPart w).length = w.length := by
  conv_rhs => rw [eq_map_detPart hw]
  rw [List.length_map]

/-- The image of an open-path combination in the group algebra of normal forms. -/
def algC (L : OpenCombo) : GA := evalLin (fun w => sg (nfG (detPart w))) L

theorem algC_nil : algC [] = 0 := rfl

theorem algC_cons (t : ℝ × OpenPath) (L : OpenCombo) :
    algC (t :: L) = t.1 • sg (nfG (detPart t.2)) + algC L := rfl

theorem algC_append (L M : OpenCombo) : algC (L ++ M) = algC L + algC M := evalLin_append _ L M

theorem algC_scaleCombo (r : ℝ) (L : OpenCombo) : algC (scaleCombo r L) = r • algC L :=
  evalLin_scaleCombo _ r L

theorem algC_map_concat (c : ℝ) (w : OpenPath) (M : OpenCombo) :
    algC (M.map fun u => (c * u.1, w ++ u.2)) = (c • sg (nfG (detPart w))) * algC M := by
  induction M with
  | nil => simp [algC]
  | cons u M ih =>
    rw [List.map_cons, algC_cons, algC_cons, ih, detPart_append, nfG_append, ← sg_mul_sg]
    simp only [mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm u.1 c]

theorem algC_comboMul (L M : OpenCombo) : algC (comboMul L M) = algC L * algC M := by
  induction L with
  | nil => simp [comboMul, algC]
  | cons t L ih =>
    unfold comboMul at ih ⊢
    rw [List.flatMap_cons, algC_append, algC_map_concat, ih, algC_cons, add_mul]

theorem algC_flatMap {α : Type*} (l : List α) (f : α → OpenCombo) :
    algC (l.flatMap f) = (l.map fun a => algC (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, algC_append, ih, List.map_cons, List.sum_cons]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

variable (K) in
/-- **Realization** of the group algebra on `Kˣ`: `∑ c_g g ↦ ∑ c_g T_{w_g} m_g R_{π_g}`. -/
def realize (x : GA) : Matrix Kˣ Kˣ ℝ := x.coeff.sum fun g c => c • nfMat K g.val

theorem realize_add (x y : GA) : realize K (x + y) = realize K x + realize K y := by
  unfold realize
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> simp [add_smul]

theorem realize_smul (r : ℝ) (x : GA) : realize K (r • x) = r • realize K x := by
  unfold realize
  rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index']
  · simp only [Finsupp.smul_sum, smul_smul, smul_eq_mul]
  · intro i
    exact zero_smul ℝ _

theorem realize_sg (g : RNF) : realize K (sg g) = nfMat K g.val := by
  unfold realize sg
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · exact one_smul ℝ _
  · exact zero_smul ℝ _

theorem realize_zero : realize K (0 : GA) = 0 := by
  unfold realize
  simp

theorem realize_algC (L : OpenCombo) :
    realize K (algC L) = evalLin (fun w => nfMat K (detNormalForm (detPart w))) L := by
  induction L with
  | nil => rw [algC_nil, realize_zero]; rfl
  | cons t L ih =>
    rw [algC_cons, realize_add, realize_smul, realize_sg, ih, evalLin_cons]
    rfl

variable (hq : Fintype.card K % 4 = 1)
include hq

/-- **A deterministic combination is near the realization of its image.** -/
theorem near_evalCombo_realize {L : OpenCombo} {Lc : ℕ}
    (hL : ∀ t ∈ L, IsDetPath t.2 ∧ t.2.length ≤ Lc) :
    Near (evalCombo K hq L) (realize K (algC L)) (22 * Lc ^ 2 * l1Weight L) := by
  induction L with
  | nil => simpa [evalCombo, realize_algC] using (Near.of_eq (ι := Kˣ) rfl)
  | cons t L ih =>
    obtain ⟨ht, htl⟩ := hL t List.mem_cons_self
    have ih' := ih fun u hu => hL u (List.mem_cons_of_mem _ hu)
    have h1 : Near (evalOpenPath K hq t.2) (nfMat K (detNormalForm (detPart t.2)))
        (22 * Lc ^ 2) := by
      have h := near_evalDetPath_nfMat hq (detPart t.2)
      rw [← eq_map_detPart ht, length_detPart ht] at h
      refine h.mono ?_
      have : (t.2.length : ℝ) ≤ Lc := by exact_mod_cast htl
      have h0 : (0 : ℝ) ≤ t.2.length := Nat.cast_nonneg _
      nlinarith
    rw [evalCombo_cons, realize_algC, evalLin_cons, ← realize_algC, l1Weight_cons]
    refine ((h1.smul t.1).add ih').mono (le_of_eq ?_)
    ring

open Classical in
/-- The retained part of a deterministic combination: paths whose normal form lies in the pair
stabilizer. -/
def retC (L : OpenCombo) : OpenCombo := L.filter fun t => decide (nfG (detPart t.2) ∈ stabH)

open Classical in
/-- The non-retained part: paths whose normal form leaves the pair stabilizer. -/
def nonretC (L : OpenCombo) : OpenCombo := L.filter fun t => decide (nfG (detPart t.2) ∉ stabH)

omit hq in
theorem retC_cons_of_mem {t : ℝ × OpenPath} (L : OpenCombo) (h : nfG (detPart t.2) ∈ stabH) :
    retC (t :: L) = t :: retC L := by
  classical
  simp [retC, h]

omit hq in
theorem retC_cons_of_not_mem {t : ℝ × OpenPath} (L : OpenCombo)
    (h : nfG (detPart t.2) ∉ stabH) : retC (t :: L) = retC L := by
  classical
  simp [retC, h]

omit hq in
theorem nonretC_cons_of_mem {t : ℝ × OpenPath} (L : OpenCombo) (h : nfG (detPart t.2) ∈ stabH) :
    nonretC (t :: L) = nonretC L := by
  classical
  simp [nonretC, h]

omit hq in
theorem nonretC_cons_of_not_mem {t : ℝ × OpenPath} (L : OpenCombo)
    (h : nfG (detPart t.2) ∉ stabH) : nonretC (t :: L) = t :: nonretC L := by
  classical
  simp [nonretC, h]

omit hq in
theorem projH_algC (L : OpenCombo) : projS stabH (algC L) = algC (retC L) := by
  classical
  induction L with
  | nil => simp [algC, retC]
  | cons t L ih =>
    rw [algC_cons, map_add, map_smul, projS_sg, ih]
    by_cases h : nfG (detPart t.2) ∈ stabH
    · rw [retC_cons_of_mem L h, algC_cons, ite_eq_left h]
    · rw [retC_cons_of_not_mem L h, ite_eq_right h, smul_zero, zero_add]

omit hq in
theorem algC_eq_retC_add_nonretC (L : OpenCombo) : algC L = algC (retC L) + algC (nonretC L) := by
  induction L with
  | nil => simp [algC, retC, nonretC]
  | cons t L ih =>
    by_cases h : nfG (detPart t.2) ∈ stabH
    · rw [retC_cons_of_mem L h, nonretC_cons_of_mem L h, algC_cons, algC_cons, ih]
      abel
    · rw [retC_cons_of_not_mem L h, nonretC_cons_of_not_mem L h, algC_cons, algC_cons, ih]
      abel

omit hq in
theorem mem_nonretC {L : OpenCombo} {t : ℝ × OpenPath} (ht : t ∈ nonretC L) :
    t ∈ L ∧ nfG (detPart t.2) ∉ stabH := by
  classical
  rw [nonretC, List.mem_filter] at ht
  exact ⟨ht.1, by simpa using ht.2⟩

omit hq in
theorem l1Weight_nonretC_le (L : OpenCombo) : l1Weight (nonretC L) ≤ l1Weight L := by
  induction L with
  | nil => simp [nonretC]
  | cons t L ih =>
    by_cases h : nfG (detPart t.2) ∈ stabH
    · rw [nonretC_cons_of_mem L h, l1Weight_cons]
      linarith [abs_nonneg t.1]
    · rw [nonretC_cons_of_not_mem L h, l1Weight_cons, l1Weight_cons]
      linarith

/-- **The centered deterministic letter is near its non-retained paths.** If `L` realizes a
deterministic element and `L'` realizes its stabilizer projection, then `evalCombo L -
evalCombo L'` is near `evalCombo (nonretC L)`. -/
theorem near_sub_nonretC {L L' : OpenCombo} {Lc Lc' : ℕ}
    (hL : ∀ t ∈ L, IsDetPath t.2 ∧ t.2.length ≤ Lc)
    (hL' : ∀ t ∈ L', IsDetPath t.2 ∧ t.2.length ≤ Lc')
    (hproj : algC L' = projS stabH (algC L)) :
    Near (evalCombo K hq L - evalCombo K hq L') (evalCombo K hq (nonretC L))
      (22 * Lc ^ 2 * l1Weight L + 22 * Lc' ^ 2 * l1Weight L' + 22 * Lc ^ 2 * l1Weight L) := by
  have h1 := near_evalCombo_realize hq hL
  have h2 := near_evalCombo_realize hq hL'
  have hN : ∀ t ∈ nonretC L, IsDetPath t.2 ∧ t.2.length ≤ Lc := fun t ht =>
    hL t (mem_nonretC ht).1
  have h3 := (near_evalCombo_realize hq hN).symm
  have hsplit : realize K (algC L) - realize K (algC L') = realize K (algC (nonretC L)) := by
    rw [hproj, projH_algC, algC_eq_retC_add_nonretC L, realize_add]
    abel
  refine (((h1.sub h2).trans_eq hsplit).trans h3).mono ?_
  have hw := l1Weight_nonretC_le L
  have hc : (0 : ℝ) ≤ 22 * Lc ^ 2 := by positivity
  nlinarith

end Realize

/-! ## Section 13: lifts of the sine corner with their group-algebra images -/

section ALift

open Paley.FreeProb.AmalgamatedCentering

theorem isDetPath_append' : ∀ u v : OpenPath, IsDetPath u → IsDetPath v → IsDetPath (u ++ v) :=
  fun _ _ => isDetPath_append

theorem nfG_mask_true_false : nfG [.mask true false] = fF 2 1 := rfl

theorem nfG_mask_false_true : nfG [.mask false true] = fF 1 1 := rfl

theorem nfG_mask_true_true : nfG [.mask true true] = fF 3 1 := rfl

theorem nfG_perm (π : Equiv.Perm (Fin 3)) : nfG [.perm π] = fF 0 π := by
  apply Subtype.ext
  change detNormalFormMul ⟨[], 0, π⟩ detNormalFormOne = ⟨[], 0, π⟩
  simp only [detNormalFormMul, detNormalFormOne, List.map_nil, List.append_nil, mul_one,
    actMask_zero', xorFin4_zero_left]
  rfl

theorem nfG_confStep : nfG [.confStep] = tW [0] := rfl

theorem algC_qPlusCombo : algC qPlusCombo = qA := by
  simp only [qPlusCombo, algC_cons, algC_nil, add_zero]
  rw [show detPart [] = [] from rfl, nfG_nil, sg_one,
    show detPart [OpenLetter.det (.mask true false)] = [.mask true false] from rfl,
    nfG_mask_true_false, qA, d0A, smul_add]

theorem algC_sineCombo : algC sineCombo = jrA := by
  simp only [sineCombo, algC_cons, algC_nil, add_zero]
  rw [show detPart [] = [] from rfl, nfG_nil, sg_one,
    show detPart [OpenLetter.det (.perm (Equiv.swap 0 1))] = [.perm permJ] from rfl,
    nfG_perm, jrA, rjA, smul_sub, neg_smul, sub_eq_add_neg]

theorem algC_confCombo : algC confCombo = tA [0] := by
  simp only [confCombo, algC_cons, algC_nil, add_zero, one_smul]
  rfl

theorem algC_compressCombo (L : OpenCombo) : algC (compressCombo L) = qA * algC L * qA := by
  rw [compressCombo, algC_comboMul, algC_comboMul, algC_qPlusCombo]

theorem jA_mul_qA : jA * qA = jA := by
  rw [jA, mul_assoc, ← qA_mul_jrA, ← mul_assoc, qA_mul_self]

theorem qA_mul_jA : qA * jA = jA := by
  rw [jA, ← mul_assoc, qA_mul_self]

theorem qA_mul_eSgn : qA * eSgn = eSgn := by
  simp only [qA, smul_mul_assoc, add_mul, one_mul, d0A_mul_eSgn]
  module

theorem eSgn_mul_qA : eSgn * qA = eSgn := by
  simp only [qA, mul_smul_comm, mul_add, mul_one, eSgn_mul_d0A]
  module

theorem chA_zero : chA 0 = jA := by rw [chA, sigA_zero, mul_one]

theorem chA_one_eq : jA * (qA * tA [0] * qA) = chA 1 := by
  have h02 : tA [0] * d0A = d0A * tA [2] := by
    rw [tA, tA, d0A, sg_mul_sg, sg_mul_sg]
    congr 1
  rw [← mul_assoc, ← mul_assoc, jA_mul_qA, chA]
  have hs : sigA 1 = (1 / 2 : ℝ) • (tA [0] + tA [2]) := rfl
  rw [hs, qA, mul_smul_comm, mul_add, mul_one, mul_assoc jA (tA [0]) d0A, h02, ← mul_assoc,
    jA_mul_d0A, mul_smul_comm, mul_add]

/-- The Chebyshev step `2 T₁ T_{k+1} - T_k = T_{k+2}` in the group algebra. -/
theorem chA_add_two (k : ℕ) : (2 : ℝ) • (chA 1 * chA (k + 1)) - chA k = chA (k + 2) := by
  have h : chA 1 * chA (k + 1) = jA * (sigA 1 * sigA (k + 1)) := by
    rw [chA, chA, mul_assoc, ← mul_assoc (sigA 1), ← jA_mul_sigA, mul_assoc, ← mul_assoc jA,
      jA_mul_self]
  rw [h, sigA_succ_rec, chA, chA]
  simp only [mul_add, mul_smul_comm, smul_add, smul_smul]
  norm_num

theorem sum_sg_fF_xor (c : Fin 4) (π : Equiv.Perm (Fin 3)) :
    ∑ m : Fin 4, sg (fF (xorFin4 m c) π) = ∑ m : Fin 4, sg (fF m π) := by
  let e : Fin 4 ≃ Fin 4 := ⟨fun m => xorFin4 m c, fun m => xorFin4 m c,
    fun m => by simp only [xorFin4_assoc, xorFin4_self, xorFin4_zero_right],
    fun m => by simp only [xorFin4_assoc, xorFin4_self, xorFin4_zero_right]⟩
  exact Equiv.sum_comp e (fun m => sg (fF m π))

theorem dP_mul_perm_mul_dP (π : Equiv.Perm (Fin 3)) :
    (∑ m : Fin 4, sg (fF m 1)) * sg (fF 0 π) * (∑ m : Fin 4, sg (fF m 1)) =
      (4 : ℝ) • ∑ m : Fin 4, sg (fF m π) := by
  have h1 : (∑ m : Fin 4, sg (fF m 1)) * sg (fF 0 π) = ∑ m : Fin 4, sg (fF m π) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [sg_mul_sg, fF_mul_fF, actMask_one, xorFin4_zero_right, one_mul]
  rw [h1, Finset.sum_mul]
  simp_rw [Finset.mul_sum, sg_mul_sg, fF_mul_fF, mul_one]
  rw [Finset.sum_comm]
  simp_rw [sum_sg_fF_xor]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

theorem algC_dPlusCombo : algC dPlusCombo = (1 / 4 : ℝ) • ∑ m : Fin 4, sg (fF m 1) := by
  simp only [dPlusCombo, algC_cons, algC_nil, add_zero]
  rw [show detPart [] = [] from rfl, nfG_nil,
    show detPart [OpenLetter.det (.mask true false)] = [.mask true false] from rfl,
    show detPart [OpenLetter.det (.mask false true)] = [.mask false true] from rfl,
    show detPart [OpenLetter.det (.mask true true)] = [.mask true true] from rfl,
    nfG_mask_true_false, nfG_mask_false_true, nfG_mask_true_true, Fin.sum_univ_four,
    show fF 0 1 = 1 from rfl]
  module

/-- The sign projection is the sign idempotent of `K₄ ⋊ S₃`. -/
theorem algC_signCombo : algC signCombo = eSgn := by
  rw [signCombo, algC_flatMap, Finset.sum_map_toList]
  simp only [algC_scaleCombo, algC_comboMul, algC_dPlusCombo]
  have hπ : ∀ π : Equiv.Perm (Fin 3), algC [(1, [OpenLetter.det (.perm π)])] = sg (fF 0 π) := by
    intro π
    simp only [algC_cons, algC_nil, add_zero, one_smul]
    rw [show detPart [OpenLetter.det (.perm π)] = [.perm π] from rfl, nfG_perm]
  simp only [hπ, smul_mul_assoc, mul_smul_comm, smul_smul, dP_mul_perm_mul_dP]
  rw [eSgn, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sgnR]
  congr 1
  ring

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1)

/-- A bounded deterministic lift of a square-chart matrix, together with the image of the lift in
the group algebra. -/
def ALift (M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) (W : ℝ) (Lc : ℕ)
    (x : GA) : Prop :=
  ∃ L : OpenCombo, torusExt M = evalCombo K hq L ∧ ComboBound IsDetPath L W Lc ∧ algC L = x

variable {hq}

theorem ALift.mono {M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ} {W W' : ℝ}
    {Lc Lc' : ℕ} {x : GA} (h : ALift hq M W Lc x) (hW : W ≤ W') (hL : Lc ≤ Lc') :
    ALift hq M W' Lc' x := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, h1, h2.mono hW hL, h3⟩

theorem ALift.congr {M M' : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ} {W : ℝ}
    {Lc : ℕ} {x x' : GA} (h : ALift hq M W Lc x) (hM : M = M') (hx : x = x') :
    ALift hq M' W Lc x' := hM ▸ hx ▸ h

theorem ALift.mul {M N : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ} {W W' : ℝ}
    {Lc Lc' : ℕ} {x y : GA} (hM : ALift hq M W Lc x) (hN : ALift hq N W' Lc' y) :
    ALift hq (M * N) (W * W') (Lc + Lc') (x * y) := by
  obtain ⟨L, h1, h2, h3⟩ := hM
  obtain ⟨L', h1', h2', h3'⟩ := hN
  exact ⟨comboMul L L', by rw [torusExt_mul, h1, h1', evalCombo_comboMul],
    h2.mul isDetPath_append' h2', by rw [algC_comboMul, h3, h3']⟩

theorem ALift.add {M N : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ} {W W' : ℝ}
    {Lc Lc' : ℕ} {x y : GA} (hM : ALift hq M W Lc x) (hN : ALift hq N W' Lc' y) :
    ALift hq (M + N) (W + W') (max Lc Lc') (x + y) := by
  obtain ⟨L, h1, h2, h3⟩ := hM
  obtain ⟨L', h1', h2', h3'⟩ := hN
  exact ⟨L ++ L', by rw [torusExt_add, h1, h1', evalCombo_append], h2.append h2',
    by rw [algC_append, h3, h3']⟩

theorem ALift.smul {M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ} {W : ℝ}
    {Lc : ℕ} {x : GA} (h : ALift hq M W Lc x) (r : ℝ) :
    ALift hq (r • M) (|r| * W) Lc (r • x) := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨scaleCombo r L, by rw [torusExt_smul, h1, evalCombo_scaleCombo], h2.scale r,
    by rw [algC_scaleCombo, h3]⟩

theorem ALift.sub {M N : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ} {W W' : ℝ}
    {Lc Lc' : ℕ} {x y : GA} (hM : ALift hq M W Lc x) (hN : ALift hq N W' Lc' y) :
    ALift hq (M - N) (W + W') (max Lc Lc') (x - y) := by
  have h := hM.add (hN.smul (-1))
  rw [abs_neg, abs_one, one_mul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg,
    ← sub_eq_add_neg] at h
  exact h

theorem aLift_zero : ALift hq 0 0 0 0 :=
  ⟨[], by rw [torusExt_zero]; rfl, ⟨by simp, fun t ht => by simp at ht⟩, rfl⟩

variable (hq)

theorem aLift_sineProj : ALift hq (sineProj K hq) 1 3 jA := by
  refine ⟨compressCombo sineCombo, ?_, comboBound_sineCombo.compress isDetPath_append'
    isDetPath_append', ?_⟩
  · rw [sineProj_eq_torusRestrict hq, torusExt_torusRestrict_evalCombo]
  · rw [algC_compressCombo, algC_sineCombo, mul_assoc, ← qA_mul_jrA, ← mul_assoc, qA_mul_self]
    rfl

theorem aLift_sqChartU : ALift hq (sqChartU K) 1 3 (qA * tA [0] * qA) := by
  refine ⟨compressCombo confCombo, ?_, ?_, ?_⟩
  · rw [sqChartU_eq_torusRestrict_combo hq, torusExt_torusRestrict_evalCombo]
  · refine ComboBound.compress isDetPath_append' isDetPath_append'
      ⟨by norm_num [confCombo, l1Weight], fun t ht => ?_⟩
    simp only [confCombo, List.mem_singleton] at ht
    subst ht
    exact ⟨isDetPath_singleton _, by simp [wordComplexity, OpenLetter.complexity]⟩
  · rw [algC_compressCombo, algC_confCombo]

theorem aLift_sineCornerS : ALift hq (sineCornerS K hq).val 1 6 (chA 1) := by
  rw [sineCornerS_val]
  have h := (aLift_sineProj hq).mul (aLift_sqChartU hq)
  rw [one_mul, show (3 : ℕ) + 3 = 6 from rfl, chA_one_eq] at h
  exact h

theorem aLift_ambientSignProj : ALift hq (ambientSignProj K) 1 5 eSgn := by
  refine ⟨compressCombo signCombo, ?_,
    comboBound_signCombo.compress isDetPath_append' isDetPath_append', ?_⟩
  · rw [ambientSignProj_eq_torusRestrict hq, ← evalCombo_signCombo hq,
      torusExt_torusRestrict_evalCombo]
  · rw [algC_compressCombo, algC_signCombo, qA_mul_eSgn, eSgn_mul_qA]

theorem aLift_evalChebT_pair : ∀ k : ℕ,
    ALift hq (evalChebT (sineCornerS K hq) k).val (3 ^ k) (6 * k + 3) (chA k) ∧
      ALift hq (evalChebT (sineCornerS K hq) (k + 1)).val (3 ^ (k + 1)) (6 * (k + 1) + 3)
        (chA (k + 1))
  | 0 => by
    refine ⟨?_, ?_⟩
    · rw [evalChebT_zero, chA_zero]
      simpa using aLift_sineProj hq
    · rw [evalChebT_one']
      exact (aLift_sineCornerS hq).mono (by norm_num) (by norm_num)
  | k + 1 => by
    obtain ⟨h0, h1⟩ := aLift_evalChebT_pair k
    refine ⟨h1, ?_⟩
    rw [show k + 1 + 1 = k + 2 from rfl, evalChebT_add_two, ← chA_add_two]
    have h := (((aLift_sineCornerS hq).mul h1).smul 2).sub h0
    simp only [SineCorner.val_sub, SineCorner.val_smul, SineCorner.val_mul]
    refine h.mono ?_ (by omega)
    rw [abs_two, pow_succ, pow_succ, pow_succ]
    have : (0 : ℝ) ≤ 3 ^ k := by positivity
    nlinarith

/-- `T_k(s)` lifts with image `J σ_k`. -/
theorem aLift_evalChebT (k : ℕ) :
    ALift hq (evalChebT (sineCornerS K hq) k).val (3 ^ k) (6 * k + 3) (chA k) :=
  (aLift_evalChebT_pair hq k).1

end ALift

/-! ## Section 14: words, the rule `E_s`, and the reduction of `lem:rule` -/

section RuleReduction

open Paley.FreeProb.AmalgamatedCentering

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1)

/-- The complexity budget of a tail `P T_{j₁}(s) ⋯ P T_{j_k}(s)`. -/
def tailLc (l : List ℕ) : ℕ := 3 + 6 * l.sum + 8 * l.length

theorem aLift_evalDetTail (l : List ℕ) :
    ALift hq (evalDetTail (sineCornerS K hq) (sineCornerSignProj K hq) l).val (3 ^ l.sum)
      (tailLc l) (tailA l) := by
  induction l with
  | nil => simpa [evalDetTail, tailLc, tailA] using aLift_sineProj hq
  | cons j r ih =>
    have h := ((aLift_ambientSignProj hq).mul (aLift_evalChebT hq j)).mul ih
    refine (h.congr rfl rfl).mono (by rw [one_mul, ← pow_add, List.sum_cons]) ?_
    simp only [tailLc, List.sum_cons, List.length_cons]
    omega

theorem aLift_evalDetWord (w : DetWord) :
    ALift hq (evalDetWord (sineCornerS K hq) (sineCornerSignProj K hq) w).val (3 ^ w.deg)
      (8 * w.deg + 6) (wordA w) := by
  have h := (aLift_evalChebT hq w.1).mul (aLift_evalDetTail hq w.2)
  refine (h.congr rfl rfl).mono ?_ ?_
  · rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by simp only [DetWord.deg]; omega)
  · simp only [tailLc, DetWord.deg]
    omega

theorem val_evalLin {A : Type*} (f : A → SineCorner K hq) (L : List (ℝ × A)) :
    (evalLin f L).val = evalLin (fun a => (f a).val) L := by
  induction L with
  | nil => rfl
  | cons t L ih => rw [evalLin_cons, evalLin_cons, SineCorner.val_add, SineCorner.val_smul, ih]

/-- The rule `E_s w`, evaluated at `s`, lifts with image `∑ c J σ_m`. -/
theorem aLift_evalLin_chebT (L : List (ℝ × ℕ)) (D : ℕ) (hL : ∀ t ∈ L, t.2 ≤ D) :
    ALift hq (evalLin (evalChebT (sineCornerS K hq)) L).val (l1Weight L * 3 ^ D) (6 * D + 3)
      (evalLin chA L) := by
  induction L with
  | nil => exact (aLift_zero.congr (by rw [evalLin_nil]; rfl) rfl).mono (by simp) (by omega)
  | cons t L ih =>
    have ht := hL t List.mem_cons_self
    have h := ((aLift_evalChebT hq t.2).smul t.1).add (ih fun u hu => hL u
      (List.mem_cons_of_mem _ hu))
    refine (h.congr ?_ ?_).mono ?_ ?_
    · rw [evalLin_cons, SineCorner.val_add, SineCorner.val_smul]
    · rw [evalLin_cons]
    · rw [l1Weight_cons, add_mul]
      have h3 : (3 : ℝ) ^ t.2 ≤ 3 ^ D := pow_le_pow_right₀ (by norm_num) ht
      have := abs_nonneg t.1
      nlinarith
    · exact max_le (by omega) le_rfl

theorem wordComplexity_of_isDetPath : ∀ {w : OpenPath}, IsDetPath w → wordComplexity w = w.length
  | [], _ => rfl
  | s :: w, hw => by
    obtain ⟨l, rfl⟩ := hw s List.mem_cons_self
    rw [wordComplexity_cons, wordComplexity_of_isDetPath fun x hx =>
      hw x (List.mem_cons_of_mem _ hx)]
    simp [OpenLetter.complexity, Nat.add_comm]

theorem lengths_of_comboBound {L : OpenCombo} {W : ℝ} {Lc : ℕ}
    (h : ComboBound IsDetPath L W Lc) : ∀ t ∈ L, IsDetPath t.2 ∧ t.2.length ≤ Lc := fun t ht =>
  ⟨(h.2 t ht).1, by rw [← wordComplexity_of_isDetPath (h.2 t ht).1]; exact (h.2 t ht).2⟩

end RuleReduction

/-! ## Section 15: `lem:rule` from the non-retained paths -/

section RuleStatement

open Paley.FreeProb.AmalgamatedCentering Paley.FreeProb.Row5SineDiagonalization
open Paley.FreeProb.Row5TrueSymbolicBridge Paley.FreeProb.Row5CenteringAndRule

/-- **The arithmetic content of `lem:rule`**: the full-torus normalized trace of every
deterministic path whose normal form leaves the pair stabilizer `⟨U, d₀, R_j⟩` is
`O(C_Q^{length} / √p)`. These are exactly the non-retained terms of the expansion of a
deterministic word (`paper.tex:1240–1262`, the rank induction and `lem:curve`). -/
def NonRetainedDetTraceStmt : Prop :=
  ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
    ∀ g : List DetLetter, isOutsidePairStabGap g →
      |openPathNormTrace (ZMod p) (card_zmod_mod_four p hp) (g.map OpenLetter.det)| ≤
        C * C_Q ^ g.length / Real.sqrt p

theorem sqrt_le_card_units (p : ℕ) [Fact p.Prime] (hp13 : 13 ≤ p) :
    Real.sqrt p ≤ (Fintype.card (ZMod p)ˣ : ℝ) := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
  rw [hcast]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ p by positivity)
  have hs0 := Real.sqrt_nonneg (p : ℝ)
  have h13 : (13 : ℝ) ≤ p := by exact_mod_cast hp13
  nlinarith [Real.sqrt_le_sqrt h13, show (3 : ℝ) ≤ Real.sqrt 13 by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)]

theorem detExp_deg (w : DetWord) :
    ∀ t ∈ detExpOfInner detInnerExp w, t.2 ≤ w.deg := fun t ht =>
  row5TrueSymbolicSystem.expSide_deg .det w t ht

theorem detExp_l1 (w : DetWord) : l1Weight (detExpOfInner detInnerExp w) ≤ 1 :=
  row5TrueSymbolicSystem.expSide_l1 .det w

/-- **The centered deterministic word on the sine corner**, for a fixed prime: the trace of
`w(P, s) - E_s w` is bounded by the non-retained paths plus a puncture remainder. -/
theorem abs_sineCornerTrace_centered_le {C C_Q : ℝ} (hC : 0 < C) (hCQ : 1 ≤ C_Q)
    (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p)
    (hnr : ∀ g : List DetLetter, isOutsidePairStabGap g →
      |openPathNormTrace (ZMod p) (card_zmod_mod_four p hp) (g.map OpenLetter.det)| ≤
        C * C_Q ^ g.length / Real.sqrt p) (w : DetWord) :
    |sineCornerTrace p hp (evalDetWord (primeSineCornerS p hp) (primeSineCornerSignProj p hp) w -
      evalLin (evalChebT (primeSineCornerS p hp)) (detExpOfInner detInnerExp w))| ≤
      6 * (3 ^ w.deg * (C * C_Q ^ (8 * w.deg + 6)) +
        66 * ((8 * w.deg + 6 : ℕ) : ℝ) ^ 2 * 3 ^ w.deg) / Real.sqrt p := by
  set hq := card_zmod_mod_four p hp
  obtain ⟨L, hLe, hLb, hLa⟩ := aLift_evalDetWord hq w
  obtain ⟨L', hL'e, hL'b, hL'a⟩ := aLift_evalLin_chebT hq (detExpOfInner detInnerExp w) w.deg
    (detExp_deg w)
  have hproj : algC L' = projS stabH (algC L) := by rw [hL'a, hLa, projH_wordA]
  have hnear := near_sub_nonretC hq (lengths_of_comboBound hLb) (lengths_of_comboBound hL'b)
    hproj
  set N := evalCombo (ZMod p) hq (nonretC L)
  set A := evalCombo (ZMod p) hq L - evalCombo (ZMod p) hq L'
  have hext : torusExt (evalDetWord (primeSineCornerS p hp) (primeSineCornerSignProj p hp) w -
      evalLin (evalChebT (primeSineCornerS p hp)) (detExpOfInner detInnerExp w)).val = A := by
    rw [SineCorner.val_sub, torusExt_sub]
    exact congrArg₂ (· - ·) hLe hL'e
  have hU : (0 : ℝ) < Fintype.card (ZMod p)ˣ := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < p by omega))
  have hcard := sqrt_le_card_units p hp13
  -- the non-retained paths
  have hterm : ∀ t ∈ nonretC L, |openPathNormTrace (ZMod p) hq t.2| ≤
      C * C_Q ^ (8 * w.deg + 6) / Real.sqrt p := by
    intro t ht
    obtain ⟨htL, hnot⟩ := mem_nonretC ht
    obtain ⟨hdet, hlen⟩ := lengths_of_comboBound hLb t htL
    have h := hnr (detPart t.2) ((isOutsidePairStabGap_iff _).mpr hnot)
    rw [← eq_map_detPart hdet, length_detPart hdet] at h
    refine h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hCQ hlen) hC.le) hsq.le)
  have hN : |N.trace / (Fintype.card (ZMod p)ˣ : ℝ)| ≤
      3 ^ w.deg * (C * C_Q ^ (8 * w.deg + 6)) / Real.sqrt p := by
    rw [trace_evalCombo_div]
    refine (abs_evalLin_le _ _ _ hterm).trans ?_
    have hw : l1Weight (nonretC L) ≤ 3 ^ w.deg := (l1Weight_nonretC_le L).trans hLb.1
    have hB : 0 ≤ C * C_Q ^ (8 * w.deg + 6) / Real.sqrt p := by positivity
    calc l1Weight (nonretC L) * (C * C_Q ^ (8 * w.deg + 6) / Real.sqrt p)
        ≤ 3 ^ w.deg * (C * C_Q ^ (8 * w.deg + 6) / Real.sqrt p) :=
          mul_le_mul_of_nonneg_right hw hB
      _ = _ := by ring
  -- the puncture remainder
  have hR := RemBound.abs_trace_le hnear
  have hWn : 22 * ((8 * w.deg + 6 : ℕ) : ℝ) ^ 2 * l1Weight L +
      22 * ((6 * w.deg + 3 : ℕ) : ℝ) ^ 2 * l1Weight L' +
      22 * ((8 * w.deg + 6 : ℕ) : ℝ) ^ 2 * l1Weight L ≤
      66 * ((8 * w.deg + 6 : ℕ) : ℝ) ^ 2 * 3 ^ w.deg := by
    have h1 : l1Weight L ≤ 3 ^ w.deg := hLb.1
    have h2 : l1Weight L' ≤ 3 ^ w.deg := hL'b.1.trans (by
      have := detExp_l1 w
      have h3 : (0 : ℝ) ≤ 3 ^ w.deg := by positivity
      nlinarith)
    have h0 : 0 ≤ l1Weight L' := l1Weight_nonneg _
    have hsq' : ((6 * w.deg + 3 : ℕ) : ℝ) ^ 2 ≤ ((8 * w.deg + 6 : ℕ) : ℝ) ^ 2 := by
      have : ((6 * w.deg + 3 : ℕ) : ℝ) ≤ ((8 * w.deg + 6 : ℕ) : ℝ) := by
        exact_mod_cast (by omega)
      exact pow_le_pow_left₀ (by positivity) this 2
    have hA : (0 : ℝ) ≤ ((8 * w.deg + 6 : ℕ) : ℝ) ^ 2 := by positivity
    have hB : (0 : ℝ) ≤ ((6 * w.deg + 3 : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul hsq' h2 h0 hA, mul_le_mul_of_nonneg_left h1 hA,
      mul_le_mul_of_nonneg_left h2 hB]
  have htr : A.trace / (Fintype.card (ZMod p)ˣ : ℝ) =
      N.trace / (Fintype.card (ZMod p)ˣ : ℝ) + (A - N).trace / (Fintype.card (ZMod p)ˣ : ℝ) := by
    have h1 : (A - N).trace = A.trace - N.trace := Matrix.trace_sub A N
    rw [h1, ← add_div, add_sub_cancel]
  have hRdiv : |(A - N).trace / (Fintype.card (ZMod p)ˣ : ℝ)| ≤
      66 * ((8 * w.deg + 6 : ℕ) : ℝ) ^ 2 * 3 ^ w.deg / Real.sqrt p := by
    rw [abs_div, abs_of_pos hU]
    refine (div_le_div_of_nonneg_right hR hU.le).trans ?_
    refine (div_le_div_of_nonneg_left ((abs_nonneg _).trans hR) hsq hcard).trans ?_
    exact div_le_div_of_nonneg_right hWn hsq.le
  rw [sineCornerTrace_eq_torusFactor_mul, hext, htr, abs_mul,
    abs_of_nonneg torusFactor_nonneg]
  have h6 := torusFactor_le_six hp hp13
  have hsum := (abs_add_le _ _).trans (add_le_add hN hRdiv)
  calc torusFactor p * |N.trace / (Fintype.card (ZMod p)ˣ : ℝ) +
        (A - N).trace / (Fintype.card (ZMod p)ˣ : ℝ)|
      ≤ 6 * (3 ^ w.deg * (C * C_Q ^ (8 * w.deg + 6)) / Real.sqrt p +
          66 * ((8 * w.deg + 6 : ℕ) : ℝ) ^ 2 * 3 ^ w.deg / Real.sqrt p) :=
        mul_le_mul h6 hsum (abs_nonneg _) (by norm_num)
    _ = _ := by ring

theorem linearMap_evalLin {α A B : Type*} [AddCommMonoid A] [Module ℝ A] [AddCommMonoid B]
    [Module ℝ B] (f : A →ₗ[ℝ] B) (g : α → A) (L : List (ℝ × α)) :
    f (evalLin g L) = evalLin (fun a => f (g a)) L := by
  induction L with
  | nil => simp
  | cons t L ih => rw [evalLin_cons, evalLin_cons, map_add, map_smul, ih]

theorem eight_mul_add_six_sq_le (d : ℕ) : ((8 * d + 6 : ℕ) : ℝ) ^ 2 ≤ 64 * 4 ^ d := by
  have h := succ_sq_le_four_pow d
  have h1 : ((8 * d + 6 : ℕ) : ℝ) ≤ 8 * ((d : ℝ) + 1) := by push_cast; linarith
  have h2 : (0 : ℝ) ≤ ((8 * d + 6 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The final numerical absorption for `lem:rule`. -/
theorem rule_absorb (Cb C C_Q : ℝ) (hCb : 0 < Cb) (hC : 0 < C) (hCQ : 1 ≤ C_Q) (d : ℕ) :
    Cb * 4 ^ d + 6 * (3 ^ d * (C * C_Q ^ (8 * d + 6)) +
      66 * ((8 * d + 6 : ℕ) : ℝ) ^ 2 * 3 ^ d) ≤
      (Cb + 6 * C * C_Q ^ 6 + 25344) * (12 * C_Q ^ 8) ^ d := by
  have hQ8 : 1 ≤ C_Q ^ 8 := one_le_pow₀ hCQ
  have hB : (0 : ℝ) ≤ 12 * C_Q ^ 8 := by positivity
  have h4 : (4 : ℝ) ^ d ≤ (12 * C_Q ^ 8) ^ d := pow_le_pow_left₀ (by norm_num) (by linarith) d
  have h12 : (12 : ℝ) ^ d ≤ (12 * C_Q ^ 8) ^ d := pow_le_pow_left₀ (by norm_num) (by nlinarith) d
  have h3 : (3 * C_Q ^ 8) ^ d ≤ (12 * C_Q ^ 8) ^ d :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) d
  have e1 : 3 ^ d * (C * C_Q ^ (8 * d + 6)) = C * C_Q ^ 6 * (3 * C_Q ^ 8) ^ d := by
    rw [pow_add, pow_mul, mul_pow]
    ring
  have hsq := eight_mul_add_six_sq_le d
  have e2 : (4 : ℝ) ^ d * 3 ^ d = 12 ^ d := by rw [← mul_pow]; norm_num
  have h3d : (0 : ℝ) ≤ 3 ^ d := by positivity
  have hpart : 66 * ((8 * d + 6 : ℕ) : ℝ) ^ 2 * 3 ^ d ≤ 4224 * 12 ^ d := by
    rw [← e2]
    nlinarith [mul_le_mul_of_nonneg_right hsq h3d]
  have hC6 : 0 ≤ C * C_Q ^ 6 := by positivity
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left h4 hCb.le, mul_le_mul_of_nonneg_left h3 hC6,
    mul_le_mul_of_nonneg_left h12 (show (0 : ℝ) ≤ 25344 by norm_num)]

/-- **`lem:rule` from `lem:marginal` and the non-retained paths.** The deterministic word
`w(P, s)` is, up to puncture remainders of total weight `O(C^{deg})`, the sum of its retained
paths, which equal `E_s w` exactly by the counting identity (`projH_wordA`), and its
non-retained paths, controlled by `NonRetainedDetTraceStmt`; the comparison of `E_s w` at `s_p`
with the arcsine trace is `lem:marginal`. -/
theorem detWordRuleStmt_of_nonRetained (hmarg : Paley.Mellin.MellinMarginalStmt)
    (hnr : NonRetainedDetTraceStmt) : DetWordRuleStmt := by
  obtain ⟨Cb, hCb, hb⟩ := abs_base_sub_le_of_marginal hmarg
  obtain ⟨C, C_Q, hC, hCQ, hn⟩ := hnr
  refine ⟨Cb + 6 * C * C_Q ^ 6 + 25344, 12 * C_Q ^ 8, by positivity, ?_,
    fun p _ hp hp13 w _ => ?_⟩
  · have := one_le_pow₀ (n := 8) hCQ
    linarith
  set X := detExpOfInner detInnerExp w
  set s := primeSineCornerS p hp
  set E := evalLin (evalChebT s) X
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < p by omega))
  have hM : (primeRow5TrueRealization p hp).evalG .det w =
      evalDetWord s (primeSineCornerSignProj p hp) w := rfl
  have hA : |sineCornerTrace p hp E - quartetTau (evalLin chebT X)| ≤ Cb * 4 ^ w.deg /
      Real.sqrt p := by
    have e1 : sineCornerTrace p hp E - quartetTau (evalLin chebT X) =
        evalLin (fun m => sineCornerTrace p hp (evalChebT s m) - quartetTau (chebT m)) X := by
      rw [evalLin_sub, linearMap_evalLin]
      congr 1
      exact linearMap_evalLin (quartetTau : _ →ₗ[ℝ] ℝ) chebT X
    rw [e1]
    refine (abs_evalLin_le _ _ (Cb * 4 ^ w.deg / Real.sqrt p) fun t ht => ?_).trans ?_
    · refine (hb p hp hp13 t.2).trans (div_le_div_of_nonneg_right ?_ hsq.le)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (detExp_deg w t ht))
        hCb.le
    · have hB : 0 ≤ Cb * 4 ^ w.deg / Real.sqrt p := by positivity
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
  have := rule_absorb Cb C C_Q hCb hC hCQ w.deg
  linarith

end RuleStatement

/-! ## Section 16: admissibility of the lifted alternating words -/

section Admissible

/-- A deterministic path whose normal form lies in the pair stabilizer. -/
def StabDet (w : OpenPath) : Prop := IsDetPath w ∧ nfG (detPart w) ∈ stabH

/-- A deterministic path whose normal form leaves the pair stabilizer. -/
def NonRetPath (w : OpenPath) : Prop := IsDetPath w ∧ nfG (detPart w) ∉ stabH

/-- A single Mellin insertion between two stabilizer paths. -/
def MelSeg (w : OpenPath) : Prop :=
  ∃ (u v : OpenPath) (a b : ℕ), 0 < a + b ∧ StabDet u ∧ StabDet v ∧ w = u ++ .mellin a b :: v

theorem StabDet.append {u v : OpenPath} (hu : StabDet u) (hv : StabDet v) : StabDet (u ++ v) :=
  ⟨isDetPath_append hu.1 hv.1, by rw [detPart_append, nfG_append]; exact stabH.mul_mem hu.2 hv.2⟩

theorem stabDet_append' : ∀ u v : OpenPath, StabDet u → StabDet v → StabDet (u ++ v) :=
  fun _ _ => StabDet.append

theorem MelSeg.stab_append {x w : OpenPath} (hx : StabDet x) (hw : MelSeg w) :
    MelSeg (x ++ w) := by
  obtain ⟨u, v, a, b, hab, hu, hv, rfl⟩ := hw
  exact ⟨x ++ u, v, a, b, hab, hx.append hu, hv, by simp⟩

theorem MelSeg.append_stab {x w : OpenPath} (hw : MelSeg w) (hx : StabDet x) :
    MelSeg (w ++ x) := by
  obtain ⟨u, v, a, b, hab, hu, hv, rfl⟩ := hw
  exact ⟨u, v ++ x, a, b, hab, hu, hv.append hx, by simp⟩

theorem stabDet_nil : StabDet [] := ⟨isDetPath_nil, stabH.one_mem⟩

theorem stabDet_singleton {l : DetLetter} (h : nfG [l] ∈ stabH) : StabDet [.det l] :=
  ⟨isDetPath_singleton l, h⟩

theorem admissibleFrom_detPath_append {d : OpenPath} (hd : IsDetPath d) (r : OpenPath) :
    ∀ (prev : Option Bool) (gap : List DetLetter),
      AdmissibleFrom prev gap (d ++ r) ↔ AdmissibleFrom prev (gap ++ detPart d) r := by
  induction d with
  | nil => intro prev gap; simp [detPart]
  | cons s d ih =>
    obtain ⟨l, rfl⟩ := hd s List.mem_cons_self
    intro prev gap
    rw [List.cons_append, AdmissibleFrom, ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)),
      detPart_det_cons, List.append_assoc, List.singleton_append]

/-- Entry state before a deterministic letter: either at the start, or after a Mellin insertion
with the gap so far inside the stabilizer. -/
def GoodD (prev : Option Bool) (gap : List DetLetter) : Prop :=
  prev = none ∨ (prev = some false ∧ nfG gap ∈ stabH)

/-- Entry state before a Mellin letter: either at the start, or with the gap so far outside the
stabilizer. -/
def GoodM (prev : Option Bool) (gap : List DetLetter) : Prop :=
  prev = none ∨ (prev = some false ∧ nfG gap ∉ stabH)

/-- A non-retained deterministic segment turns a good deterministic entry state into a good
Mellin entry state. -/
theorem admissible_nonRet_step {d r : OpenPath} (hd : NonRetPath d)
    (hr : ∀ pr gp, GoodM pr gp → AdmissibleFrom pr gp r) :
    ∀ pr gp, GoodD pr gp → AdmissibleFrom pr gp (d ++ r) := by
  intro pr gp hg
  rw [admissibleFrom_detPath_append hd.1]
  refine hr _ _ ?_
  rcases hg with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, ?_⟩
    rw [nfG_append]
    exact fun h => hd.2 ((stabH.mul_mem_cancel_left h2).mp h)

/-- A Mellin segment with stabilizer sides: the gap closed at its insertion leaves the
stabilizer, and after it the gap restarts inside the stabilizer. -/
theorem admissible_melSeg_step {m r : OpenPath} (hm : MelSeg m)
    (hr : ∀ pr gp, GoodD pr gp → AdmissibleFrom pr gp r) :
    ∀ pr gp, GoodM pr gp → AdmissibleFrom pr gp (m ++ r) := by
  intro pr gp hg
  obtain ⟨u, v, a, b, hab, hu, hv, rfl⟩ := hm
  rw [List.append_assoc, admissibleFrom_detPath_append hu.1, List.cons_append]
  refine ⟨hab, fun hpr => ?_, ?_⟩
  · rw [isOutsidePairStabGap_iff, nfG_append]
    rcases hg with h | ⟨_, h2⟩
    · rw [h] at hpr
      exact absurd hpr (by simp)
    · exact fun h => h2 ((stabH.mul_mem_cancel_right hu.2).mp h)
  · rw [admissibleFrom_detPath_append hv.1]
    exact hr _ _ (Or.inr ⟨rfl, by simpa using hv.2⟩)

theorem admissible_det_tail {r : OpenPath} (hr : IsDetPath r) :
    ∀ pr gp, AdmissibleFrom pr gp r := by
  intro pr gp
  have h := (admissibleFrom_detPath_append hr [] pr gp).mpr
  rw [List.append_nil] at h
  exact h trivial

theorem hasOpenInsertion_append_left {w : OpenPath} (x : OpenPath) (h : HasOpenInsertion w) :
    HasOpenInsertion (x ++ w) := by
  obtain ⟨s, hs, hi⟩ := h
  exact ⟨s, List.mem_append_right _ hs, hi⟩

theorem hasOpenInsertion_append_right {w : OpenPath} (x : OpenPath) (h : HasOpenInsertion w) :
    HasOpenInsertion (w ++ x) := by
  obtain ⟨s, hs, hi⟩ := h
  exact ⟨s, List.mem_append_left _ hs, hi⟩

theorem MelSeg.hasOpenInsertion {m : OpenPath} (hm : MelSeg m) : HasOpenInsertion m := by
  obtain ⟨u, v, a, b, _, _, _, rfl⟩ := hm
  exact ⟨.mellin a b, by simp, rfl⟩

end Admissible

/-! ## Section 17: lifts of the centered letters -/

section LetterLifts

open Paley.FreeProb.AmalgamatedCentering

theorem matOpNormLe_mono' {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {a b : ℝ}
    (h : Quartet.matOpNormLe A a) (hab : a ≤ b) : Quartet.matOpNormLe A b := by
  refine ⟨h.1.trans hab, fun v => (h.2 v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hab 2)
    (Quartet.dotProduct_self_nonneg v)

theorem comboBound_qPlus_stab : ComboBound StabDet qPlusCombo 1 1 := by
  refine ⟨by norm_num [qPlusCombo, l1Weight], fun t ht => ?_⟩
  simp only [qPlusCombo, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨stabDet_nil, by simp [wordComplexity]⟩
  · refine ⟨stabDet_singleton ?_, by simp [wordComplexity, OpenLetter.complexity]⟩
    rw [nfG_mask_true_false, fF_mem_stabH_iff]
    exact ⟨Or.inl rfl, Or.inr rfl⟩

theorem comboBound_sine_stab : ComboBound StabDet sineCombo 1 1 := by
  refine ⟨by norm_num [sineCombo, l1Weight], fun t ht => ?_⟩
  simp only [sineCombo, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨stabDet_nil, by simp [wordComplexity]⟩
  · refine ⟨stabDet_singleton ?_, by simp [wordComplexity, OpenLetter.complexity]⟩
    rw [show (Equiv.swap (0 : Fin 3) 1) = permJ from rfl, nfG_perm, fF_mem_stabH_iff]
    exact ⟨Or.inr rfl, Or.inl rfl⟩

theorem comboBound_conf_stab : ComboBound StabDet confCombo 1 1 := by
  refine ⟨by norm_num [confCombo, l1Weight], fun t ht => ?_⟩
  simp only [confCombo, List.mem_singleton] at ht
  subst ht
  refine ⟨stabDet_singleton ?_, by simp [wordComplexity, OpenLetter.complexity]⟩
  rw [nfG_confStep]
  exact tW_alt_mem_stabH 1 (Or.inl rfl) (Or.inr rfl)

theorem ComboBound.compress_stab {L : OpenCombo} {W : ℝ} {Lc : ℕ}
    (hL : ComboBound StabDet L W Lc) : ComboBound StabDet (compressCombo L) W (Lc + 2) := by
  have h := (comboBound_qPlus_stab.mul stabDet_append' hL).mul stabDet_append'
    comboBound_qPlus_stab
  exact h.mono (by simp) (by omega)

theorem comboBound_phi_mel {a b : ℕ} (hab : 0 < a + b) :
    ComboBound MelSeg (compressCombo (phiCombo a b)) 1 (a + b + 4) := by
  have h0 : ComboBound MelSeg (phiCombo a b) 1 (a + b + 2) := by
    have h := comboBound_phiCombo hab
    refine ⟨h.1, fun t ht => ⟨?_, (h.2 t ht).2⟩⟩
    simp only [phiCombo, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨[], [], a, b, hab, stabDet_nil, stabDet_nil, rfl⟩
    · exact ⟨[], [], b, a, by omega, stabDet_nil, stabDet_nil, rfl⟩
  have h := (comboBound_qPlus_stab.mul (fun _ _ hu hv => MelSeg.stab_append hu hv) h0).mul
    (fun _ _ hu hv => MelSeg.append_stab hu hv) comboBound_qPlus_stab
  exact h.mono (by simp) (by omega)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1)

theorem sLift_sineProj : BLift hq StabDet (sineProj K hq) 1 3 := by
  refine ⟨compressCombo sineCombo, ?_, ComboBound.compress_stab comboBound_sine_stab⟩
  rw [sineProj_eq_torusRestrict hq, torusExt_torusRestrict_evalCombo]

theorem sLift_sqChartU : BLift hq StabDet (sqChartU K) 1 3 := by
  refine ⟨compressCombo confCombo, ?_, ComboBound.compress_stab comboBound_conf_stab⟩
  rw [sqChartU_eq_torusRestrict_combo hq, torusExt_torusRestrict_evalCombo]

theorem sLift_sineCornerS : BLift hq StabDet (sineCornerS K hq).val 1 6 := by
  rw [sineCornerS_val]
  simpa using (sLift_sineProj hq).mul stabDet_append' (sLift_sqChartU hq)

theorem sLift_evalChebT_pair : ∀ k : ℕ,
    BLift hq StabDet (evalChebT (sineCornerS K hq) k).val (3 ^ k) (6 * k + 3) ∧
      BLift hq StabDet (evalChebT (sineCornerS K hq) (k + 1)).val (3 ^ (k + 1))
        (6 * (k + 1) + 3)
  | 0 => by
    refine ⟨?_, ?_⟩
    · rw [evalChebT_zero]
      simpa using sLift_sineProj hq
    · rw [evalChebT_one']
      exact (sLift_sineCornerS hq).mono (by norm_num) (by norm_num)
  | k + 1 => by
    obtain ⟨h0, h1⟩ := sLift_evalChebT_pair k
    refine ⟨h1, ?_⟩
    rw [show k + 1 + 1 = k + 2 from rfl, evalChebT_add_two]
    have h := (((sLift_sineCornerS hq).mul stabDet_append' h1).smul 2).sub h0
    simp only [SineCorner.val_sub, SineCorner.val_smul, SineCorner.val_mul]
    refine h.mono ?_ (by omega)
    rw [abs_two, pow_succ, pow_succ, pow_succ]
    have : (0 : ℝ) ≤ 3 ^ k := by positivity
    nlinarith

theorem sLift_evalChebT (k : ℕ) :
    BLift hq StabDet (evalChebT (sineCornerS K hq) k).val (3 ^ k) (6 * k + 3) :=
  (sLift_evalChebT_pair hq k).1

/-- The Mellin letter `T_j(s) Φ_{a,b}` (`a + b > 0`) lifts to single Mellin insertions flanked by
stabilizer paths. -/
theorem mLift_mellinWord (j : ℕ) {a b : ℕ} (hab : 0 < a + b) :
    BLift hq MelSeg (evalChebT (sineCornerS K hq) j *
      Row5SineDiagonalization.sineCornerMellinPhi K hq a b).val (3 ^ j) (6 * j + a + b + 13) := by
  have hphi : BLift hq MelSeg (Row5SineDiagonalization.sineCornerMellinPhi K hq a b).val 1
      (a + b + 10) := by
    change BLift hq _ (sineProj K hq * Row5SineDiagonalization.charKernel
      (Row5SineDiagonalization.phiMult hq a b) * sineProj K hq) _ _
    rw [charKernel_phiMult]
    have hk : BLift hq MelSeg (torusRestrict (evalCombo K hq (phiCombo a b))) 1 (a + b + 4) :=
      ⟨compressCombo (phiCombo a b), torusExt_torusRestrict_evalCombo hq _, comboBound_phi_mel hab⟩
    have h := ((sLift_sineProj hq).mul (fun _ _ hu hv => MelSeg.stab_append hu hv) hk).mul
      (fun _ _ hu hv => MelSeg.append_stab hu hv) (sLift_sineProj hq)
    exact h.mono (by norm_num) (by omega)
  rw [SineCorner.val_mul]
  have h := (sLift_evalChebT hq j).mul (fun _ _ hu hv => MelSeg.stab_append hu hv) hphi
  exact h.mono (by simp) (by omega)

theorem matOpNormLe_evalCombo_det {L : OpenCombo} {W : ℝ} {Lc : ℕ}
    (h : ComboBound IsDetPath L W Lc) : Quartet.matOpNormLe (evalCombo K hq L) W := by
  refine matOpNormLe_mono' ?_ h.1
  have hL := fun t ht => (h.2 t ht).1
  clear h
  induction L with
  | nil => simpa [evalCombo] using (Quartet.matOpNormLe_smul (Quartet.matOpNormLe_one
      (α := Kˣ)) 0)
  | cons t L ih =>
    rw [evalCombo_cons, l1Weight_cons]
    have ht : Quartet.matOpNormLe (evalOpenPath K hq t.2) 1 := by
      rw [eq_map_detPart (hL t List.mem_cons_self)]
      exact matOpNormLe_evalDetPath hq _
    have h1 := Quartet.matOpNormLe_smul ht t.1
    rw [mul_one] at h1
    exact Quartet.matOpNormLe_add h1 (ih fun u hu => hL u (List.mem_cons_of_mem _ hu))

end LetterLifts

/-! ## Section 18: `lem:center` — the open-path lift of every centered alternating word -/

section CenterLift

open Paley.FreeProb.AmalgamatedCentering Paley.FreeProb.Row5SineDiagonalization
open Paley.FreeProb.Row5TrueSymbolicBridge Paley.FreeProb.Row5CenteringAndRule

/-- The base `β = 2^{13}` of the exponential bounds on norms and remainders. -/
abbrev betaC : ℝ := 2 ^ 13

/-- The path shape of a lifted letter. -/
def LetterPath : Side → OpenPath → Prop
  | .det => NonRetPath
  | .mel => MelSeg

theorem matOpNormLe_evalCombo_zmod (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    {P : OpenPath → Prop} {L : OpenCombo} {W : ℝ} {Lc : ℕ} (h : ComboBound P L W Lc) :
    Quartet.matOpNormLe (evalCombo (ZMod p) (card_zmod_mod_four p hp) L) (W * 2 ^ Lc) := by
  have h2 : (0 : ℝ) ≤ 2 ^ Lc := by positivity
  refine matOpNormLe_mono' ?_ (mul_le_mul_of_nonneg_right h.1 h2)
  have hL := fun t ht => (h.2 t ht).2
  clear h
  induction L with
  | nil => simpa [evalCombo] using (Quartet.matOpNormLe_smul (Quartet.matOpNormLe_one
      (α := (ZMod p)ˣ)) 0)
  | cons t L ih =>
    rw [evalCombo_cons, l1Weight_cons, add_mul]
    have ht : Quartet.matOpNormLe (evalOpenPath (ZMod p) (card_zmod_mod_four p hp) t.2)
        (2 ^ Lc) := matOpNormLe_mono' (matOpNormLe_evalOpenPath _ (torusVertexV_hasse_bound hp)
          (Paley.Arithmetic.MellinMultConv.norm_mellinSignedSum_le_two _) t.2)
        ((openPathNormBound_le_two_pow_complexity t.2).trans
          (pow_le_pow_right₀ (by norm_num) (hL t List.mem_cons_self)))
    have h1 := Quartet.matOpNormLe_smul ht t.1
    exact Quartet.matOpNormLe_add h1 (ih fun u hu => hL u (List.mem_cons_of_mem _ hu))

theorem three_pow_mul_le_beta (d : ℕ) : 2 * 3 ^ d ≤ betaC ^ (d + 1) := by
  have h3 : (3 : ℝ) ^ d ≤ betaC ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  rw [pow_succ]
  have : (0 : ℝ) ≤ 3 ^ d := by positivity
  nlinarith

theorem rem_le_beta (d : ℕ) : 66 * ((8 * d + 6 : ℕ) : ℝ) ^ 2 * 3 ^ d ≤ betaC ^ (d + 1) := by
  have hsq := eight_mul_add_six_sq_le d
  have h12 : (12 : ℝ) ^ d ≤ betaC ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have e2 : (4 : ℝ) ^ d * 3 ^ d = 12 ^ d := by rw [← mul_pow]; norm_num
  have h3d : (0 : ℝ) ≤ 3 ^ d := by positivity
  have h1 : 66 * ((8 * d + 6 : ℕ) : ℝ) ^ 2 * 3 ^ d ≤ 4224 * 12 ^ d := by
    rw [← e2]
    nlinarith [mul_le_mul_of_nonneg_right hsq h3d]
  have h2 : betaC ^ (d + 1) = betaC ^ d * 8192 := by rw [pow_succ]; norm_num [betaC]
  rw [h2]
  nlinarith

/-- **Lift of one centered nondegenerate letter.** A deterministic letter is, up to puncture
remainders, the sum of its non-retained paths (the counting identity cancels the retained ones
against `E_s`); a Mellin letter is exactly a combination of stabilizer-flanked single Mellin
insertions. -/
theorem letter_lift (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (x : Sigma row5TrueSymbolicSystem.Gen) (hx : NondegLetter x) :
    ∃ L : OpenCombo,
      ComboBound (LetterPath x.1) L (3 ^ row5TrueSymbolicSystem.degG x.1 x.2)
        (13 * (row5TrueSymbolicSystem.degG x.1 x.2 + 1)) ∧
      Near (torusExt (evalCentered (primeRow5TrueRealization p hp) x.1 x.2).val)
        (evalCombo (ZMod p) (card_zmod_mod_four p hp) L)
        (betaC ^ (row5TrueSymbolicSystem.degG x.1 x.2 + 1)) ∧
      Quartet.matOpNormLe (torusExt (evalCentered (primeRow5TrueRealization p hp) x.1 x.2).val)
        (betaC ^ (row5TrueSymbolicSystem.degG x.1 x.2 + 1)) ∧
      Quartet.matOpNormLe (evalCombo (ZMod p) (card_zmod_mod_four p hp) L)
        (betaC ^ (row5TrueSymbolicSystem.degG x.1 x.2 + 1)) := by
  set hq := card_zmod_mod_four p hp
  obtain ⟨s, g⟩ := x
  cases s with
  | det =>
    change ∃ L : OpenCombo, ComboBound NonRetPath L (3 ^ g.deg) (13 * (g.deg + 1)) ∧
      Near (torusExt (evalDetWord (primeSineCornerS p hp) (primeSineCornerSignProj p hp) g -
        evalLin (evalChebT (primeSineCornerS p hp)) (detExpOfInner detInnerExp g)).val)
        (evalCombo (ZMod p) hq L) (betaC ^ (g.deg + 1)) ∧
      Quartet.matOpNormLe (torusExt (evalDetWord (primeSineCornerS p hp)
        (primeSineCornerSignProj p hp) g -
        evalLin (evalChebT (primeSineCornerS p hp)) (detExpOfInner detInnerExp g)).val)
        (betaC ^ (g.deg + 1)) ∧
      Quartet.matOpNormLe (evalCombo (ZMod p) hq L) (betaC ^ (g.deg + 1))
    obtain ⟨L, hLe, hLb, hLa⟩ := aLift_evalDetWord hq g
    obtain ⟨L', hL'e, hL'b, hL'a⟩ := aLift_evalLin_chebT hq (detExpOfInner detInnerExp g) g.deg
      (detExp_deg g)
    have hproj : algC L' = projS stabH (algC L) := by rw [hL'a, hLa, projH_wordA]
    have hnear := near_sub_nonretC hq (lengths_of_comboBound hLb) (lengths_of_comboBound hL'b)
      hproj
    have hext : torusExt (evalDetWord (primeSineCornerS p hp) (primeSineCornerSignProj p hp) g -
        evalLin (evalChebT (primeSineCornerS p hp)) (detExpOfInner detInnerExp g)).val =
        evalCombo (ZMod p) hq L - evalCombo (ZMod p) hq L' := by
      rw [SineCorner.val_sub, torusExt_sub]
      exact congrArg₂ (· - ·) hLe hL'e
    have hl1' : l1Weight L' ≤ 3 ^ g.deg := hL'b.1.trans (by
      have := detExp_l1 g
      have h3 : (0 : ℝ) ≤ 3 ^ g.deg := by positivity
      nlinarith)
    refine ⟨nonretC L, ⟨(l1Weight_nonretC_le L).trans hLb.1, fun t ht => ?_⟩, ?_, ?_, ?_⟩
    · obtain ⟨htL, hnot⟩ := mem_nonretC ht
      exact ⟨⟨(hLb.2 t htL).1, hnot⟩, (hLb.2 t htL).2.trans (by omega)⟩
    · rw [hext]
      refine hnear.mono ?_
      have hsq' : ((6 * g.deg + 3 : ℕ) : ℝ) ^ 2 ≤ ((8 * g.deg + 6 : ℕ) : ℝ) ^ 2 := by
        have : ((6 * g.deg + 3 : ℕ) : ℝ) ≤ ((8 * g.deg + 6 : ℕ) : ℝ) := by
          exact_mod_cast (by omega)
        exact pow_le_pow_left₀ (by positivity) this 2
      have hA : (0 : ℝ) ≤ ((8 * g.deg + 6 : ℕ) : ℝ) ^ 2 := by positivity
      have hB : (0 : ℝ) ≤ ((6 * g.deg + 3 : ℕ) : ℝ) ^ 2 := by positivity
      have h0 : 0 ≤ l1Weight L' := l1Weight_nonneg _
      have hrem := rem_le_beta g.deg
      nlinarith [mul_le_mul hsq' hl1' h0 hA, mul_le_mul_of_nonneg_left hLb.1 hA,
        mul_le_mul_of_nonneg_left hl1' hB]
    · rw [hext]
      refine matOpNormLe_mono' (Quartet.matOpNormLe_sub (matOpNormLe_evalCombo_det hq hLb)
        (matOpNormLe_evalCombo_det hq hL'b)) ?_
      have := three_pow_mul_le_beta g.deg
      have hl := detExp_l1 g
      have h3 : (0 : ℝ) ≤ 3 ^ g.deg := by positivity
      nlinarith
    · refine matOpNormLe_mono' (matOpNormLe_evalCombo_det hq ⟨(l1Weight_nonretC_le L).trans
        hLb.1, fun t ht => ⟨(hLb.2 t (mem_nonretC ht).1).1,
          (hLb.2 t (mem_nonretC ht).1).2⟩⟩) ?_
      have := three_pow_mul_le_beta g.deg
      have h3 : (0 : ℝ) ≤ 3 ^ g.deg := by positivity
      linarith
  | mel =>
    obtain ⟨j, a, b⟩ := g
    have hab : 0 < a + b := by
      rcases hx with h | h
      · exact Nat.pos_of_ne_zero (by simpa using h) |>.trans_le (Nat.le_add_right _ _)
      · exact Nat.pos_of_ne_zero (by simpa using h) |>.trans_le (Nat.le_add_left _ _)
    have hexp : melWordExp (j, (a, b)) = [] := by
      simp only [melWordExp]
      exact ite_eq_right (fun h => by omega)
    have hcen : (evalCentered (primeRow5TrueRealization p hp) Side.mel (j, (a, b))).val =
        (evalChebT (sineCornerS (ZMod p) hq) j * sineCornerMellinPhi (ZMod p) hq a b).val := by
      change (evalChebT (primeSineCornerS p hp) j * sineCornerPhi p hp a b -
        evalLin (evalChebT (primeSineCornerS p hp)) (melWordExp (j, (a, b)))).val = _
      rw [hexp, evalLin_nil, sub_zero]
      rfl
    obtain ⟨L, hLe, hLb⟩ := mLift_mellinWord hq j hab
    have hdeg : row5TrueSymbolicSystem.degG Side.mel (j, (a, b)) = j + a + b := rfl
    have hnorm : Quartet.matOpNormLe (evalCombo (ZMod p) hq L)
        (betaC ^ (row5TrueSymbolicSystem.degG Side.mel (j, (a, b)) + 1)) := by
      refine matOpNormLe_mono' (matOpNormLe_evalCombo_zmod p hp hLb) ?_
      rw [hdeg]
      have h3 : (3 : ℝ) ^ j ≤ 2 ^ (2 * j) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have h2 : (2 : ℝ) ^ (2 * j) * 2 ^ (6 * j + a + b + 13) ≤ betaC ^ (j + a + b + 1) := by
        rw [← pow_add, betaC, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h0 : (0 : ℝ) ≤ 2 ^ (6 * j + a + b + 13) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h3 h0]
    refine ⟨L, ⟨hLb.1.trans ?_, fun t ht => ⟨(hLb.2 t ht).1, (hLb.2 t ht).2.trans ?_⟩⟩,
      ?_, ?_, hnorm⟩
    · rw [hdeg]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · rw [hdeg]
      omega
    · rw [hcen, hLe]
      exact (Near.of_eq rfl).mono (by positivity)
    · rw [hcen, hLe]
      exact hnorm

/-- Admissibility of a suffix path given the side of the first remaining letter. -/
def SufOK : Option Side → OpenPath → Prop
  | none, w => ∀ pr gp, AdmissibleFrom pr gp w
  | some .det, w => ∀ pr gp, GoodD pr gp → AdmissibleFrom pr gp w
  | some .mel, w => ∀ pr gp, GoodM pr gp → AdmissibleFrom pr gp w

/-- The path invariant of the lift of an alternating word `u`. -/
def PathOK (u : List (Sigma row5TrueSymbolicSystem.Gen)) (w : OpenPath) : Prop :=
  SufOK (u.head?.map Sigma.fst) w ∧ ((∃ x ∈ u, x.1 = Side.mel) → HasOpenInsertion w)

theorem sufOK_of_none {s : Option Side} {w : OpenPath} (h : SufOK none w) : SufOK s w := by
  rcases s with _ | s
  · exact h
  · cases s with
    | det => exact fun pr gp _ => h pr gp
    | mel => exact fun pr gp _ => h pr gp

theorem pathOK_cons {x : Sigma row5TrueSymbolicSystem.Gen}
    {u : List (Sigma row5TrueSymbolicSystem.Gen)} (halt : IsAlternating (x :: u))
    {q r : OpenPath} (hq : LetterPath x.1 q) (hr : PathOK u r) : PathOK (x :: u) (q ++ r) := by
  have hnext : ∀ y ∈ u.head?, x.1 ≠ y.1 := by
    intro y hy
    cases u with
    | nil => simp at hy
    | cons z u =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact halt.1
  refine ⟨?_, fun hm => ?_⟩
  · obtain ⟨s, g⟩ := x
    cases s with
    | det =>
      refine admissible_nonRet_step hq fun pr gp hg => ?_
      cases hu : u with
      | nil => rw [hu] at hr; exact hr.1 pr gp
      | cons y u' =>
        have hy : y.1 = Side.mel := by
          have := hnext y (by simp [hu])
          cases h : y.1 <;> simp_all
        have h1 := hr.1
        rw [hu, List.head?_cons, Option.map_some, hy] at h1
        exact h1 pr gp hg
    | mel =>
      refine admissible_melSeg_step hq fun pr gp hg => ?_
      cases hu : u with
      | nil => rw [hu] at hr; exact hr.1 pr gp
      | cons y u' =>
        have hy : y.1 = Side.det := by
          have := hnext y (by simp [hu])
          cases h : y.1 <;> simp_all
        have h1 := hr.1
        rw [hu, List.head?_cons, Option.map_some, hy] at h1
        exact h1 pr gp hg
  · obtain ⟨s, g⟩ := x
    by_cases hs : s = Side.mel
    · subst hs
      exact hasOpenInsertion_append_right r (MelSeg.hasOpenInsertion hq)
    · obtain ⟨y, hy, hym⟩ := hm
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd hym hs
      · exact hasOpenInsertion_append_left q (hr.2 ⟨y, hy', hym⟩)

theorem isAlternating_tail {x : Sigma row5TrueSymbolicSystem.Gen}
    {u : List (Sigma row5TrueSymbolicSystem.Gen)} (h : IsAlternating (x :: u)) :
    IsAlternating u := by
  cases u with
  | nil => trivial
  | cons y u => exact h.2

/-- **Lift of an alternating product of centered nondegenerate letters.** -/
theorem word_lift (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∀ u : List (Sigma row5TrueSymbolicSystem.Gen), IsAlternating u → (∀ x ∈ u, NondegLetter x) →
      ∃ L : OpenCombo,
        ComboBound (PathOK u) L (3 ^ totalDeg row5TrueSymbolicSystem u)
          (13 * (u.length + totalDeg row5TrueSymbolicSystem u) + 3) ∧
        Near (torusExt (evalCenteredWord (primeRow5TrueRealization p hp) u).val)
          (evalCombo (ZMod p) (card_zmod_mod_four p hp) L)
          (((u.length + totalDeg row5TrueSymbolicSystem u : ℕ) : ℝ) *
            betaC ^ (u.length + totalDeg row5TrueSymbolicSystem u)) ∧
        Quartet.matOpNormLe (evalCombo (ZMod p) (card_zmod_mod_four p hp) L)
          (betaC ^ (u.length + totalDeg row5TrueSymbolicSystem u))
  | [], _, _ => by
    set hq := card_zmod_mod_four p hp
    change ∃ L : OpenCombo, ComboBound (PathOK []) L (3 ^ 0) (13 * 0 + 3) ∧
      Near (torusExt (evalCenteredWord (primeRow5TrueRealization p hp) []).val)
        (evalCombo (ZMod p) hq L) (((0 : ℕ) : ℝ) * betaC ^ 0) ∧
      Quartet.matOpNormLe (evalCombo (ZMod p) hq L) (betaC ^ 0)
    simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add]
    have hB : ComboBound StabDet (compressCombo sineCombo) 1 3 :=
      ComboBound.compress_stab comboBound_sine_stab
    refine ⟨compressCombo sineCombo, ⟨hB.1, fun t ht =>
      ⟨⟨admissible_det_tail (hB.2 t ht).1.1, fun h => by simp at h⟩, (hB.2 t ht).2⟩⟩, ?_, ?_⟩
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
    obtain ⟨L', hB', hN', hE'⟩ := word_lift p hp u (isAlternating_tail halt)
      (fun y hy => hnd y (List.mem_cons_of_mem _ hy))
    set δ := row5TrueSymbolicSystem.degG x.1 x.2
    set n' := u.length + totalDeg row5TrueSymbolicSystem u
    have hn : (x :: u).length + totalDeg row5TrueSymbolicSystem (x :: u) = n' + (δ + 1) := by
      rw [List.length_cons, totalDeg_cons]
      omega
    refine ⟨comboMul Lx L', ?_, ?_, ?_⟩
    · have h := hxB.mul (fun q r hq hr => pathOK_cons halt hq hr) hB'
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

/-- **`lem:center` in open-path form, unconditionally.** Every cyclically alternating product of
centered nondegenerate letters lifts, on the full torus, to a combination of admissible open
paths of weight `≤ (2β)^n` and complexity `≤ 16 n`, up to a trace remainder
`≤ 6 (2β)^n / √p`, where `n` counts the letters plus the total degree and `β = 2^{13}`. The
retained deterministic paths cancel exactly against `E_s` by the counting identity
(`projH_wordA`), so every gap between consecutive Mellin insertions is a stabilizer path, a
non-retained path and a stabilizer path, and leaves the pair stabilizer. -/
theorem centeredOpenPathLiftStmt_unconditional : CenteredOpenPathLiftStmt := by
  refine ⟨2 * betaC, 6, by norm_num [betaC], by norm_num, 16, fun p _ hp hp13 u hu hnd => ?_⟩
  set hq := card_zmod_mod_four p hp
  set n := u.length + totalDeg row5TrueSymbolicSystem u
  obtain ⟨L, hB, hN, -⟩ := word_lift p hp u hu.1 hnd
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
  refine ⟨L, ⟨hB.1.trans ?_, fun t ht => ⟨⟨(hB.2 t ht).1.2 hmel, ?_⟩, ?_⟩⟩, ?_⟩
  · have h1 : (3 : ℝ) ^ totalDeg row5TrueSymbolicSystem u ≤ 3 ^ n :=
      pow_le_pow_right₀ (by norm_num) (by simp only [n]; omega)
    exact h1.trans (pow_le_pow_left₀ (by norm_num) (by norm_num [betaC]) n)
  · obtain ⟨s, hs⟩ := hhead
    have h1 := (hB.2 t ht).1.1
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

/-- **Row 5 (`0.68634297`, beating Hanson–Petridis) from `lem:marginal`, `thm:open` and the
non-retained deterministic paths.** The open-path expansion half of `lem:center` is proved
unconditionally (`centeredOpenPathLiftStmt_unconditional`), with trace cancellation supplied by
`OpenWordCancellationStmt` (`thm:open`), and the trace form of `lem:rule` (`DetWordRuleStmt`)
reduces to `NonRetainedDetTraceStmt` (`detWordRuleStmt_of_nonRetained`). -/
theorem paleyCliqueConst_lt_c68634297_of_marginal_open_det
    (hmarg : Paley.Mellin.MellinMarginalStmt) (hopen : Rows6To23.OpenWordCancellationStmt)
    (hnr : NonRetainedDetTraceStmt) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c68634297_of_arithmetic hmarg hopen
    (detWordRuleStmt_of_nonRetained hmarg hnr) centeredOpenPathLiftStmt_unconditional

end CenterLift

end Paley.FreeProb.Row5DetRuleAndCenterComplete
