/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.NonRetainedDetSheaf
import all Paley.Arithmetic.NecklaceSealingComplete
import all Paley.Spectral.OutlierBound
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
# Twisted non-retained deterministic paths: closing `lem:rule`

. This module proves `NonRetainedDetSheafPush.TwistedNonRetainedDetTraceStmt`
unconditionally (`twistedNonRetainedDetTraceStmt_unconditional`). With the untwisted and
mask-only cases of `NonRetainedDetSheafPush`, this gives `NonRetainedDetTraceStmt`
(`lem:rule`, the manuscript lines 1236–1259) with no hypotheses
(`nonRetainedDetTraceStmt_unconditional`), and Row 5 (`< 0.68634297`) from `lem:marginal` and
`thm:open` alone (`paleyCliqueConst_lt_c68634297_of_marginal_and_open`).

The twisted paths have normal form `T_w m R_π` with `w ≠ []` reduced and `π ≠ 1`.

* Section 1 (`Closing`): the closing step of `thm:neck` with the endpoint moved. The proof of
 `NecklaceSealingComplete.closing` builds the `MC_χ` chain from the start point `y` on
 `𝔸¹ \ (insert y B)` and pairs it with `χ(c - x)` for `c = y`. The pairing lemma
 (`Stage.curve`, `closing_sum_bound_of_curve`) works for every `c` in the puncture set, so
 putting the twisted endpoint `c` into `B` gives
 `|∑_x D(x) χ(c - x) v_{k-2}(x)| ≤ 27 · 4^{k-2} √q` whenever `y ∉ {c, 0, 1}` and `q ≥ 5`
 (`abs_twClosingSum_le`), with `|B| ≤ 4` after adding a spare point.
* Section 2 (`Lift`): the padded word `U m_{t₁} U ⋯ m_{t_n} U` on `ℙ¹(K)` has entries
 `q^{-1} ∑_x D_{t₁}(x) χ(y - x) v_{n-1}(x)`, where `v` is the path vector of `thm:neck` started
 at the column `z` with the remaining masks in reverse order (`affWordE_some`, `colVec_cons_eq`).
* Section 3 (`ProjTrace`): the trace of `m_f R_π U m_{t₁} ⋯ m_{t_n} U` on `ℙ¹(K)` is the sum over
 `y` of these entries at `z = π(y)`. For `y` outside the marks and the at most two fixed points
 of `π`, the start `z` is not in `{y, 0, 1}` and Section 1 applies; the at most four other
 points cost `q` each by Cauchy–Schwarz (`abs_trace_lift_le`).
* Section 4 (`TorusTrace`): back to the torus at two rank-one pieces per factor
 (`abs_trace_twisted_cyc_le`), then to the normal forms. For `|w| ≥ 2` the masks are merged and
 the word is rotated as in the untwisted case (`abs_trace_nfMat_twisted_long`). For `|w| = 1`
 no Weil bound for a curve of positive genus is needed: inserting `T_c² = 1` and moving one
 `T_c` across `m R_π` (`conjGood_all`) turns `T_a m R_π` into the three-letter word
 `T_c T_a T_{m ⊕ actConf π c} m R_π`, which is reduced for a suitable `c`
 (`exists_good_letter`, `abs_trace_nfMat_twisted_one`).
* Section 5 (`Paths`): `|openPathNormTrace| ≤ (32 · 27 + 72) 4^{|g|} / √p`
 (`abs_openPathNormTrace_le_of_twisted`) and the three corollaries.

Primality is not used: every bound here holds over any finite field with `q ≡ 1 (mod 4)` and
`q ≥ 5`, as for the untwisted half. The case `q = p²` is therefore not excluded by `lem:rule`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.TwistedNonRetainedClosing

open Paley.Arithmetic.NecklaceSealingComplete
open Paley.Arithmetic.NecklaceMC Paley.Arithmetic.TameCurveBound

/-! ## Section 1: the twisted closing step -/

section Closing

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The twisted closing sum `∑_x D_{k-1}(x) χ(c - x) v_{k-2}(x)` of a path that starts at `y`
and closes at `c`. For `c = y` it is `pathClosingSum`. -/
def twClosingSum {k : ℕ} (hk : 2 ≤ k) (Z : Fin k → Finset K) (y c : K) : ℝ :=
  ∑ x : K, mask (Z ⟨k - 1, by omega⟩) x * (quadraticChar K (c - x) : ℝ) *
    pathVec Z y (k - 2) (by omega) x

/-- The closing step of `thm:neck` with the endpoint moved to a puncture `c ∈ B`. -/
theorem abs_twClosingSum_le_of_mem [Fact (ringChar K ≠ 2)] (hq : Fintype.card K % 4 = 1)
    {B : Finset K} {y b c : K} {k m : ℕ} {Z : Fin k → Finset K}
    (hy : y ∉ B) (hb : b ∈ B) (hc : c ∈ B) (hm : 2 ≤ m) (hB : B.card ≤ m)
    (hk : 2 ≤ k) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B ∧ b ∉ Z i) :
    |twClosingSum hk Z y c| ≤
      ((m : ℝ) ^ 2 + 2 * m + 3) * (m : ℝ) ^ (k - 2) * Real.sqrt (Fintype.card K : ℝ) := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K (PadicAlgCl 2) (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨F, r, p, hrd, hr, he⟩ := approximate ι hψ hq hy hb hm hB hZ (k - 2) (by omega)
  let i : Fin k := ⟨k - 1, by omega⟩
  let g : K → ℝ := fun x ↦ mask (Z i) x * (quadraticChar K (c - x) : ℝ)
  let f : K → ℝ := fun x ↦ h_raw ι F x (gaussPhase ι ψ ^ (k - 2))
  let v := pathVec Z y (k - 2) (by omega)
  let R := Real.sqrt (Fintype.card K : ℝ)
  have hg : l2Norm g ≤ R := by
    refine Real.sqrt_le_sqrt ?_
    refine (mask_l2_contraction (Z i) (fun x ↦ (quadraticChar K (c - x) : ℝ))).trans ?_
    exact (Finset.sum_le_sum (s := Finset.univ)
      (fun x _ ↦ quadraticChar_sq_le_one (c - x))).trans_eq (by simp)
  have hs : twClosingSum hk Z y c = (∑ x, g x * (v x - f x)) + ∑ x, g x * f x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change g x * v x = _
    ring
  have h₁ : |∑ x, g x * (v x - f x)| ≤ R * (cost m * (m : ℝ) ^ (k - 2)) :=
    (abs_sum_mul_le_l2Norm_mul g (fun x ↦ v x - f x)).trans
      (mul_le_mul hg he (l2Norm_nonneg _) (Real.sqrt_nonneg _))
  have h₂ : |∑ x, g x * f x| ≤ (m : ℝ) * (m : ℝ) ^ (k - 2) * R := by
    obtain ⟨hn, ht, -⟩ := hZ i
    have hx : c ∈ insert y B := Finset.mem_insert_of_mem hc
    obtain ⟨h, hl⟩ := p.curve hrd hy ht hn hx
    have hz : ‖gaussPhase ι ψ ^ (k - 2)‖ = 1 := by rw [norm_pow, norm_gaussPhase hψ, one_pow]
    refine (closing_sum_bound_of_curve hy (ht.trans (Finset.subset_insert y B)) hx
      p.geom.1 p.wt h hl hz).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact_mod_cast Nat.mul_le_mul hB hr
  have hcost : cost m = (m : ℝ) ^ 2 + m + 3 := rfl
  rw [hs]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  unfold R
  rw [hcost]
  ring

/-- The uniform Cauchy–Schwarz bound `|twClosingSum| ≤ q`. -/
theorem abs_twClosingSum_le_card (hq : Fintype.card K % 4 = 1) {k : ℕ} (hk : 2 ≤ k)
    (Z : Fin k → Finset K) (y c : K) :
    |twClosingSum hk Z y c| ≤ (Fintype.card K : ℝ) := by
  unfold twClosingSum
  set u : K → ℝ := fun x => mask (Z ⟨k - 1, by omega⟩) x * (quadraticChar K (c - x) : ℝ)
  set w : K → ℝ := pathVec Z y (k - 2) (by omega)
  have h1 : ∑ x : K, (u x) ^ 2 ≤ (Fintype.card K : ℝ) := by
    calc ∑ x : K, (u x) ^ 2
        ≤ ∑ x : K, (quadraticChar K (c - x) : ℝ) ^ 2 :=
          mask_l2_contraction (Z ⟨k - 1, by omega⟩) (fun x => (quadraticChar K (c - x) : ℝ))
      _ ≤ ∑ _x : K, (1 : ℝ) := Finset.sum_le_sum fun x _ => quadraticChar_sq_le_one (c - x)
      _ = (Fintype.card K : ℝ) := by simp
  have h2 : ∑ x : K, (w x) ^ 2 ≤ (Fintype.card K : ℝ) :=
    pathVec_l2_le hq Z y (k - 2) (by omega)
  have hl1 : l2Norm u ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_le_sqrt h1
  have hl2 : l2Norm w ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_le_sqrt h2
  calc |∑ x : K, u x * w x|
      ≤ l2Norm u * l2Norm w := abs_sum_mul_le_l2Norm_mul u w
    _ ≤ Real.sqrt (Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ) :=
        mul_le_mul hl1 hl2 (l2Norm_nonneg w) (Real.sqrt_nonneg _)
    _ = (Fintype.card K : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)

/-- The constant of the twisted closing estimate with at most four punctures. -/
def twC : ℝ := 27

theorem twC_pos : 0 < twC := by unfold twC; norm_num

/-- **The twisted closing estimate.** If the path starts at `y ∉ {c, 0, 1}`, closes at `c`, and
all masks are nonempty subsets of `{0, 1}`, then `|twClosingSum| ≤ C 4^{k-2} √q`. -/
theorem abs_twClosingSum_le (hq : Fintype.card K % 4 = 1) (h5 : 5 ≤ Fintype.card K)
    {k : ℕ} (hk : 2 ≤ k) (Z : Fin k → Finset K)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ ({0, 1} : Finset K)) {y c : K}
    (hy : y ∉ insert c ({0, 1} : Finset K)) :
    |twClosingSum hk Z y c| ≤ twC * 4 ^ (k - 2) * Real.sqrt (Fintype.card K : ℝ) := by
  have : Fact (ringChar K ≠ 2) := ⟨QuadraticKummer.char_ne_two_of_card_mod_four K hq⟩
  set A : Finset K := insert y (insert c ({0, 1} : Finset K)) with hA
  have hAc : A.card < Fintype.card K := by
    have h1 : A.card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ Finset.card_le_two)))
    omega
  obtain ⟨b, hb⟩ : ∃ b, b ∉ A := by
    by_contra h
    push Not at h
    have : (Finset.univ : Finset K) ⊆ A := fun x _ => h x
    have := Finset.card_le_card this
    rw [Finset.card_univ] at this
    omega
  have hbA : b ∉ insert c ({0, 1} : Finset K) := fun e => hb (Finset.mem_insert_of_mem e)
  have hb01 : b ∉ ({0, 1} : Finset K) := fun e => hbA (Finset.mem_insert_of_mem e)
  have hyb : y ≠ b := fun e => hb (e ▸ Finset.mem_insert_self _ _)
  set B : Finset K := insert b (insert c ({0, 1} : Finset K))
  have hyB : y ∉ B := by
    simp only [B, Finset.mem_insert, not_or]
    exact ⟨hyb, fun e => hy (e ▸ Finset.mem_insert_self _ _),
      fun e => hy (Finset.mem_insert_of_mem (e ▸ Finset.mem_insert_self _ _)),
      fun e => hy (by simp [e])⟩
  have hBc : B.card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ Finset.card_le_two)))
  have h := abs_twClosingSum_le_of_mem hq hyB (Finset.mem_insert_self b _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self c _)) (le_refl _ |>.trans (by norm_num))
    hBc hk (Z := Z) (fun i => ⟨(hZ i).1,
      (hZ i).2.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)),
      fun e => hb01 ((hZ i).2 e)⟩)
  norm_num [twC] at h ⊢
  exact h

end Closing

/-! ## Section 2: the padded word on the projective line -/

section Lift

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Paley.Spectral

/-- The columns `U m_{t₁} U ⋯ m_{t_n} U e_z` of the padded word, up to `q^{-1/2}`. -/
def colVec (z : K) : List (Fin 3) → K → ℝ
  | [] => fun x => (quadraticChar K (x - z) : ℝ)
  | t :: L => convOp (fun x => mask (maskFinset K t) x * colVec z L x)

variable (K) in
/-- The padded affine word `U m_{t₁} U ⋯ m_{t_n} U` on `ℙ¹(K)`. -/
def affWordE (L : List (Fin 3)) : Matrix (Option K) (Option K) ℝ :=
  (L.map fun t => affU K * affMaskDiag K t).prod * affU K

theorem affWordE_cons (t : Fin 3) (L : List (Fin 3)) :
    affWordE K (t :: L) = affU K * affMaskDiag K t * affWordE K L := by
  simp [affWordE, Matrix.mul_assoc]

theorem affWordE_none_left (L : List (Fin 3)) (v : Option K) : affWordE K L none v = 0 := by
  cases L with
  | nil => simp [affWordE, affU]
  | cons t L =>
    rw [affWordE_cons, Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun w _ => by simp [affU]

theorem affWordE_some (hq : Fintype.card K % 4 = 1) :
    ∀ (L : List (Fin 3)) (y z : K),
      affWordE K L (some y) (some z) =
        1 / Real.sqrt (Fintype.card K : ℝ) * colVec z L y
  | [], y, z => by
    simp only [affWordE, List.map_nil, List.prod_nil, Matrix.one_mul, affU, Matrix.of_apply,
      colVec]
    rw [Paley.Basic.quadraticChar_sub_comm hq z y]
  | t :: L, y, z => by
    rw [affWordE_cons, Matrix.mul_apply, Fintype.sum_option]
    simp only [Matrix.mul_diagonal, affMaskDiag, affU, Matrix.of_apply, mul_zero, zero_mul,
      zero_add, affWordE_some hq L, colVec, convOp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Paley.Basic.quadraticChar_sub_comm hq x y]
    simp only [affMaskVal, mask]
    ring

/-- The masks of the path vector read backwards from `t :: L`. -/
def zOf (t : Fin 3) (L : List (Fin 3)) : Fin (L.length + 2) → Finset K :=
  fun i => maskFinset K ((t :: L).getD (L.length + 1 - i) 0)

theorem pathVec_zOf (t : Fin 3) (L : List (Fin 3)) (z : K) :
    ∀ (j : ℕ) (hj : j + 2 ≤ L.length + 2),
      pathVec (zOf t L) z j hj = colVec z ((t :: L).drop (L.length + 1 - j))
  | 0, _ => by
    rw [Nat.sub_zero, List.drop_eq_nil_of_le (by simp)]
    rfl
  | j + 1, hj => by
    have hlt : L.length + 1 - (j + 1) < (t :: L).length := by
      simp only [List.length_cons]; omega
    rw [List.drop_eq_getElem_cons hlt, show L.length + 1 - (j + 1) + 1 = L.length + 1 - j by
      omega, colVec, pathVec, pathVec_zOf t L z j (by omega)]
    congr 2
    funext x
    congr 2
    simp only [zOf, List.getD_eq_getElem _ _ hlt]

theorem colVec_cons_eq (t : Fin 3) (L : List (Fin 3)) (y z : K) :
    colVec z (t :: L) y =
      1 / Real.sqrt (Fintype.card K : ℝ) * twClosingSum (by omega) (zOf t L) z y := by
  rw [colVec, convOp, twClosingSum, pathVec_zOf t L z _ (by omega),
    show L.length + 1 - (L.length + 2 - 2) = 1 by omega, List.drop_one, List.tail_cons]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [zOf, show L.length + 1 - (L.length + 2 - 1) = 0 by omega, List.getD_cons_zero]
  ring

omit [Fintype K] in
theorem zOf_spec (t : Fin 3) (L : List (Fin 3)) (i : Fin (L.length + 2)) :
    (zOf (K := K) t L i).Nonempty ∧ zOf (K := K) t L i ⊆ ({0, 1} : Finset K) := by
  simp only [zOf]
  generalize (t :: L).getD (L.length + 1 - i) 0 = u
  fin_cases u <;> simp [maskFinset]

end Lift

/-! ## Section 3: the twisted trace on the projective line -/

section ProjTrace

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Paley.Spectral Paley.FreeProb.Row5DetRuleAndCenterComplete

/-- The Klein mask with label `f` on `ℙ¹(K)`, zero at `∞`. -/
def liftVal (f : Fin 4) : Option K → ℝ
  | none => 0
  | some x => AppendixAS3.maskFun (fin4ToMask f).1 (fin4ToMask f).2 x

variable (K) in
/-- The diagonal matrix of `liftVal f`. -/
def liftMask (f : Fin 4) : Matrix (Option K) (Option K) ℝ := Matrix.diagonal (liftVal f)

variable (K) in
/-- The permutation matrix of the Möbius map of `π` on `ℙ¹(K)`. -/
def liftPerm (π : Equiv.Perm (Fin 3)) : Matrix (Option K) (Option K) ℝ :=
  Matrix.of fun u v => if pgl2Act (Quartet.permPGL π) v = u then 1 else 0

theorem trace_lift (f : Fin 4) (π : Equiv.Perm (Fin 3)) (L : List (Fin 3)) :
    (liftMask K f * (liftPerm K π * affWordE K L)).trace =
      ∑ y : K, liftVal f (pgl2Act (Quartet.permPGL π) (some y)) *
        affWordE K L (some y) (pgl2Act (Quartet.permPGL π) (some y)) := by
  set a := pgl2Act (Quartet.permPGL (K := K) π)
  set W := affWordE K L
  have h : ∀ v : Option K,
      ∑ u : Option K, liftVal f u * ((if a v = u then (1 : ℝ) else 0) * W v u) =
        liftVal f (a v) * W v (a v) := by
    intro v
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have e1 : ∀ u, (liftMask K f * (liftPerm K π * W)) u u =
      ∑ v, liftVal f u * ((if a v = u then (1 : ℝ) else 0) * W v u) := by
    intro u
    rw [liftMask, Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
    rfl
  rw [Matrix.trace]
  simp only [Matrix.diag]
  rw [Finset.sum_congr rfl fun u _ => e1 u, Finset.sum_comm,
    Finset.sum_congr rfl fun v _ => h v, Fintype.sum_option]
  have h0 : W none (a none) = 0 := affWordE_none_left L _
  rw [h0, mul_zero, zero_add]

/-- The exceptional cut points: the marks and the fixed points of `π`. -/
def excWeight (π : Equiv.Perm (Fin 3)) (y : K) : ℝ :=
  if y = 0 then 1 else if y = 1 then 1 else
    if pgl2Act (Quartet.permPGL π) (some y) = some y then 1 else 0

omit [Fintype K] in
theorem excWeight_nonneg (π : Equiv.Perm (Fin 3)) (y : K) : 0 ≤ excWeight π y := by
  unfold excWeight
  split_ifs <;> norm_num

theorem sum_excWeight_le (π : Equiv.Perm (Fin 3)) (hπ : π ≠ 1) :
    ∑ y : K, excWeight π y ≤ 4 := by
  rw [AppendixAS3.sum_eq_zero_add_sum_units]
  have h0 : excWeight π (0 : K) = 1 := by simp [excWeight]
  have hle : ∀ x : Kˣ, excWeight π (x : K) ≤
      (if x = 1 then 1 else 0) + AppendixAAdmissible.permTorusMat K π x x := by
    intro x
    rw [AppendixAS3.permTorusMat_apply]
    unfold excWeight
    by_cases h1 : x = 1
    · subst h1
      simp only [Units.val_one, one_ne_zero, ↓reduceIte]
      split_ifs <;> norm_num
    · have h1' : (x : K) ≠ 1 := fun e => h1 (Units.val_eq_one.mp e)
      simp only [Units.ne_zero x, h1', h1, ↓reduceIte, zero_add]
      exact le_rfl
  have hs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hle x
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (1 : Kˣ)] at hs
  have h2 := AppendixAS3.sum_permTorusMat_diag_le (K := K) π hπ
  simp only [Finset.mem_univ, ↓reduceIte] at hs
  rw [h0]
  linarith

omit [Fintype K] in
theorem excWeight_eq_one_of_mem {π : Equiv.Perm (Fin 3)} {y z : K}
    (hz : pgl2Act (Quartet.permPGL π) (some y) = some z) (hm : z ∈ insert y ({0, 1} : Finset K)) :
    excWeight π y = 1 := by
  unfold excWeight
  by_cases h0 : y = 0
  · simp [h0]
  by_cases h1 : y = 1
  · simp [h1]
  simp only [h0, h1, ↓reduceIte]
  rcases Finset.mem_insert.mp hm with rfl | hm
  · simp [hz]
  exfalso
  have hmark : AppendixAS3.IsMark (some z) := by
    rw [AppendixAS3.isMark_some_iff_mem_punctures, AppendixASheaf.mem_punctures_iff]
    simpa using hm
  rw [← hz, AppendixAS3.isMark_pgl2Act_iff, AppendixAS3.isMark_some_iff_mem_punctures,
    AppendixASheaf.mem_punctures_iff] at hmark
  tauto

/-- **The twisted trace on `ℙ¹`.** For `π ≠ 1` and nonempty masks, the trace of
`m_f R_π U m_{t₁} U ⋯ m_{t_n} U` with `n ≥ 1` is at most `C 4^{n-1} √q + 4`. -/
theorem abs_trace_lift_le (hq : Fintype.card K % 4 = 1) (h5 : 5 ≤ Fintype.card K) (f : Fin 4)
    {π : Equiv.Perm (Fin 3)} (hπ : π ≠ 1) (t : Fin 3) (L : List (Fin 3)) :
    |(liftMask K f * (liftPerm K π * affWordE K (t :: L))).trace| ≤
      twC * 4 ^ L.length * Real.sqrt (Fintype.card K : ℝ) + 4 := by
  rw [trace_lift]
  set s := Real.sqrt (Fintype.card K : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hss : s * s = (Fintype.card K : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hC : 0 ≤ twC * 4 ^ L.length := mul_nonneg twC_pos.le (by positivity)
  have hy : ∀ y : K,
      |liftVal f (pgl2Act (Quartet.permPGL π) (some y)) *
        affWordE K (t :: L) (some y) (pgl2Act (Quartet.permPGL π) (some y))| ≤
        twC * 4 ^ L.length / s + excWeight π y := by
    intro y
    have he := excWeight_nonneg π y
    rcases ha : pgl2Act (Quartet.permPGL π) (some y) with _ | z
    · simp only [liftVal, zero_mul, abs_zero]
      positivity
    rw [affWordE_some hq, colVec_cons_eq, liftVal, abs_mul]
    have hm := AppendixAS3.abs_maskFun_le (K := K) (fin4ToMask f).1 (fin4ToMask f).2 z
    have hw : |1 / s * (1 / s * twClosingSum (by omega) (zOf t L) z y)| =
        |twClosingSum (by omega) (zOf t L) z y| / (s * s) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / s)]
      field_simp
    rw [hw]
    refine (mul_le_of_le_one_left (by positivity) hm).trans ?_
    by_cases hz : z ∈ insert y ({0, 1} : Finset K)
    · rw [excWeight_eq_one_of_mem ha hz, hss, div_le_iff₀ (by positivity)]
      have := abs_twClosingSum_le_card hq (by omega) (zOf (K := K) t L) z y
      nlinarith [div_nonneg hC hs0.le]
    · have h := abs_twClosingSum_le hq h5 (by omega) (zOf t L) (zOf_spec t L) (c := y) hz
      rw [show L.length + 2 - 2 = L.length by omega] at h
      rw [div_le_iff₀ (by positivity)]
      have e : (twC * 4 ^ L.length / s + excWeight π y) * (s * s) =
          twC * 4 ^ L.length * s + excWeight π y * (s * s) := by
        field_simp
      rw [e]
      nlinarith [mul_nonneg he (mul_nonneg hs0.le hs0.le)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => hy y).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hss]
  have h4 := sum_excWeight_le (K := K) π hπ
  have e : s * s * (twC * 4 ^ L.length / s) = twC * 4 ^ L.length * s := by
    field_simp
  linarith

end ProjTrace

/-! ## Section 4: from the torus to the projective line -/

section TorusTrace

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Paley.Spectral Paley.FreeProb.Row5DetRuleAndCenterComplete
open Paley.Arithmetic.NonRetainedDetSheafPush Paley.Arithmetic.AppendixAAdmissible

theorem liftMask_submatrix (f : Fin 4) :
    (liftMask K f).submatrix torusEmb torusEmb = maskOf K f := by
  rw [liftMask, Matrix.submatrix_diagonal _ _ torusEmb_injective, maskOf, maskMat]
  rfl

theorem liftPerm_submatrix (π : Equiv.Perm (Fin 3)) :
    (liftPerm K π).submatrix torusEmb torusEmb = permTorusMat K π := by
  ext x y
  rfl

theorem affU_submatrix (hq : Fintype.card K % 4 = 1) :
    (affU K).submatrix torusEmb torusEmb = confTorusOp K := by
  ext x y
  rw [Matrix.submatrix_apply, Paley.FreeProb.Row5PunctureAndRuleCombinatorics.confTorusOp_apply hq]
  simp only [torusEmb, affU, Matrix.of_apply]
  rw [Paley.Basic.quadraticChar_sub_comm hq (y : K) (x : K)]

theorem matOpNormLe_liftMask (f : Fin 4) : Quartet.matOpNormLe (liftMask K f) 1 :=
  Quartet.matOpNormLe_diagonal zero_le_one fun u => by
    rcases u with _ | x
    · simp [liftVal]
    · exact AppendixAS3.abs_maskFun_le _ _ x

theorem matOpNormLe_liftPerm (π : Equiv.Perm (Fin 3)) : Quartet.matOpNormLe (liftPerm K π) 1 :=
  matOpNormLe_permProjMat K π

theorem matOpNormLe_affU (hq : Fintype.card K % 4 = 1) : Quartet.matOpNormLe (affU K) 1 :=
  ⟨zero_le_one, fun v => by simpa using Spectral.isL2Contraction_affU hq v⟩

/-- **Twisted cyclic words on the torus.** For `π ≠ 1` and a nonempty list `E` of nonzero masks,
`|Tr(m_f R_π U m_{E₁} ⋯ U m_{E_n} U)| ≤ C 4^n √q + 2n + 12`. -/
theorem abs_trace_twisted_cyc_le (hq : Fintype.card K % 4 = 1) (h5 : 5 ≤ Fintype.card K)
    (f : Fin 4) {π : Equiv.Perm (Fin 3)} (hπ : π ≠ 1) {E : List (Fin 4)} (hE : E ≠ [])
    (hnz : ∀ e ∈ E, e ≠ 0) :
    |(maskOf K f * permTorusMat K π * cyc K E * confTorusOp K).trace| ≤
      twC * 4 ^ E.length * Real.sqrt (Fintype.card K : ℝ) + 2 * E.length + 12 := by
  obtain ⟨e, E', rfl⟩ := List.exists_cons_of_ne_nil hE
  let Lp : List (Matrix (Option K) (Option K) ℝ) :=
    [liftMask K f, liftPerm K π] ++
      ((e :: E').map fun d => affU K * affMaskDiag K (unlab d)) ++ [affU K]
  have hnorm : ∀ A ∈ Lp, Quartet.matOpNormLe A 1 := by
    intro A hA
    simp only [Lp, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false]
      at hA
    rcases hA with ((rfl | rfl) | ⟨d, -, rfl⟩) | rfl
    · exact matOpNormLe_liftMask f
    · exact matOpNormLe_liftPerm π
    · exact matOpNormLe_affLetter hq _
    · exact matOpNormLe_affU hq
  have hsub : (Lp.map fun A => A.submatrix torusEmb torusEmb).prod =
      maskOf K f * permTorusMat K π * cyc K (e :: E') * confTorusOp K := by
    simp only [Lp, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, List.map_map, liftMask_submatrix, liftPerm_submatrix,
      affU_submatrix hq, Matrix.mul_one, cyc]
    have hm : ∀ d ∈ e :: E', ((fun A : Matrix (Option K) (Option K) ℝ =>
        A.submatrix torusEmb torusEmb) ∘ fun d => affU K * affMaskDiag K (unlab d)) d =
        confTorusOp K * maskOf K d := by
      intro d hd
      simp only [Function.comp]
      rw [affLetter_submatrix hq, lab_unlab (hnz d hd)]
    rw [affLetter_submatrix hq, lab_unlab (hnz e List.mem_cons_self),
      List.map_congr_left fun d hd => hm d (List.mem_cons_of_mem e hd)]
  have hprod : Lp.prod = liftMask K f * (liftPerm K π * affWordE K (unlab e :: E'.map unlab)) := by
    simp only [Lp, affWordE, List.map_cons, List.prod_append, List.prod_cons, List.prod_nil,
      List.map_map, Matrix.mul_one, Function.comp_def, Matrix.mul_assoc]
  have hdiff := abs_trace_sub_le_of_near (near_torusProj_mul_torusChain hnorm)
  have htr : (maskOf K f * permTorusMat K π * cyc K (e :: E') * confTorusOp K).trace =
      (torusProj K * torusChain K Lp).trace := by
    rw [← hsub, prod_submatrix_torus, trace_submatrix_torus]
  have hlift := abs_trace_lift_le hq h5 f hπ (unlab e) (E'.map unlab)
  rw [← hprod, List.length_map] at hlift
  have hLlen : Lp.length = E'.length + 4 := by simp [Lp]
  rw [hLlen] at hdiff
  rw [htr]
  have h4 : (4 : ℝ) ^ E'.length ≤ 4 ^ (e :: E').length :=
    pow_le_pow_right₀ (by norm_num) (by simp)
  have hs0 : 0 ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_nonneg _
  have := abs_sub_abs_le_abs_sub (torusProj K * torusChain K Lp).trace Lp.prod.trace
  have hmono := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 twC_pos.le) hs0
  simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hdiff hmono ⊢
  push_cast at hdiff
  linarith

/-- **Twisted normal forms with at least two conference letters.** -/
theorem abs_trace_nfMat_twisted_long (hq : Fintype.card K % 4 = 1) (h5 : 5 ≤ Fintype.card K)
    (nf : DetNormalForm) (hred : ReducedWord nf.confWord) (h2 : 2 ≤ nf.confWord.length)
    (hπ : nf.perm ≠ 1) :
    |(nfMat K nf).trace| ≤
      twC * 4 ^ nf.confWord.length * Real.sqrt (Fintype.card K : ℝ) +
        3 * nf.confWord.length + 12 := by
  obtain ⟨w, m, π⟩ := nf
  simp only at hred h2 hπ ⊢
  obtain ⟨a, w', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (l := w) (by omega))
  have hU := matOpNormLe_confTorusOp (K := K) hq
  have hR := matOpNormLe_permTorusMat K π
  have hN := near_chainMat hq 0 (a :: w') m
  rw [maskOf_zero, Matrix.one_mul, chainMat, AppendixAAdmissible.xorFin4_zero_left] at hN
  have h₁ := abs_trace_sub_le_of_near (hN.mul_right_one hR)
  obtain ⟨E, d, hE, hlen, hnz⟩ := cycList_split a w' m hred
  set a' := actMask π a
  set C := chainMat K a w' m
  have hUC : confTorusOp K * C = cyc K E * (confTorusOp K * maskOf K d) := by
    rw [confTorusOp_mul_chainMat, hE, cyc_append_singleton]
  have e₂ : (maskOf K a * confTorusOp K * C * permTorusMat K π).trace =
      (cyc K E * confTorusOp K * (maskOf K d * maskOf K a') * permTorusMat K π).trace := by
    rw [show maskOf K a * confTorusOp K * C * permTorusMat K π =
        maskOf K a * (confTorusOp K * C * permTorusMat K π) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, Matrix.mul_assoc, permTorusMat_mul_maskOf hq, hUC]
    simp only [Matrix.mul_assoc]
    rfl
  have hCU : Quartet.matOpNormLe (cyc K E * confTorusOp K) 1 := by
    simpa using Quartet.matOpNormLe_mul (matOpNormLe_cyc hq E) hU
  have h₂ := abs_trace_sub_le_of_near
    (((near_maskOf_mul_maskOf (K := K) d a').mul_left_one hCU).mul_right_one hR)
  have e₃ : (cyc K E * confTorusOp K * maskOf K (xorFin4 d a') * permTorusMat K π).trace =
      (maskOf K (xorFin4 d a') * permTorusMat K π * cyc K E * confTorusOp K).trace := by
    rw [show cyc K E * confTorusOp K * maskOf K (xorFin4 d a') * permTorusMat K π =
        (cyc K E * confTorusOp K) * (maskOf K (xorFin4 d a') * permTorusMat K π) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hEne : E ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen h2
    omega
  have h₃ := abs_trace_twisted_cyc_le hq h5 (xorFin4 d a') hπ hEne hnz
  rw [← e₃] at h₃
  rw [e₂] at h₁
  have h4 : (4 : ℝ) ^ E.length ≤ 4 ^ (a :: w').length :=
    pow_le_pow_right₀ (by norm_num) (by simp [hlen])
  have hs0 : 0 ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_nonneg _
  have hmono := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 twC_pos.le) hs0
  have := abs_sub_abs_le_abs_sub
    (confWordMat K (a :: w') * maskOf K m * permTorusMat K π).trace
    (cyc K E * confTorusOp K * (maskOf K d * maskOf K a') * permTorusMat K π).trace
  have := abs_sub_abs_le_abs_sub
    (cyc K E * confTorusOp K * (maskOf K d * maskOf K a') * permTorusMat K π).trace
    (cyc K E * confTorusOp K * maskOf K (xorFin4 d a') * permTorusMat K π).trace
  rw [nfMat]
  simp only [List.length_cons, Nat.cast_add, Nat.cast_one, hlen] at h₁ h₃ hmono ⊢
  linarith

open Paley.FreeProb.Row5PunctureAndRuleCombinatorics (confRem confTorusOp_mul_self
  remBound_confRem)

theorem xorFin4_self (c : Fin 4) : xorFin4 c c = 0 := by
  revert c
  decide

/-- `T_c² = 1` on the torus up to the punctures. -/
theorem near_confLetter_mul_self (hq : Fintype.card K % 4 = 1) (c : Fin 4) :
    Near (confLetter K c * confLetter K c) 1 4 := by
  have hU := matOpNormLe_confTorusOp (K := K) hq
  have hM := matOpNormLe_maskOf (K := K) c
  have hcc : Near (maskOf K c * maskOf K c) 1 1 := by
    simpa [xorFin4_self, maskOf_zero] using near_maskOf_mul_maskOf (K := K) c c
  have h₁ : Near (maskOf K c * confTorusOp K * (maskOf K c * maskOf K c) *
      (confTorusOp K * maskOf K c)) (maskOf K c * confTorusOp K * 1 *
      (confTorusOp K * maskOf K c)) 1 :=
    (hcc.mul_left_one (by simpa using Quartet.matOpNormLe_mul hM hU)).mul_right_one
      (by simpa using Quartet.matOpNormLe_mul hU hM)
  have h₂ : Near (maskOf K c * (confTorusOp K * confTorusOp K) * maskOf K c)
      (maskOf K c * maskOf K c) 2 := by
    rw [Near, confTorusOp_mul_self hq, show maskOf K c * (1 - confRem K) * maskOf K c -
        maskOf K c * maskOf K c = -(maskOf K c * confRem K * maskOf K c) by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        abel]
    simpa using (((remBound_confRem hq).mul_left hM).mul_right hM).neg
  refine (Near.eq_trans ?_ (h₁.trans (Near.eq_trans ?_ (h₂.trans hcc)))).mono (by norm_num)
  · simp only [confLetter, Matrix.mul_assoc]
  · simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem exists_good_letter (a m : Fin 4) (π : Equiv.Perm (Fin 3)) :
    ∃ c : Fin 4, c ≠ a ∧ xorFin4 m (actConf π c) ≠ a := by
  by_contra h
  push Not at h
  have hinj : Function.Injective fun c => xorFin4 m (actConf π c) :=
    (xorFin4_injective' m).comp (actConf_injective' π)
  have hd : ∀ a : Fin 4, a + 1 ≠ a ∧ a + 2 ≠ a ∧ a + 1 ≠ a + 2 := by decide
  obtain ⟨h1, h2, h12⟩ := hd a
  exact h12 (hinj ((h _ h1).trans (h _ h2).symm))

/-- **Twisted normal forms with one conference letter.** Inserting `T_c² = 1` with a suitable
`c` turns `T_a m R_π` into the reduced three-letter word `T_c T_a T_b m R_π`. -/
theorem abs_trace_nfMat_twisted_one (hq : Fintype.card K % 4 = 1) (h5 : 5 ≤ Fintype.card K)
    (a m : Fin 4) {π : Equiv.Perm (Fin 3)} (hπ : π ≠ 1) :
    |(nfMat K ⟨[a], m, π⟩).trace| ≤
      twC * 4 ^ 3 * Real.sqrt (Fintype.card K : ℝ) + 47 := by
  obtain ⟨c, hca, hb⟩ := exists_good_letter a m π
  set c' := actConf π c
  set b := xorFin4 m c'
  set X := nfMat K ⟨[a], m, π⟩
  have hR := matOpNormLe_permTorusMat K π
  have hT (e : Fin 4) := matOpNormLe_confLetter hq (K := K) e
  have hM := matOpNormLe_maskOf (K := K) m
  have hX : Quartet.matOpNormLe X 1 := matOpNormLe_nfMat hq _
  have s₁ : Near (confLetter K c * confLetter K c * X) X 4 := by
    simpa using (near_confLetter_mul_self hq c).mul_right_one hX
  have e₁ : (confLetter K c * confLetter K c * X).trace =
      (confLetter K c * confLetter K a * maskOf K m *
        (permTorusMat K π * confLetter K c)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [X, nfMat, confWordMat, Matrix.mul_one, Matrix.mul_assoc]
  have hL : Quartet.matOpNormLe (confLetter K c * confLetter K a * maskOf K m) 1 := by
    simpa using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul (hT c) (hT a)) hM
  have s₂ := (conjGood_all hq π c).mul_left_one hL
  have s₃ : Near (confLetter K c * confLetter K a * (maskOf K m * confLetter K c') *
      permTorusMat K π) (confLetter K c * confLetter K a * (confLetter K b * maskOf K m) *
      permTorusMat K π) 2 :=
    ((near_maskOf_mul_confLetter hq m c').mul_left_one
      (by simpa using Quartet.matOpNormLe_mul (hT c) (hT a))).mul_right_one hR
  have e₃ : confLetter K c * confLetter K a * (confLetter K b * maskOf K m) *
      permTorusMat K π = nfMat K ⟨[c, a, b], m, π⟩ := by
    simp only [nfMat, confWordMat, Matrix.mul_one, Matrix.mul_assoc]
  have hred : ReducedWord [c, a, b] := by
    simp only [ReducedWord, List.head?_cons, List.head?_nil, ne_eq, Option.some.injEq,
      reduceCtorEq, not_false_eq_true, and_true]
    exact ⟨fun e => hca e.symm, hb⟩
  have h₄ := abs_trace_nfMat_twisted_long hq h5 ⟨[c, a, b], m, π⟩ hred (by simp) hπ
  have t₁ := abs_trace_sub_le_of_near s₁
  have t₂ := abs_trace_sub_le_of_near s₂
  have t₃ := abs_trace_sub_le_of_near s₃
  rw [e₁] at t₁
  rw [e₃] at t₃
  have q₁ : (confLetter K c * confLetter K a * maskOf K m *
      (confLetter K (actConf π c) * permTorusMat K π)).trace =
      (confLetter K c * confLetter K a * (maskOf K m * confLetter K c') *
        permTorusMat K π).trace := by
    simp only [Matrix.mul_assoc]
    rfl
  rw [q₁] at t₂
  simp only [List.length_cons, List.length_nil] at h₄
  norm_num at h₄
  have := abs_sub_abs_le_abs_sub X.trace (confLetter K c * confLetter K c * X).trace
  have := abs_sub_abs_le_abs_sub (confLetter K c * confLetter K c * X).trace
    (confLetter K c * confLetter K a * (maskOf K m * confLetter K c') * permTorusMat K π).trace
  have := abs_sub_abs_le_abs_sub
    (confLetter K c * confLetter K a * (maskOf K m * confLetter K c') * permTorusMat K π).trace
    (nfMat K ⟨[c, a, b], m, π⟩).trace
  rw [abs_sub_comm] at t₁
  rw [e₁] at *
  linarith

/-- **Every twisted normal form with a conference letter.** -/
theorem abs_trace_nfMat_twisted_le (hq : Fintype.card K % 4 = 1) (h5 : 5 ≤ Fintype.card K)
    (nf : DetNormalForm) (hred : ReducedWord nf.confWord) (hw : nf.confWord ≠ [])
    (hπ : nf.perm ≠ 1) :
    |(nfMat K nf).trace| ≤
      twC * 4 ^ (nf.confWord.length + 2) * Real.sqrt (Fintype.card K : ℝ) +
        3 * nf.confWord.length + 47 := by
  have hs0 : 0 ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_nonneg _
  have hC := twC_pos
  obtain ⟨w, m, π⟩ := nf
  simp only at hred hw hπ ⊢
  have hlen : 1 ≤ w.length := List.length_pos_iff.mpr hw
  rcases Nat.lt_or_ge w.length 2 with h1 | h2
  · obtain ⟨a, rfl⟩ : ∃ a, w = [a] := by
      rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
      · simp at hw
      · exact ⟨a, rfl⟩
      · simp at h1
    have h := abs_trace_nfMat_twisted_one hq h5 a m hπ
    simp only [List.length_cons, List.length_nil]
    norm_num
    linarith
  · have h := abs_trace_nfMat_twisted_long hq h5 ⟨w, m, π⟩ hred h2 hπ
    have h4 : (4 : ℝ) ^ w.length ≤ 4 ^ (w.length + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hmono := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hC.le) hs0
    simp only at h
    linarith

end TorusTrace

/-! ## Section 5: the twisted non-retained paths and Row 5 -/

section Paths

open Paley.FreeProb.Row5DetRuleAndCenterComplete Paley.Arithmetic.NonRetainedDetSheafPush
open Paley.Arithmetic.AppendixAAdmissible Paley.FreeProb.Row5SineDiagonalization

/-- **The twisted half of `lem:rule`, unconditionally.** A deterministic path whose normal form
has a conference letter and a nontrivial mark permutation has normalized torus trace at most
`(32 C + 72) 4^{|g|} / √p`, where `C` is the twisted closing constant. -/
theorem abs_openPathNormTrace_le_of_twisted (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (hp13 : 13 ≤ p) (g : List DetLetter) (hperm : (detNormalForm g).perm ≠ 1)
    (hw : (detNormalForm g).confWord ≠ []) :
    |openPathNormTrace (ZMod p) (card_zmod_mod_four p hp) (g.map OpenLetter.det)| ≤
      (32 * twC + 72) * 4 ^ g.length / Real.sqrt p := by
  have hq := card_zmod_mod_four p hp
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have h5 : 5 ≤ Fintype.card (ZMod p) := by omega
  have hnf := abs_trace_nfMat_twisted_le hq h5 (detNormalForm g) (detNormalForm_reduced g) hw
    hperm
  have hnear := abs_trace_sub_le_of_near (near_evalDetPath_nfMat hq g)
  have hwl := length_detNormalForm_confWord_le g
  have hwR : ((detNormalForm g).confWord.length : ℝ) ≤ g.length := by exact_mod_cast hwl
  have h4 : (4 : ℝ) ^ ((detNormalForm g).confWord.length + 2) ≤ 16 * 4 ^ g.length := by
    rw [pow_add]
    norm_num
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hwl) (by norm_num)
  rw [hcard] at hnf
  have hC := twC_pos
  have hs0 : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have h34 : (3 : ℝ) ^ g.length ≤ 4 ^ g.length :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hk2 : ((g.length : ℝ)) ^ 2 ≤ 4 ^ g.length :=
    (by exact_mod_cast nat_sq_le_three_pow _ : ((g.length : ℝ)) ^ 2 ≤ 3 ^ g.length).trans h34
  have hk1 : (g.length : ℝ) ≤ 4 ^ g.length := by
    exact_mod_cast (Nat.lt_pow_self (n := g.length) (show 1 < 4 by norm_num)).le
  have hk0 : (1 : ℝ) ≤ 4 ^ g.length := one_le_pow₀ (by norm_num)
  have hT : |(evalOpenPath (ZMod p) hq (g.map OpenLetter.det)).trace| ≤
      (16 * twC * 4 ^ g.length) * Real.sqrt p + 72 * 4 ^ g.length := by
    have := abs_sub_abs_le_abs_sub (evalOpenPath (ZMod p) hq (g.map OpenLetter.det)).trace
      (nfMat (ZMod p) (detNormalForm g)).trace
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hC.le) hs0
    nlinarith
  have := abs_div_card_units_le hp13 (by positivity) (by positivity) hT
  rw [openPathNormTrace]
  refine this.trans (le_of_eq ?_)
  ring

/-- **`TwistedNonRetainedDetTraceStmt`, unconditionally.** -/
theorem twistedNonRetainedDetTraceStmt_unconditional : TwistedNonRetainedDetTraceStmt :=
  ⟨32 * twC + 72, 4, by have := twC_pos; positivity, by norm_num,
    fun p _ hp hp13 g _ hperm hw => abs_openPathNormTrace_le_of_twisted p hp hp13 g hperm hw⟩

/-- **`lem:rule` for the non-retained deterministic paths, unconditionally.** -/
theorem nonRetainedDetTraceStmt_unconditional : NonRetainedDetTraceStmt :=
  nonRetainedDetTraceStmt_of_twisted twistedNonRetainedDetTraceStmt_unconditional

/-- **Row 5 (`0.68634297`) from `lem:marginal` and `thm:open` alone.** -/
theorem paleyCliqueConst_lt_c68634297_of_marginal_and_open
    (hmarg : Paley.Mellin.MellinMarginalStmt)
    (hopen : Paley.FreeProb.Rows6To23.OpenWordCancellationStmt) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c68634297_of_marginal_open_twisted hmarg hopen
    twistedNonRetainedDetTraceStmt_unconditional

end Paths

end Paley.Arithmetic.TwistedNonRetainedClosing
