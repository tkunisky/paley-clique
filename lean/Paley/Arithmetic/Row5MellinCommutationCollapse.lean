/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5UnifiedClosureAndResidual
import all Paley.Arithmetic.Row5PureCovariantMarginalClosure
import Mathlib.Tactic

/-!
# Merging Mellin letters across quadratic masks and inversions

The full torus includes the trivial and quadratic characters. Both obey the same
product formula, so the constant summand is the full identity.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5MellinCommutationCollapsePush

open Paley.FreeProb Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed
open Row5TwoUCollapse AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics AppendixAColumnL2 AppendixAL2
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Row5EvenInversionAndPureCovariantClosure Row5PureCovariantMarginalClosure
open Row5UnifiedClosureAndResidualPush

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)

private theorem char_ext {A B : Matrix Kˣ Kˣ ℝ}
    (h : ∀ (η : MulChar K ℂ) (x : Kˣ),
      ∑ y, (A x y : ℂ) * η (y : K) = ∑ y, (B x y : ℂ) * η (y : K)) : A = B := by
  let _ := mulCharFintype K
  ext x z
  have recover (M : Matrix Kˣ Kˣ ℝ) :
      ∑ η : MulChar K ℂ, (∑ y, (M x y : ℂ) * η (y : K)) * η ((z⁻¹ : Kˣ) : K) =
        (M x z : ℂ) * (Fintype.card Kˣ : ℂ) := by
    simp only [Finset.sum_mul, mul_assoc, ← map_mul, ← Units.val_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, orthog, mul_inv_eq_one, mul_ite, mul_zero]
    simp
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (show (Fintype.card Kˣ : ℂ) ≠ 0 by positivity)
  simp_rw [← recover, h]

theorem mellinMat_mul_invPerm (a b : ℕ) :
    mellinOp K hq a b * permTorusMat K permRj =
      permTorusMat K permRj * mellinOp K hq a b := by
  ext x z
  rw [mul_permRj_apply, permRj_mul_apply, AppendixASheaf.mellinOp_apply,
    AppendixASheaf.mellinOp_apply, ← mellinKernel_inv hq a b (x * (z⁻¹)⁻¹)]
  congr 1
  rw [mul_inv_rev, inv_inv, mul_comm]

theorem mask_d0_mul_mellinMat (a b : ℕ) :
    maskMat K true false * mellinOp K hq a b =
      mellinOp K hq b a * maskMat K true false := by
  rw [← d0_mellinOp_d0 hq a b, Matrix.mul_assoc _ (maskMat K true false),
    maskMat_d0_mul_self, Matrix.mul_one]

private theorem couple_nodup (p r : Pair) : (couple p r).Nodup := by
  unfold couple
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    apply List.Nodup.map_on _ List.nodup_range
    simp only [List.mem_range, Prod.mk.injEq]
    intros
    omega
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj hij x hx hy
    simp only [List.mem_map] at hx hy
    obtain ⟨k, _, rfl⟩ := hx
    obtain ⟨l, _, he⟩ := hy
    simp only [List.mem_range, Prod.mk.injEq] at hi hj he
    omega

def degrees (p r : Pair) : Finset Pair := (couple p r).toFinset

private theorem zero_mem (p r : Pair) : (0, 0) ∈ degrees p r ↔ p = r := by
  simp only [degrees, List.mem_toFinset, couple, List.mem_flatMap, List.mem_range,
    List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, hj, h, e⟩
    exact Prod.ext (by omega) (by omega)
  · rintro rfl
    exact ⟨p.1, by omega, p.2, by omega, by omega, by omega⟩

private theorem zero_op : mellinOp K hq 0 0 = 1 := by
  apply char_ext
  intro η x
  rw [mellin_action, one_action]
  simp [mellinMult]

private theorem product_sum (p r : Pair) :
    mellinOp K hq p.1 p.2 * mellinOp K hq r.1 r.2 =
      ∑ s ∈ degrees p r, mellinOp K hq s.1 s.2 := by
  apply char_ext
  intro η x
  simp only [Matrix.mul_apply, Matrix.sum_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := degrees p r)]
  simp_rw [← Finset.mul_sum, mellin_action,
    mul_left_comm _ (mellinMult K hq r.1 r.2 η : ℂ), ← Finset.mul_sum, mellin_action]
  rw [← mul_assoc, mul_comm (mellinMult K hq r.1 r.2 η : ℂ), ← Finset.sum_mul]
  exact congrArg (· * η (x : K)) ((mult_couple hq η p r).trans
    (List.sum_toFinset (mult hq η) (couple_nodup p r)).symm)

theorem mellinMat_mul_mellinMat_clebschGordan (p r : Pair) :
    mellinOp K hq p.1 p.2 * mellinOp K hq r.1 r.2 =
      (∑ s ∈ (degrees p r).erase (0, 0), mellinOp K hq s.1 s.2) +
        if p = r then 1 else 0 := by
  rw [product_sum]
  split_ifs with h
  · rw [← zero_op hq]
    exact (Finset.sum_erase_add _ _ ((zero_mem p r).mpr h)).symm
  · rw [Finset.erase_eq_of_notMem (mt (zero_mem p r).mp h), add_zero]

/-- The remainder vanishes even on the two exceptional characters. -/
theorem exceptional_defect (p r : Pair) :
    let D := mellinOp K hq p.1 p.2 * mellinOp K hq r.1 r.2 -
      ((∑ s ∈ (degrees p r).erase (0, 0), mellinOp K hq s.1 s.2) +
        if p = r then 1 else 0)
    D.rank = 0 ∧ TraceDefect D 0 := by
  simp only [mellinMat_mul_mellinMat_clebschGordan, sub_self]
  exact ⟨Matrix.rank_zero, TraceDefect.zero⟩

def BridgeLetter (s : OpenLetter) : Prop :=
  s = .det (.mask true false) ∨ s = .det (.perm permRj) ∨
    s = .det (.mask false false) ∨ s = .det (.perm 1)

def across : OpenPath → Pair → Pair
  | [], r => r
  | .det (.mask true false) :: g, r => (across g r).swap
  | _ :: g, r => across g r

private theorem bridge_mul (g : OpenPath) (hg : ∀ s ∈ g, BridgeLetter s) (r : Pair) :
    evalOpenPath K hq g * mellinOp K hq r.1 r.2 =
      mellinOp K hq (across g r).1 (across g r).2 * evalOpenPath K hq g := by
  induction g with
  | nil => simp [evalOpenPath, across]
  | cons s g ih =>
    obtain ⟨hs, ht⟩ := List.forall_mem_cons.mp hg
    rw [evalOpenPath, Matrix.mul_assoc, ih ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rcases hs with rfl | rfl | rfl | rfl
    · exact congrArg (· * _) (mask_d0_mul_mellinMat hq _ _)
    · exact congrArg (· * _) (mellinMat_mul_invPerm hq _ _).symm
    · simp [evalOpenLetter, evalDetLetter, Row5RuleAndCenterClosing.maskMat_false_false,
        across]
    · simp [evalOpenLetter, evalDetLetter, AppendixAS3.permTorusMat_one_eq, across]

abbrev letter (p : Pair) := OpenLetter.mellin p.1 p.2

def merged (s : Pair) (u : OpenPath) : OpenPath :=
  if s = (0, 0) then u else letter s :: u

private theorem eval_merged (s : Pair) (u : OpenPath) :
    evalOpenPath K hq (merged s u) = mellinOp K hq s.1 s.2 * evalOpenPath K hq u := by
  unfold merged
  split_ifs with h
  · subst s
    rw [zero_op, Matrix.one_mul]
  · rfl

theorem trace_merge (p r : Pair) (g u : OpenPath) (hg : ∀ s ∈ g, BridgeLetter s) :
    openPathNormTrace K hq (letter p :: (g ++ letter r :: u)) =
      ∑ s ∈ degrees p (across g r), openPathNormTrace K hq (merged s (g ++ u)) := by
  simp only [openPathNormTrace, eval_merged, evalOpenPath_append, evalOpenPath, letter,
    evalOpenLetter]
  rw [← Matrix.mul_assoc (evalOpenPath K hq g), bridge_mul hq g hg, Matrix.mul_assoc,
    ← Matrix.mul_assoc, product_sum, Finset.sum_mul, Matrix.trace_sum, Finset.sum_div]

private theorem complexity_across (g : OpenPath) (r : Pair) :
    (letter (across g r)).complexity = (letter r).complexity := by
  induction g with
  | nil => rfl
  | cons s g ih =>
    rw [← ih]
    by_cases h : s = .det (.mask true false)
    · subst s
      exact Nat.add_comm _ _
    · simp [across]

private theorem complexity_bound (p r : Pair) (g u : OpenPath) {s : Pair}
    (hs : s ∈ degrees p (across g r)) :
    wordComplexity (merged s (g ++ u)) ≤
      wordComplexity (letter p :: (g ++ letter r :: u)) := by
  have h : (letter s).complexity ≤
      (letter p).complexity + (letter (across g r)).complexity := by
    simp only [degrees, List.mem_toFinset, couple, List.mem_flatMap, List.mem_map] at hs
    obtain ⟨i, _, j, _, rfl⟩ := hs
    have axis (a b k : ℕ) :
        (if 0 < a + b - 2 * k then a + b - 2 * k + 1 else 0) ≤
          (if 0 < a then a + 1 else 0) + (if 0 < b then b + 1 else 0) := by
      split_ifs <;> omega
    simp only [OpenLetter.complexity]
    rw [add_add_add_comm]
    exact Nat.add_le_add (axis _ _ i) (axis _ _ j)
  rw [complexity_across] at h
  unfold merged
  split <;> simp only [wordComplexity_cons, wordComplexity_append] <;> omega

private theorem degree_count (p r : Pair) (g u : OpenPath) :
    (degrees p (across g r)).card ≤
      2 ^ wordComplexity (letter p :: (g ++ letter r :: u)) := by
  have h : (couple p (across g r)).length ≤ 2 ^ (p.1 + p.2) := by
    unfold couple
    rw [pow_add, mul_comm]
    refine (flat_length _ _ (2 ^ p.2) ?_).trans (Nat.mul_le_mul_left _ ?_)
    · intro i
      rw [List.length_map, List.length_range]
      exact le_trans (Nat.succ_le_succ (min_le_left _ _)) Nat.lt_two_pow_self
    · rw [List.length_range]
      exact le_trans (Nat.succ_le_succ (min_le_left _ _)) Nat.lt_two_pow_self
  rw [degrees, List.toFinset_card_of_nodup (couple_nodup _ _)]
  refine h.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [wordComplexity_cons]
  simp only [OpenLetter.complexity]
  split_ifs <;> omega

theorem abs_perm_trace (g : List DetLetter) (hg : IsMaskPermList g) (hp : gapPerm g ≠ 1) :
    |openPathNormTrace K hq (g.map OpenLetter.det)| ≤ 2 / (Fintype.card Kˣ : ℝ) := by
  have h := permSupported_evalOpenPath hq g hg
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos, Matrix.trace]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans (Finset.sum_le_sum ?_) (AppendixAS3.sum_permTorusMat_diag_le (gapPerm g) hp))
  intro x _
  rw [Matrix.diag_apply, AppendixAS3.permTorusMat_apply]
  split_ifs with he
  · exact h.2 x x
  · rw [not_ne_iff.mp (mt (h.1 x x) he), abs_zero]

private theorem one_conf (g : List DetLetter) (hg : IsMaskPermList g) :
    |openPathNormTrace K hq (.det .confStep :: g.map OpenLetter.det)| ≤
      1 / Real.sqrt (Fintype.card K) := by
  have h := permSupported_evalOpenPath hq g hg
  let M := evalOpenPath K hq (g.map OpenLetter.det)
  have hb (x : Kˣ) : |(confTorusOp K * M) x x| ≤ (Real.sqrt (Fintype.card K))⁻¹ := by
    rw [Matrix.mul_apply]
    by_cases he : ∃ y, M y x ≠ 0
    · obtain ⟨y, hy⟩ := he
      rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _) ?_, abs_mul]
      · exact (mul_le_of_le_one_right (abs_nonneg _) (h.2 x y)).trans
          (abs_confTorusOp_le hq x y)
      intro z _ hz
      have hz' : M z x = 0 := by
        by_contra hn
        exact hz (Units.ext (Option.some.inj ((h.1 x z hn).symm.trans (h.1 x y hy))))
      rw [hz', mul_zero]
    · push Not at he
      simp [he]
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos, one_div,
    div_le_iff₀ card_units_real_pos, Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => hb x).trans ?_)
  simp [mul_comm]

def Elementary (w : OpenPath) : Prop :=
  (∃ (s : Pair) (g : List DetLetter), IsMaskPermList g ∧ gapPerm g ≠ 1 ∧
    w = merged s (g.map OpenLetter.det)) ∨
  (∃ g : List DetLetter, IsMaskPermList g ∧ w = .det .confStep :: g.map OpenLetter.det)

private theorem elementary_bound : Bounded64 3 Elementary := by
  rintro w (⟨s, g, hg, hp, rfl⟩ | ⟨g, hg, rfl⟩) F _ _ _ hq
  · have h := abs_openPathNormTrace_mellin_maskPerm_le hq [] g s.1 s.2
      (by simpa using hg) (by simpa using hp)
    simp only [List.map_nil, List.nil_append, List.singleton_append] at h
    rw [openPathNormTrace, eval_merged]
    refine h.trans ?_
    rw [mul_div_right_comm]
    refine (mul_le_mul_of_nonneg_right (two_div_sqrt_card_units_le hq)
      (by positivity)).trans ?_
    rw [← mul_div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (mellin_factor_le_sixtyFour _ _).trans (pow_le_pow_right₀ (by norm_num) ?_)
    unfold merged
    split_ifs with hs
    · subst s
      exact Nat.zero_le _
    · rw [wordComplexity_cons]
      exact Nat.le_add_right _ _
  · refine (one_conf hq g hg).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

def MergeTarget (w : OpenPath) : Prop :=
  RotClosure Elementary w ∨ IsKnownClosedMellinOnlyPath w ∨ IsMarginalMellinOnlyPath w ∨
    IsTwoUCollapsedShape w ∨ IsWave55ClosedPath w

private theorem target_bound (hm : Mellin.MellinMarginalStmt) :
    OpenWordCancellationOn MergeTarget :=
  openWordCancellationOn_or (elementary_bound.rot.openWordCancellationOn (by norm_num))
    (openWordCancellationOn_or openWordCancellationOn_knownClosed
      (openWordCancellationOn_or (openWordCancellationOn_marginal hm)
        (openWordCancellationOn_or openWordCancellationOn_twoUCollapsed
          (openWordCancellationOn_wave55 hm))))

def MergeShape (P : OpenPath → Prop) (w : OpenPath) : Prop :=
  ∃ (p r : Pair) (g u : OpenPath), w = letter p :: (g ++ letter r :: u) ∧
    g ≠ [] ∧ (∀ s ∈ g, BridgeLetter s) ∧
      ∀ s ∈ degrees p (across g r), P (merged s (g ++ u))

def IsMellinMergeClosedPath := RotClosure (MergeShape MergeTarget)

/-- A family with constants C and B gives a merged family with constants C and 2B. -/
theorem cancellation_merge {P : OpenPath → Prop} (h : OpenWordCancellationOn P) :
    OpenWordCancellationOn (RotClosure (MergeShape P)) := by
  apply openWordCancellationOn_rotClosure
  obtain ⟨C, B, hc, hb, hall⟩ := h
  refine ⟨C, 2 * B, hc, by linarith, ?_⟩
  rintro w ⟨p, r, g, u, rfl, -, hg, ht⟩ F _ _ _ hq hchar
  let L := wordComplexity (letter p :: (g ++ letter r :: u))
  rw [trace_merge hq p r g u hg]
  have hB : 0 ≤ B := by linarith
  have hbnd (s) (hs : s ∈ degrees p (across g r)) :
      |openPathNormTrace F hq (merged s (g ++ u))| ≤
        C * B ^ L / Real.sqrt (Fintype.card F) :=
    (hall _ (ht s hs) F hq hchar).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb
        (complexity_bound p r g u hs)) hc.le) (by positivity))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hbnd).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hn : ((degrees p (across g r)).card : ℝ) ≤ 2 ^ L := by
    exact_mod_cast degree_count p r g u
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans (le_of_eq ?_)
  rw [mul_pow]
  dsimp only [L]
  ring

theorem openWordCancellationOn_mellinMerge (hm : Mellin.MellinMarginalStmt) :
    OpenWordCancellationOn IsMellinMergeClosedPath :=
  cancellation_merge (target_bound hm)

abbrev cycleGap : List DetLetter := [.perm permRj, .perm permRr]

private theorem cycle_mask : IsMaskPermList cycleGap := by
  simp [IsMaskPermList]

private theorem cycle_perm : gapPerm cycleGap ≠ 1 := by decide

theorem minWitness_closed : IsMellinMergeClosedPath shortCycle := by
  refine ⟨[.mellin 1 0, .det (.perm permRr)], [.mellin 1 0, .det (.perm permRj)], rfl,
    (1, 0), (1, 0), [.det (.perm permRj)], [.det (.perm permRr)], rfl, by simp, ?_, ?_⟩
  · simp [BridgeLetter]
  · intro s _
    exact .inl (RotClosure.self (.inl ⟨s, cycleGap, cycle_mask, cycle_perm, rfl⟩))

theorem minWitness_trace :
    openPathNormTrace K hq shortCycle =
      openPathNormTrace K hq (.mellin 2 0 :: cycleGap.map OpenLetter.det) +
        openPathNormTrace K hq (cycleGap.map OpenLetter.det) := by
  rw [show shortCycle = [OpenLetter.mellin 1 0, .det (.perm permRr)] ++
    [.mellin 1 0, .det (.perm permRj)] from rfl, openPathNormTrace_append_comm]
  simp only [openPathNormTrace, List.cons_append, List.nil_append, cycleGap, List.map_cons,
    List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  rw [← Matrix.mul_assoc (permTorusMat K permRj), ← mellinMat_mul_invPerm,
    Matrix.mul_assoc, ← Matrix.mul_assoc,
    sub_eq_iff_eq_add.mp (mellinOp_two_zero hq).symm,
    Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, add_div]

/-- The three-cycle samples the kernel on the quadratic map x ↦ x(1-x).
The missing point x = 1 maps outside the torus. -/
theorem cycle_trace_kernel (a b : ℕ) :
    (mellinOp K hq a b * evalOpenPath K hq (cycleGap.map OpenLetter.det)).trace =
      ∑ x : Kˣ, if hx : x ≠ 1 then AppendixASheaf.mellinKernel K hq a b
        (x * unitOneSub hx) else 0 := by
  simp only [cycleGap, List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter,
    evalDetLetter, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  split_ifs with hx
  · rw [sum_mul_permTorusMat_of_eq _ _ (pgl2Act_permRr_unit hx), mul_permRj_apply,
      AppendixASheaf.mellinOp_apply, inv_inv]
  · obtain rfl := not_ne_iff.mp hx
    exact sum_mul_permTorusMat_of_ne _ _ pgl2Act_permRr_one_ne

theorem abs_openPathNormTrace_minWitness_of_trace_le {C : ℝ}
    (h : |(mellinOp K hq 2 0 * evalOpenPath K hq (cycleGap.map OpenLetter.det)).trace| ≤ C) :
    |openPathNormTrace K hq shortCycle| ≤ (C + 2) / ((Fintype.card K : ℝ) - 1) := by
  rw [minWitness_trace, ← card_units_real hq, add_div]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_perm_trace hq _ cycle_mask cycle_perm))
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem abs_openPathNormTrace_minWitness_le :
    |openPathNormTrace K hq shortCycle| ≤
      6 / Real.sqrt ((Fintype.card K : ℝ) - 1) + 2 / ((Fintype.card K : ℝ) - 1) := by
  rw [minWitness_trace, ← card_units_real hq]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_perm_trace hq _ cycle_mask cycle_perm))
  have h := abs_openPathNormTrace_mellin_maskPerm_le hq [] cycleGap 2 0
    (by simpa using cycle_mask) (by simpa using cycle_perm)
  norm_num at h
  exact h

def IsPostWave55GResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave55ResidualMellinOnlyPath w ∧ ¬ IsMellinMergeClosedPath w

theorem minWitness_removed : ¬ IsPostWave55GResidualMellinOnlyPath shortCycle :=
  fun h => h.2 minWitness_closed

theorem cliqueBound_c68634297_of_marginal_and_postWave55GResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave55GResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  apply cliqueBound_c68634297_of_marginal_and_postWave55Residual hmarg
  refine (openWordCancellationOn_or (openWordCancellationOn_mellinMerge hmarg)
    hres).mono fun w hw => ?_
  by_cases h : IsMellinMergeClosedPath w
  · exact .inl h
  · exact .inr ⟨hw, h⟩

theorem cliqueBound_c68634297_of_marginal_and_postWave55GResidual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave55GResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr
    (cliqueBound_c68634297_of_marginal_and_postWave55GResidual hmarg hres)

private theorem first_two {w : OpenPath} (h : MergeShape MergeTarget w) :
    ∃ (p : Pair) (s : OpenLetter) (v : OpenPath), w = letter p :: s :: v ∧ BridgeLetter s := by
  obtain ⟨p, r, _ | ⟨s, g⟩, u, rfl, hn, hg, _⟩ := h
  · exact absurd rfl hn
  · exact ⟨p, s, _, rfl, hg _ List.mem_cons_self⟩

theorem cycleWitnessPath_postWave55G :
    IsMellinOnlyPath cycleWitnessPath ∧ AdmissibleOpenPath cycleWitnessPath ∧
      IsPostWave55GResidualMellinOnlyPath cycleWitnessPath := by
  obtain ⟨hm, ha, hr⟩ := cycleWitnessPath_postWave55
  refine ⟨hm, ha, hr, ?_⟩
  intro hs
  rcases rotClosure_seven hs with h | h | h | h | h | h | h <;>
    have he := first_two h <;> simp [letter, BridgeLetter] at he

end Paley.Arithmetic.Row5MellinCommutationCollapsePush
