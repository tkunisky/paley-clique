/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5EvenInversionAndPureCovariantClosure
public import Paley.FreeProb.AmalgamatedCenteringBookkeeping
import Mathlib.Tactic

/-!
# Pure covariant words on the torus

Read the shifts from right to left. A quadratic twist interchanges the two Mellin axes,
and either shift reverses the Jacobi phase. The trace includes the exceptional characters.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5PureCovariantMarginalClosure

open Paley.FreeProb AppendixAAdmissible AppendixAL2 AppendixAMellinStep AppendixAColumnL2
open Row5OddInversionCovarianceClosure Row5EvenInversionAndPureCovariantClosure
open Paley.FreeProb.Row5FromMellinOnlyOpenWord
open MellinOnlyPathClassification Polynomial.Chebyshev AmalgamatedCentering
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)

abbrev twoU : OpenPath := [.mellin 1 0, .det .confStep, .mellin 1 0, .det .confStep]

/-- The gap consisting of a single conference step belongs to the pair stabilizer. -/
theorem twoU_status :
    IsMellinOnlyPath twoU ∧ ¬ AdmissibleOpenPath twoU ∧
      ¬ IsPostCovResidualMellinOnlyPath twoU := by
  have hn : ¬ AdmissibleOpenPath twoU := by
    intro h
    have hh := h.2
    simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap,
      List.nil_append] at hh
    exact absurd hh (by decide)
  refine ⟨fun s hs d h => by subst h; simp at hs, hn, fun h => ?_⟩
  rcases h.1.1.1.1 with h | h <;> exact hn h.1.1.2.1

theorem mellin_action (a b : ℕ) (η : MulChar K ℂ) (x : Kˣ) :
    ∑ y : Kˣ, (mellinOp K hq a b x y : ℂ) * η (y : K) =
      (mellinMult K hq a b η : ℂ) * η (x : K) := by
  rw [mellinOp_eq_convMat_mellinKernel, ← sum_mulChar_mellinKernel, Finset.sum_mul]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun t => ?_
  simp only [convMat_apply, Equiv.coe_mulRight, mul_inv_cancel_right, Units.val_mul, map_mul]
  ring

theorem mask_action (η : MulChar K ℂ) (x : Kˣ) :
    ∑ y : Kˣ, (maskMat K true false x y : ℂ) * η (y : K) =
      (η * chiC K) (x : K) := by
  simp [maskMat, Matrix.diagonal_apply, maskVal, apply_ite Complex.ofReal, ite_mul,
    MulChar.mul_apply, chiC, mul_comm]

theorem inversion_action (η : MulChar K ℂ) (x : Kˣ) :
    ∑ y : Kˣ, (permTorusMat K permRj x y : ℂ) * η (y : K) = η⁻¹ (x : K) := by
  simp [AppendixASheaf.permTorusMat_permRj_apply, ← Units.val_inv_eq_inv_val,
    Units.val_inj, apply_ite Complex.ofReal, ite_mul,
    MulChar.inv_apply_eq_inv']

theorem conf_action (η : MulChar K ℂ) (x : Kˣ) :
    ∑ y : Kˣ, (confTorusOp K x y : ℂ) * η (y : K) =
      jacobiPhase K hq η * (η * chiC K) (x : K) := by
  have e : ∑ u : Kˣ, (quadraticChar K (1 - (u : K)) : ℂ) * η (u : K) =
      jacobiSum η (chiC K) := by
    unfold jacobiSum
    refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ ?_
    · intro x hx
      have h : x = 0 := by
        by_contra h
        exact hx ⟨Units.mk0 x h, rfl⟩
      simp [h, MulChar.map_zero]
    · intro u
      simp [chiC, mul_comm]
  rw [confTorusOp_mulVec_mulChar hq, e, Complex.ofReal_inv, jacobiPhase, div_eq_mul_inv,
    MulChar.mul_apply]
  simp only [chiC, MulChar.ringHomComp_apply, eq_intCast]
  ring

def Regular (η : MulChar K ℂ) : Prop := η ≠ 1 ∧ η ≠ chiC K

private theorem phase_pair {η : MulChar K ℂ} (h : Regular η) :
    jacobiPhase K hq η * jacobiPhase K hq η⁻¹ = 1 := by
  have hc : chiC K ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr
      (quadraticChar_ne_one (Basic.ringChar_ne_two_of_card_mod_four hq))
  have hr : ringChar ℂ ≠ ringChar K := by
    simpa only [ringChar.eq_zero] using (CharP.ringChar_ne_zero_of_finite K).symm
  have hm : η * chiC K ≠ 1 := fun e => h.2 ((eq_inv_of_mul_eq_one_left e).trans chiC_inv)
  have hj := jacobiSum_mul_jacobiSum_inv hr h.1 hc hm
  rw [chiC_inv] at hj
  rw [jacobiPhase, jacobiPhase, div_mul_div_comm, hj, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast, div_self (by positivity)]

theorem phase_inv {η : MulChar K ℂ} (h : Regular η) :
    jacobiPhase K hq η⁻¹ = (jacobiPhase K hq η)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (phase_pair hq h)).symm

theorem phase_twist {η : MulChar K ℂ} (h : Regular η) :
    jacobiPhase K hq (η * chiC K) = (jacobiPhase K hq η)⁻¹ := by
  rw [← phase_inv hq h]
  unfold jacobiPhase jacobiSum
  congr 1
  refine Fintype.sum_equiv (Equiv.inv K) _ _ fun x => ?_
  by_cases hx : x = 0
  · simp [hx, MulChar.map_zero]
  have e : 1 - x⁻¹ = -(x⁻¹ * (1 - x)) := by field_simp; ring
  have hn : chiC K (-1) = 1 := by
    rw [MulChar.ringHomComp_apply, Basic.quadraticChar_neg_one_of_card_mod_four hq, map_one]
  change (η * chiC K) x * chiC K (1 - x) = η⁻¹ x⁻¹ * chiC K (1 - x⁻¹)
  rw [MulChar.mul_apply, MulChar.inv_apply', inv_inv, e, ← neg_one_mul, map_mul, hn,
    one_mul, map_mul, ← MulChar.inv_apply', chiC_inv, mul_assoc]

def shift (i c : Bool) (η : MulChar K ℂ) : MulChar K ℂ :=
  (if i then η⁻¹ else η) * (if c then chiC K else 1)

def covWordShift (w : OpenPath) (η : MulChar K ℂ) :=
  shift (parity invBit w) (parity charBit w) η

def letterEig (s : OpenLetter) (η : MulChar K ℂ) : ℂ :=
  match s with
  | .mellin a b => mellinMult K hq a b η
  | .det .confStep => jacobiPhase K hq η
  | _ => 1

def covWordEig : OpenPath → MulChar K ℂ → ℂ
  | [], _ => 1
  | s :: w, η => letterEig hq s (covWordShift w η) * covWordEig w η

private theorem one_action (η : MulChar K ℂ) (x : Kˣ) :
    ∑ y : Kˣ, ((1 : Matrix Kˣ Kˣ ℝ) x y : ℂ) * η (y : K) = η (x : K) := by
  simp [Matrix.one_apply, apply_ite Complex.ofReal, ite_mul]

theorem letter_action {s : OpenLetter} (hs : IsOddInvDilationLetter s)
    (η : MulChar K ℂ) (x : Kˣ) :
    ∑ y : Kˣ, (evalOpenLetter K hq s x y : ℂ) * η (y : K) =
      letterEig hq s η * shift (invBit s) (charBit s) η (x : K) := by
  cases s with
  | ordinary => contradiction
  | mellin a b =>
    simpa [shift, invBit, charBit, letterEig, evalOpenLetter] using mellin_action hq a b η x
  | det l =>
    cases l with
    | confStep => exact conf_action hq η x
    | mask a b =>
      cases b
      · cases a
        · simp [evalOpenLetter, evalDetLetter, maskMat, Matrix.diagonal_apply, maskVal,
            apply_ite Complex.ofReal, ite_mul, letterEig, shift, invBit, charBit]
        · simp only [letterEig, one_mul]
          exact mask_action η x
      · contradiction
    | perm π =>
      rcases (show π = 1 ∨ π = permRj from hs) with rfl | rfl
      · simp [evalOpenLetter, evalDetLetter, AppendixAS3.permTorusMat_one_eq,
          one_action, shift, invBit, charBit, letterEig, show (1 : Equiv.Perm (Fin 3)) ≠
            permRj by decide]
      · simpa [evalOpenLetter, evalDetLetter, shift, invBit, charBit, letterEig] using
          inversion_action η x

private theorem shift_comp (i c j d : Bool) (η : MulChar K ℂ) :
    shift i c (shift j d η) = shift (xor i j) (xor c d) η := by
  cases i <;> cases c <;> cases j <;> cases d <;>
    simp [shift, chiC_inv, chiC_mul_self, mul_comm, mul_left_comm]

abbrev Pure (w : OpenPath) := ∀ s ∈ w, IsOddInvDilationLetter s

theorem word_action {w : OpenPath} (hw : Pure w) (η : MulChar K ℂ) (x : Kˣ) :
    ∑ y : Kˣ, (evalOpenPath K hq w x y : ℂ) * η (y : K) =
      covWordEig hq w η * covWordShift w η (x : K) := by
  induction w generalizing x with
  | nil => simpa [covWordEig, covWordShift, parity, shift] using one_action η x
  | cons s w ih =>
    obtain ⟨hs, hw⟩ := List.forall_mem_cons.mp hw
    simp only [evalOpenPath, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih hw]
    simp_rw [mul_left_comm _ (covWordEig hq w η), ← Finset.mul_sum, letter_action hq hs]
    have e : covWordShift (s :: w) η =
        shift (invBit s) (charBit s) (covWordShift w η) := (shift_comp _ _ _ _ _).symm
    rw [covWordEig, e]
    ring

theorem diagonal_action {w : OpenPath} (hw : Pure w)
    (hi : parity invBit w = false) (hc : parity charBit w = false)
    (η : MulChar K ℂ) (x : Kˣ) :
    ∑ y : Kˣ, (evalOpenPath K hq w x y : ℂ) * η (y : K) =
      covWordEig hq w η * η (x : K) := by
  rw [word_action hq hw]
  simp [covWordShift, hi, hc, shift]

private theorem orthog [Fintype (MulChar K ℂ)] (u : Kˣ) :
    ∑ η : MulChar K ℂ, η (u : K) = if u = 1 then (Fintype.card Kˣ : ℂ) else 0 := by
  split_ifs with hu
  · subst u
    have e := Fintype.card_congr (MulChar.mulEquiv_units K ℂ).some.toEquiv
    simp [e]
  · obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity K ℂ
      (show (u : K) ≠ 1 from fun h => hu (Units.ext h))
    apply (mul_eq_zero.mp (show (χ (u : K) - 1) * ∑ η : MulChar K ℂ, η (u : K) = 0 from by
      rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun _ => rfl)).resolve_left
    exact sub_ne_zero.mpr hχ

/-- The trace average includes all exceptional characters. -/
theorem trace_formula [Fintype (MulChar K ℂ)] {w : OpenPath} (hw : Pure w)
    (hi : parity invBit w = false) (hc : parity charBit w = false) :
    (openPathNormTrace K hq w : ℂ) =
      (Fintype.card Kˣ : ℂ)⁻¹ * ∑ η : MulChar K ℂ, covWordEig hq w η := by
  have hd := cov_path hq hw
  rw [hi, hc] at hd
  have e (η : MulChar K ℂ) : covWordEig hq w η =
      ∑ y : Kˣ, (evalOpenPath K hq w 1 y : ℂ) * η (y : K) := by
    rw [word_action hq hw, Units.val_one, MulChar.map_one, mul_one]
  rw [openPathNormTrace, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_inv_mul]
  congr 1
  simp_rw [e]
  rw [Finset.sum_comm, Matrix.trace]
  have hd' (x : Kˣ) : evalOpenPath K hq w x x = evalOpenPath K hq w 1 1 := by
    simpa [signBit, twist] using hd.diag_eq x
  simp only [← Finset.mul_sum, orthog, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.diag_apply, hd',
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

abbrev Pair := ℕ × ℕ

/-- A suffix with odd quadratic parity swaps the axes of the next Mellin letter. -/
def effectivePairs : OpenPath → List Pair
  | [] => []
  | .mellin a b :: w =>
    (if parity charBit w then (b, a) else (a, b)) :: effectivePairs w
  | _ :: w => effectivePairs w

def phaseDegree : OpenPath → ℤ
  | [] => 0
  | .det .confStep :: w =>
    (if parity invBit w = parity charBit w then 1 else -1) + phaseDegree w
  | _ :: w => phaseDegree w

def mult (η : MulChar K ℂ) (p : Pair) : ℂ := mellinMult K hq p.1 p.2 η

private theorem mult_shift (a b : ℕ) (i c : Bool) (η : MulChar K ℂ) :
    (mellinMult K hq a b (shift i c η) : ℂ) =
      mult hq η (if c then (b, a) else (a, b)) := by
  cases i <;> cases c <;> simp [mult, shift, mellinMult_mul_chiC, mellinMult_inv]

private theorem phase_shift (i c : Bool) {η : MulChar K ℂ} (h : Regular η) :
    jacobiPhase K hq (shift i c η) =
      jacobiPhase K hq η ^ (if i = c then 1 else -1 : ℤ) := by
  have ht : Regular (η * chiC K) :=
    ⟨fun e => h.2 ((eq_inv_of_mul_eq_one_left e).trans chiC_inv),
      fun e => h.1 (mul_right_cancel (e.trans (one_mul _).symm))⟩
  have e : η⁻¹ * chiC K = (η * chiC K)⁻¹ := by rw [mul_inv, chiC_inv]
  have ht' : jacobiPhase K hq (η⁻¹ * chiC K) = jacobiPhase K hq η := by
    rw [e, phase_inv hq ht, phase_twist hq h, inv_inv]
  cases i <;> cases c <;>
    simp [shift, ht', phase_inv hq h, phase_twist hq h]

theorem product_formula (w : OpenPath) {η : MulChar K ℂ} (h : Regular η) :
    covWordEig hq w η = ((effectivePairs w).map (mult hq η)).prod *
      jacobiPhase K hq η ^ phaseDegree w := by
  have hn : jacobiPhase K hq η ≠ 0 := by
    intro he
    have hp := phase_pair hq h
    rw [he, zero_mul] at hp
    exact zero_ne_one hp
  induction w with
  | nil => simp [covWordEig, effectivePairs, phaseDegree]
  | cons s w ih =>
    rw [covWordEig, ih]
    cases s with
    | ordinary => simp [letterEig, effectivePairs, phaseDegree]
    | mellin a b =>
      simp [letterEig, effectivePairs, phaseDegree, covWordShift, mult_shift, mul_assoc]
    | det d =>
      cases d <;> simp [letterEig, effectivePairs, phaseDegree, covWordShift,
        phase_shift hq _ _ h, zpow_add₀ hn]
      split <;> ring

def couple (p q : Pair) : List Pair :=
  (List.range (min p.1 q.1 + 1)).flatMap fun i =>
    (List.range (min p.2 q.2 + 1)).map fun j =>
      (p.1 + q.1 - 2 * i, p.2 + q.2 - 2 * j)

/-- Clebsch–Gordan degrees, retaining repeated entries with their multiplicities. -/
def expansion : List Pair → List Pair
  | [] => [(0, 0)]
  | p :: ps => (expansion ps).flatMap (couple p)

private theorem flatten_sum {α β : Type} (l : List α) (g : α → List β) (f : β → ℂ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l <;> simp_all

private theorem range_sum (n : ℕ) (f : ℕ → ℂ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

theorem mult_couple (η : MulChar K ℂ) (p q : Pair) :
    mult hq η p * mult hq η q = ((couple p q).map (mult hq η)).sum := by
  rw [couple, flatten_sum, range_sum]
  simp only [List.map_map, range_sum, Function.comp_apply, mult, mellinMult]
  rw [← Complex.ofReal_mul, mul_mul_mul_comm]
  change ((chebUHalf p.1 _ * chebUHalf q.1 _ * (chebUHalf p.2 _ * chebUHalf q.2 _) : ℝ) :
    ℂ) = _
  rw [chebUHalf_mul_eq_sum, chebUHalf_mul_eq_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.ofReal_sum, chebUHalf]

theorem mult_expansion (η : MulChar K ℂ) (ps : List Pair) :
    (ps.map (mult hq η)).prod = ((expansion ps).map (mult hq η)).sum := by
  induction ps with
  | nil => simp [expansion, mult, mellinMult]
  | cons p ps ih =>
    rw [List.map_cons, List.prod_cons, ih, expansion, flatten_sum]
    generalize expansion ps = l
    induction l with
    | nil => simp
    | cons q l ihl => simp only [List.map_cons, List.sum_cons, mul_add, mult_couple, ihl]

/-- No copy of the trivial representation occurs at phase zero. -/
def Centered (w : OpenPath) : Prop :=
  ∀ p ∈ expansion (effectivePairs w), p.1 ≠ 0 ∨ p.2 ≠ 0 ∨ phaseDegree w ≠ 0

theorem centered_phase {w : OpenPath} (h : phaseDegree w ≠ 0) : Centered w :=
  fun _ _ => .inr (.inr h)

theorem expansion_single (p : Pair) : expansion [p] = [p] := by
  simp [expansion, couple]

theorem centered_single {w : OpenPath} {p : Pair} (h : effectivePairs w = [p])
    (hp : p ≠ (0, 0)) : Centered w := by
  simp only [Centered, h, expansion_single, List.mem_singleton, forall_eq]
  exact or_iff_not_imp_left.mpr fun he => .inl fun hf => hp (Prod.ext (not_not.mp he) hf)

theorem centered_two {w : OpenPath} {p q : Pair} (h : effectivePairs w = [p, q])
    (hp : p ≠ q) : Centered w := by
  intro r hr
  rw [h, expansion, expansion_single] at hr
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, couple,
    List.mem_flatMap, List.mem_map, List.mem_range] at hr
  obtain ⟨i, hi, j, hj, rfl⟩ := hr
  by_contra! he
  apply hp
  exact Prod.ext (by dsimp at he; omega) (by dsimp at he; omega)

theorem mult_complex (η : MulChar K ℂ) (p : Pair) :
    mult hq η p = (U ℂ p.1).eval (mellinSignedSum K hq η / 2) *
      (U ℂ p.2).eval (mellinSignedSum K hq (η * chiC K) / 2) := by
  simp only [mult, mellinMult, Complex.ofReal_mul, ofReal_eval_U]
  push_cast
  rw [Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad hq η),
    Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad hq (η * chiC K))]

theorem norm_eig_le (w : OpenPath) (η : MulChar K ℂ) :
    ‖covWordEig hq w η‖ ≤ openPathNormBound w := by
  induction w with
  | nil => simp [covWordEig, openPathNormBound]
  | cons s w ih =>
    rw [covWordEig, norm_mul]
    change _ ≤ openLetterNormBound s * openPathNormBound w
    refine mul_le_mul ?_ ih (norm_nonneg _) (by cases s <;> simp only [openLetterNormBound] <;>
      positivity)
    cases s with
    | ordinary d => simp [letterEig, openLetterNormBound]
    | mellin a b =>
      simpa [letterEig, openLetterNormBound] using abs_mellinMult_le hq a b (covWordShift w η)
    | det d =>
      cases d <;> simp [letterEig, openLetterNormBound, MellinMultConv.norm_jacobiPhase_le_one]

def cost (j : ℤ) (p : Pair) : ℝ :=
  ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ)) * MellinMultConv.marginalCost p.1 p.2 j

def totalCost (w : OpenPath) : ℝ :=
  ((expansion (effectivePairs w)).map (cost (phaseDegree w))).sum

private theorem total_nonneg (j : ℤ) (ps : List Pair) : 0 ≤ (ps.map (cost j)).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  unfold cost MellinMultConv.marginalCost
  positivity

private theorem sum_bound (s : Finset (MulChar K ℂ)) (ps : List Pair) (j : ℤ) (C : ℝ)
    (h : ∀ p ∈ ps, ‖(s.card : ℂ)⁻¹ * ∑ η ∈ s,
      mult hq η p * jacobiPhase K hq η ^ j‖ ≤ C * cost j p / Real.sqrt (Fintype.card K)) :
    ‖(s.card : ℂ)⁻¹ * ∑ η ∈ s,
      (ps.map (mult hq η)).sum * jacobiPhase K hq η ^ j‖ ≤
        C * (ps.map (cost j)).sum / Real.sqrt (Fintype.card K) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, hs⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, mul_add, add_div]
    exact (norm_add_le _ _).trans (add_le_add hp (ih hs))

private theorem regular_of_four {η : MulChar K ℂ} (h : η ^ 4 ≠ 1) : Regular η := by
  refine ⟨fun e => h (by rw [e, one_pow]), fun e => h ?_⟩
  rw [e, show 4 = 2 * 2 by rfl, pow_mul, sq (chiC K), chiC_mul_self, one_pow]

def budget (C : ℝ) (w : OpenPath) : ℝ := 4 * openPathNormBound w + C * totalCost w

private theorem deviation [Fintype (MulChar K ℂ)] [DecidableEq (MulChar K ℂ)]
    {w : OpenPath} (hw : Pure w) (hi : parity invBit w = false) (hc : parity charBit w = false)
    (t : ℝ) (ps : List Pair)
    (heig : ∀ η : MulChar K ℂ, Regular η → covWordEig hq w η - t =
      (ps.map (mult hq η)).sum * jacobiPhase K hq η ^ phaseDegree w)
    {C : ℝ} (hC : 0 ≤ C)
    (h : let s := Finset.univ.filter (fun η : MulChar K ℂ => η ^ 4 ≠ 1)
         s.Nonempty → ∀ p ∈ ps,
           ‖(s.card : ℂ)⁻¹ * ∑ η ∈ s, mult hq η p * jacobiPhase K hq η ^ phaseDegree w‖ ≤
             C * cost (phaseDegree w) p / Real.sqrt (Fintype.card K)) :
    |openPathNormTrace K hq w - t| ≤
      (4 * (openPathNormBound w + |t|) + C * (ps.map (cost (phaseDegree w))).sum) /
        Real.sqrt (Fintype.card K) := by
  let s := Finset.univ.filter (fun η : MulChar K ℂ => η ^ 4 ≠ 1)
  let b := Finset.univ.filter (fun η : MulChar K ℂ => η ^ 4 = 1)
  let f := fun η => covWordEig hq w η - (t : ℂ)
  have hcyc : IsCyclic (MulChar K ℂ) :=
    (MulChar.mulEquiv_units K ℂ).some.isCyclic.mpr inferInstance
  have hb : b.card ≤ 4 := IsCyclic.card_pow_eq_one_le (by decide)
  have hs : (s.card : ℝ) ≤ Fintype.card Kˣ := by
    rw [← Fintype.card_congr (MulChar.mulEquiv_units K ℂ).some.toEquiv]
    exact_mod_cast Finset.card_filter_le _ _
  have hn := add_nonneg (openPathNormBound_nonneg w) (abs_nonneg t)
  have hnorm (η : MulChar K ℂ) : ‖f η‖ ≤ openPathNormBound w + |t| := by
    exact (norm_sub_le _ _).trans (add_le_add (norm_eig_le hq w η)
      (by rw [Complex.norm_real, Real.norm_eq_abs]))
  have ht := total_nonneg (phaseDegree w) ps
  have hbad : ‖∑ η ∈ b, f η‖ ≤ (Fintype.card Kˣ : ℝ) *
      (4 * (openPathNormBound w + |t|) / Real.sqrt (Fintype.card K)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun η _ => hnorm η).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (show (b.card : ℝ) ≤ 4 by exact_mod_cast hb) hn).trans ?_
    rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (sqrt_card_le_card_units hq) (by positivity)
  have hgood : ‖∑ η ∈ s, f η‖ ≤ (Fintype.card Kˣ : ℝ) *
      (C * (ps.map (cost (phaseDegree w))).sum / Real.sqrt (Fintype.card K)) := by
    by_cases he : s.Nonempty
    · have hv := sum_bound hq s _ _ C (h he)
      have e : ∑ η ∈ s, f η = ∑ η ∈ s,
          (ps.map (mult hq η)).sum *
            jacobiPhase K hq η ^ phaseDegree w := by
        refine Finset.sum_congr rfl fun η hη => ?_
        exact heig η (regular_of_four (Finset.mem_filter.mp hη).2)
      rw [← e, norm_mul, norm_inv, Complex.norm_natCast,
        inv_mul_le_iff₀ (Nat.cast_pos.mpr he.card_pos)] at hv
      exact hv.trans (mul_le_mul_of_nonneg_right hs (by positivity))
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty, norm_zero]
      positivity
  have es : ∑ η, f η = ∑ η ∈ b, f η + ∑ η ∈ s, f η :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun η : MulChar K ℂ => η ^ 4 = 1) f).symm
  have et : ((openPathNormTrace K hq w - t : ℝ) : ℂ) =
      (Fintype.card Kˣ : ℂ)⁻¹ * ∑ η, f η := by
    have ec := Fintype.card_congr (MulChar.mulEquiv_units K ℂ).some.toEquiv
    unfold f
    rw [Complex.ofReal_sub, trace_formula hq hw hi hc, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, ec, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ (by positivity)]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, et, es,
    norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ card_units_real_pos,
    add_div, mul_add]
  exact (norm_add_le _ _).trans (add_le_add hbad hgood)

private theorem trace_bound [Fintype (MulChar K ℂ)] [DecidableEq (MulChar K ℂ)]
    {w : OpenPath} (hw : Pure w) (hi : parity invBit w = false) (hc : parity charBit w = false)
    {C : ℝ} (hC : 0 ≤ C)
    (h : let s := Finset.univ.filter (fun η : MulChar K ℂ => η ^ 4 ≠ 1)
         s.Nonempty → ∀ p ∈ expansion (effectivePairs w),
           ‖(s.card : ℂ)⁻¹ * ∑ η ∈ s, mult hq η p * jacobiPhase K hq η ^ phaseDegree w‖ ≤
             C * cost (phaseDegree w) p / Real.sqrt (Fintype.card K)) :
    |openPathNormTrace K hq w| ≤ budget C w / Real.sqrt (Fintype.card K) := by
  have e (η : MulChar K ℂ) (hr : Regular η) : covWordEig hq w η - ((0 : ℝ) : ℂ) =
      ((expansion (effectivePairs w)).map (mult hq η)).sum *
        jacobiPhase K hq η ^ phaseDegree w := by
    rw [Complex.ofReal_zero, sub_zero, ← mult_expansion, product_formula hq w hr]
  simpa only [budget, totalCost, sub_zero, abs_zero, add_zero] using
    deviation hq hw hi hc 0 _ e hC h

def Balanced (w : OpenPath) : Prop :=
  Pure w ∧ parity invBit w = false ∧ parity charBit w = false

theorem of_marginal (hm : Mellin.MellinMarginalStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : OpenPath, Balanced w → Centered w →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hf : Fintype.card F % 4 = 1),
        |openPathNormTrace F hf w| ≤ budget C w / Real.sqrt (Fintype.card F) := by
  obtain ⟨C, hC, h⟩ := hm
  refine ⟨C, hC, fun w hw hz F _ _ _ hf => ?_⟩
  let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite _
  let _ : DecidableEq (MulChar F ℂ) := Classical.decEq _
  apply trace_bound hf hw.1 hw.2.1 hw.2.2 hC.le
  intro s hs p hp
  simp_rw [mult_complex]
  exact h F hf hs p.1 p.2 _ (hz p hp)

def Low (w : OpenPath) : Prop := ∀ p ∈ expansion (effectivePairs w), p.1 + p.2 ≤ 2

/-- Unconditional cancellation in total degree at most two, for every phase. -/
theorem through_two {w : OpenPath} (hw : Balanced w) (hz : Centered w) (hl : Low w) :
    |openPathNormTrace K hq w| ≤ budget 48 w / Real.sqrt (Fintype.card K) := by
  let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
  let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
  apply trace_bound hq hw.1 hw.2.1 hw.2.2 (by norm_num : (0 : ℝ) ≤ 48)
  intro s hs p hp
  simp_rw [mult_complex]
  exact MellinMultConv.norm_admissible_marginal_through_two hq p.1 p.2 _ (hz p hp) (hl p hp) hs

abbrev alternating (a b c d : ℕ) : OpenPath :=
  [.mellin a b, .det .confStep, .mellin c d, .det .confStep]

abbrev reflected : OpenPath :=
  [.mellin 1 0, .det .confStep, .det (.perm permRj),
    .mellin 1 0, .det .confStep, .det (.perm permRj)]

theorem alternating_bound (a b c d : ℕ) (hd : a + b + c + d = 2)
    (hne : (a, b) ≠ (d, c)) :
    |openPathNormTrace K hq (alternating a b c d)| ≤
      budget 48 (alternating a b c d) / Real.sqrt (Fintype.card K) := by
  have e : effectivePairs (alternating a b c d) = [(a, b), (d, c)] := rfl
  refine through_two hq ⟨?_, rfl, rfl⟩ (centered_two e hne) ?_
  · simp [Pure, alternating, IsOddInvDilationLetter]
  · intro r hr
    rw [e, expansion, expansion_single] at hr
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, couple,
      List.mem_flatMap, List.mem_map, List.mem_range] at hr
    obtain ⟨i, _, j, _, rfl⟩ := hr
    dsimp
    omega

theorem alternating_uncentered (a b : ℕ) : ¬ Centered (alternating a b b a) := by
  intro h
  have e : effectivePairs (alternating a b b a) = [(a, b), (a, b)] := rfl
  have hm : (0, 0) ∈ expansion (effectivePairs (alternating a b b a)) := by
    rw [e, expansion, expansion_single]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, couple,
      List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨a, by omega, b, by omega, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
  exact (h _ hm).elim (· rfl) fun hn => hn.elim (· rfl) (· rfl)

theorem twoU_eig {η : MulChar K ℂ} (h : Regular η) :
    covWordEig hq twoU η = mellinSignedSum K hq η * mellinSignedSum K hq (η * chiC K) := by
  rw [product_formula hq _ h, show effectivePairs twoU = [(1, 0), (0, 1)] by rfl,
    show phaseDegree twoU = 0 by decide]
  simp [mult_complex, U_one, Polynomial.eval_mul]
  ring

theorem reflected_eig {η : MulChar K ℂ} (h : Regular η) :
    covWordEig hq reflected η = mellinSignedSum K hq η * mellinSignedSum K hq (η * chiC K) *
      jacobiPhase K hq η ^ (-2 : ℤ) := by
  rw [product_formula hq _ h, show effectivePairs reflected = [(1, 0), (0, 1)] by rfl,
    show phaseDegree reflected = -2 by decide]
  simp [mult_complex, U_one, Polynomial.eval_mul]
  ring_nf
  simp

theorem twoU_bound :
    |openPathNormTrace K hq twoU| ≤ 1360 / Real.sqrt (Fintype.card K) := by
  have h := alternating_bound hq 1 0 1 0 rfl (by decide)
  change _ ≤ budget 48 twoU / _ at h
  rw [show budget 48 twoU = 1360 by
    have he : expansion (effectivePairs twoU) = [(1, 1)] := by decide
    unfold budget totalCost
    rw [he, show phaseDegree twoU = 0 by decide]
    norm_num [cost, MellinMultConv.marginalCost, openPathNormBound, twoU, openLetterNormBound]] at h
  exact h

theorem reflected_bound :
    |openPathNormTrace K hq reflected| ≤ 1744 / Real.sqrt (Fintype.card K) := by
  have he : expansion (effectivePairs reflected) = [(1, 1)] := by decide
  have hj : phaseDegree reflected = -2 := by decide
  have hb : Balanced reflected := by
    refine ⟨?_, by decide, by decide⟩
    simp [Pure, reflected, IsOddInvDilationLetter]
  have h := through_two hq hb (centered_phase (by omega)) (by simp [Low, he])
  rw [show budget 48 reflected = 1744 by
    unfold budget totalCost
    rw [he, hj]
    norm_num [cost, MellinMultConv.marginalCost, openPathNormBound, reflected,
      openLetterNormBound]] at h
  exact h

private def degree (ps : List Pair) := (ps.map fun p => p.1 + p.2).sum

private theorem size_control (w : OpenPath) :
    degree (effectivePairs w) + (phaseDegree w).natAbs ≤ wordComplexity w := by
  induction w with
  | nil => simp [degree, effectivePairs, phaseDegree, wordComplexity]
  | cons s w ih =>
    rw [wordComplexity_cons]
    cases s with
    | ordinary => simp only [effectivePairs, phaseDegree]; omega
    | mellin a b =>
      unfold degree at *
      cases e : parity charBit w <;>
        simp only [effectivePairs, e, Bool.false_eq_true, ite_false, ite_true, List.map_cons,
          List.sum_cons, phaseDegree, OpenLetter.complexity] <;> split_ifs <;> omega
    | det d =>
      cases d <;> simp only [effectivePairs, phaseDegree, OpenLetter.complexity] <;>
        (try split_ifs) <;> omega

private theorem degree_bound (ps : List Pair) (r : Pair) (hr : r ∈ expansion ps) :
    r.1 + r.2 ≤ degree ps := by
  induction ps generalizing r with
  | nil =>
    rw [expansion, List.mem_singleton] at hr
    subst r
    exact le_rfl
  | cons p ps ih =>
    rw [expansion, List.mem_flatMap] at hr
    obtain ⟨q, hq, hr⟩ := hr
    have ht := ih q hq
    simp only [couple, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨i, _, j, _, rfl⟩ := hr
    change _ ≤ p.1 + p.2 + degree ps
    dsimp
    omega

private theorem flat_length {α β : Type} (l : List α) (f : α → List β) (n : ℕ)
    (h : ∀ a, (f a).length ≤ n) : (l.flatMap f).length ≤ n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ, add_comm]
    exact Nat.add_le_add ih (h a)

private theorem expansion_length (ps : List Pair) : (expansion ps).length ≤ 2 ^ degree ps := by
  induction ps with
  | nil => simp [expansion, degree]
  | cons p ps ih =>
    change ((expansion ps).flatMap (couple p)).length ≤ 2 ^ (p.1 + p.2 + degree ps)
    rw [pow_add]
    refine (flat_length _ _ (2 ^ (p.1 + p.2)) ?_).trans (Nat.mul_le_mul_left _ ih)
    intro q
    unfold couple
    rw [pow_add, mul_comm]
    refine (flat_length _ _ (2 ^ p.2) ?_).trans (Nat.mul_le_mul_left _ ?_)
    · intro i
      rw [List.length_map, List.length_range]
      exact le_trans (Nat.succ_le_succ (min_le_left _ _)) Nat.lt_two_pow_self
    · rw [List.length_range]
      exact le_trans (Nat.succ_le_succ (min_le_left _ _)) Nat.lt_two_pow_self

private theorem cost_bound (w : OpenPath) (p : Pair) (hp : p ∈ expansion (effectivePairs w)) :
    cost (phaseDegree w) p ≤ 3 * ((2 : ℝ) ^ wordComplexity w) ^ 4 := by
  have hd := degree_bound _ p hp
  have hs := size_control w
  let n := (wordComplexity w : ℝ)
  have ha : (p.1 : ℝ) ≤ n := by unfold n; exact_mod_cast (show p.1 ≤ wordComplexity w by omega)
  have hb : (p.2 : ℝ) ≤ n := by unfold n; exact_mod_cast (show p.2 ≤ wordComplexity w by omega)
  have hj : |(phaseDegree w : ℝ)| ≤ n := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    unfold n
    exact_mod_cast (show (phaseDegree w).natAbs ≤ wordComplexity w by omega)
  have hn : n + 1 ≤ (2 : ℝ) ^ wordComplexity w := by
    unfold n
    exact_mod_cast (show wordComplexity w + 1 ≤ 2 ^ wordComplexity w from Nat.lt_two_pow_self)
  have hn' : 0 ≤ n := by unfold n; positivity
  unfold cost MellinMultConv.marginalCost
  calc
    _ ≤ (n + 1) * (n + 1) * (1 + n + n * (n + 2) + n * (n + 2)) := by gcongr
    _ ≤ (n + 1) * (n + 1) * (3 * (n + 1) ^ 2) := by
      gcongr
      nlinarith
    _ = 3 * (n + 1) ^ 4 := by ring
    _ ≤ _ := by gcongr

theorem totalCost_le (w : OpenPath) : totalCost w ≤ 3 * 32 ^ wordComplexity w := by
  have hl : ((expansion (effectivePairs w)).length : ℝ) ≤ 2 ^ wordComplexity w := by
    exact_mod_cast (expansion_length (effectivePairs w)).trans
      (Nat.pow_le_pow_right (by decide) (by have := size_control w; omega :
        degree (effectivePairs w) ≤ wordComplexity w))
  unfold totalCost
  refine (List.sum_le_length_nsmul _ (3 * ((2 : ℝ) ^ wordComplexity w) ^ 4) ?_).trans ?_
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact cost_bound w p hp
  rw [List.length_map, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
  rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_mul (2 : ℝ) 5, mul_comm 5, pow_mul]
  ring

/-- A marginal constant C gives the open-word constants 4 + 3C and 32. -/
theorem cancellation_of_marginal (hm : Mellin.MellinMarginalStmt) :
    OpenWordCancellationOn (fun w => Balanced w ∧ Centered w) := by
  obtain ⟨C, hC, h⟩ := of_marginal hm
  refine ⟨4 + 3 * C, 32, by positivity, by norm_num, fun w hw F _ _ _ hf _ => ?_⟩
  refine (h w hw.1 hw.2 F hf).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hn : openPathNormBound w ≤ 32 ^ wordComplexity w :=
    (openPathNormBound_le_two_pow_complexity w).trans (by gcongr; norm_num)
  unfold budget
  calc
    _ ≤ 4 * 32 ^ wordComplexity w + C * (3 * 32 ^ wordComplexity w) :=
      add_le_add (by gcongr) (mul_le_mul_of_nonneg_left (totalCost_le w) hC.le)
    _ = _ := by ring

/-- Equal effective degree-one pairs give a main term of one. -/
theorem alternating_main_term (a b : ℕ) (hd : a + b = 1) :
    |openPathNormTrace K hq (alternating a b b a) - 1| ≤
      1316 / Real.sqrt (Fintype.card K) := by
  let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
  let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
  let w := alternating a b b a
  let p : Pair := (2 * a, 2 * b)
  have cases_ab : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
  have he : expansion (effectivePairs w) = [p, (0, 0)] := by
    rcases cases_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hj : phaseDegree w = 0 := rfl
  have hw : Pure w := by simp [Pure, w, alternating, IsOddInvDilationLetter]
  have e (η : MulChar K ℂ) (hr : Regular η) : covWordEig hq w η - ((1 : ℝ) : ℂ) =
      ([p].map (mult hq η)).sum * jacobiPhase K hq η ^ phaseDegree w := by
    rw [product_formula hq _ hr, mult_expansion, he, hj]
    simp [mult, mellinMult]
  have hb := deviation hq hw rfl rfl 1 [p] e (by norm_num : (0 : ℝ) ≤ 48)
  have hc : 4 * (openPathNormBound w + |(1 : ℝ)|) +
      48 * ([p].map (cost (phaseDegree w))).sum = 1316 := by
    rw [hj]
    rcases cases_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [cost, MellinMultConv.marginalCost, openPathNormBound, w, p, alternating,
        openLetterNormBound]
  rw [← hc]
  apply hb
  intro s hs r hr
  obtain rfl := List.mem_singleton.mp hr
  simp_rw [mult_complex]
  exact MellinMultConv.norm_admissible_marginal_through_two hq p.1 p.2 _
    (by unfold p; dsimp; omega) (by unfold p; dsimp; omega) hs

end Paley.Arithmetic.Row5PureCovariantMarginalClosure
