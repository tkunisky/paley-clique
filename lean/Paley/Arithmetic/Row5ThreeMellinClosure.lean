/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5SalieMaskedHyperbolaClosure
import all Paley.Arithmetic.Row5SalieMaskedHyperbolaClosure
import all Paley.Arithmetic.Row5KloostermanHyperbolaClosure
import all Paley.Arithmetic.Row5ArbitraryDegreeMobiusClosure
import all Paley.Arithmetic.Row5TwoPermMellinClosure
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Row5UnifiedClosureAndResidual
import all Paley.Arithmetic.Row5EvenInversionAndPureCovariantClosure
import all Paley.Arithmetic.Row5TwoUShiftedLegendre
import all Paley.Arithmetic.Row5PureCovariantMarginalClosure
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Arithmetic.MellinHigherNegativeMass
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinUniformRankBounds
import Mathlib.Tactic

/-!
# Three Mellin blocks in Row 5

A dilation followed by reflection sends a row $x$ to the column $1-tx$.
Counting the fixed points of three such maps gives an affine equation.
Its exceptional solutions lie on a matching, where only one of the three
kernels needs a pointwise bound off the identity. A stalk Euler characteristic
and a rank bound give this estimate for Mellin products with Jacobi phases.

A final inversion changes the affine equation to a quadratic. Its discriminant
is $(1-v+uv)^2-4tuv$. The twisted trace admits an exact conic expansion and
a mean square estimate over translates of the last kernel. The fixed twisted
word remains in the residual family. Its cancellation would follow from a
uniform bound on the squared masses of the conics.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5ThreeMellinClosurePush

open Finset Row5KloostermanHyperbolaClosurePush Row5SalieMaskedHyperbolaClosurePush
open Paley.FreeProb Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed
open Row5TwoUCollapse AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics AppendixAColumnL2 AppendixAL2
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Row5PureCovariantMarginalClosure Row5UnifiedClosureAndResidualPush
open Row5MellinCommutationCollapsePush Row5TwoUShiftedLegendre
open Row5OddInversionCovarianceClosure MellinOpenWord
open Row5CycleWitnessAndBalancedCovClosure Row5TwoPermMellinClosurePush
open Row5ArbitraryDegreeMobiusClosurePush

variable {K : Type} [Field K] [Fintype K]

section Pointwise

open AlgebraicGeometry CategoryTheory Limits WeilSheaf MellinMultConv
open QuadraticKummer MellinSheaf LegendreSymPower MellinModTwoEuler NecklaceSealing

attribute [local instance] gm_dense torus_smooth extensionFintype extensionDecidableEq
attribute [local instance 1100] CategoryTheory.instOverClass

local notation "E" => PadicAlgCl 2
local notation "G" => gmScheme K
local notation "H" i:max => WeilComplex.homologySheaf i
local notation "q" => Fintype.card K

variable [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
variable (j : ℤ)
local notation "W" m:max n:max => rawProduct K ι m n j

private theorem vanish (hq : q % 4 = 1) (m n : ℕ) (i : ℤ)
    (h : i ≠ ((m + n + j.natAbs : ℕ) : ℤ) - 1) (h' : i ≠ ((m + n + j.natAbs : ℕ) : ℤ)) :
    IsZero ((H i).obj (W m n)) := by
  rcases lt_or_gt_of_ne h with hl | hl
  · exact (rawProduct_lower_and_compact ι hq m n j).1.1 i (by simpa using hl)
  exact (isCurvePerverseLE_rawProduct ι hq m n j).1 i (by omega)

private theorem rankBoundAt (hq : q % 4 = 1) (m n : ℕ) (y : (G).finitePoints) :
    Module.finrank E (((H (((m + n + j.natAbs : ℕ) : ℤ) - 1)).obj
      (rawProduct K ι m n j)).stalk y).carrier ≤ 2 ^ (m + n) * (m + n + j.natAbs) := by
  have h := (rawProduct_lower_and_compact ι hq m n j).1
  have ht := isCurvePerverseLE_rawProduct ι hq m n j
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType (G ↘ Spec (.of K))
  obtain ⟨U, hd, hl⟩ := exists_dense_isLisse_upperStar
    ((H (((m + n + j.natAbs : ℕ) : ℤ) - 1)).obj (rawProduct K ι m n j))
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  obtain ⟨a, ha⟩ := away U hd _ (ht.2.insert (finitePointOfFieldPoint (gmBasePoint K 1)))
  rw [Set.mem_insert_iff, not_or] at ha
  refine (rank_at_open U.ι _ h.2 hl a y).trans_eq (rank_closed ι m n j _ ha.1 ?_)
  intro i hi
  by_cases hi' : i = ((m + n + j.natAbs : ℕ) : ℤ)
  · subst i
    exact not_nontrivial_iff_subsingleton.mp ha.2
  apply subsingleton_stalk_of_isZero
  rcases lt_or_gt_of_ne hi with hl | hl
  · exact h.1 i hl
  exact ht.1 i (by omega)

private theorem topZero (hq : q % 4 = 1) (m n : ℕ) (x : Kˣ) (hx : x ≠ 1) :
    Subsingleton ((((H ((m + n + j.natAbs : ℕ) : ℤ)).obj (W m n)).stalk
      (finitePointOfFieldPoint (gmBasePoint K x))).carrier) := by
  let d := ((m + n + j.natAbs : ℕ) : ℤ)
  let r := fun i : ℤ => ((H i).obj (W m n)).finrankStalk
    (finitePointOfFieldPoint (gmBasePoint K x))
  have hr : r (d - 1) ≤ 2 ^ (m + n) * (m + n + j.natAbs) :=
    rankBoundAt ι j hq m n _
  have he := stalkEulerAt_rawProduct_of_ne_one ι m n j hx
  have e : stalkEulerAt (W m n) x =
      ((d - 1).negOnePow : ℤ) * r (d - 1) + (d.negOnePow : ℤ) * r d := by
    rw [stalkEulerAt, finsum_eq_sum_of_support_subset _ (s := {d - 1, d})]
    · rw [sum_pair (by omega : d - 1 ≠ d)]
    intro i hi
    by_contra h
    change i ∉ ({d - 1, d} : Finset ℤ) at h
    simp only [mem_insert, mem_singleton, not_or] at h
    have := subsingleton_stalk_of_isZero (vanish ι j hq m n i h.1 h.2)
      (finitePointOfFieldPoint (gmBasePoint K x))
    exact hi (by simp [Module.finrank_zero_of_subsingleton])
  rw [e, middle_sign, Units.val_neg, Int.coe_negOnePow_natCast, pow_succ] at he
  have h : (r d : ℤ) - r (d - 1) = -(2 ^ (m + n) * (m + n + j.natAbs : ℤ)) := by
    apply mul_left_cancel₀ (show (-1 : ℤ) ^ (m + n + j.natAbs) ≠ 0 by simp)
    linear_combination he
  have hl : (r (d - 1) : ℤ) ≤ 2 ^ (m + n) * (m + n + j.natAbs : ℤ) := by exact_mod_cast hr
  exact Module.finrank_zero_iff.mp (show r d = 0 by omega)

private theorem raw_bound (hq : q % 4 = 1) (m n : ℕ) (x : Kˣ) (hx : x ≠ 1) :
    ‖MellinMultConv.trace ι (W m n) x‖ ≤
      2 ^ (m + n) * ((m : ℝ) + n + j.natAbs) / Real.sqrt q := by
  let d := ((m + n + j.natAbs : ℕ) : ℤ)
  let p := gmBasePoint K x
  have hw : ((H (d - 1)).obj (W m n)).HasWeightsAtMost ι (-1) := by
    have h := (mixed_rawProduct (K := K) ι m n j (d - 1)).hasWeightsAtMost
    convert h using 1
    simp [d]
    ring
  have h := norm_map_traceFunction_le hw 1 p
  have hr := rankBoundAt ι j hq m n (finitePointOfFieldPoint p)
  have hl : ‖ι (((H (d - 1)).obj (W m n)).traceFunction 1 p)‖ ≤
      2 ^ (m + n) * ((m : ℝ) + n + j.natAbs) / Real.sqrt q := by
    rw [pow_one, Nat.card_eq_fintype_card, neg_div, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at h
    exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast hr) (by positivity))
  rw [MellinMultConv.trace, WeilComplex.traceFunction, finsum_eq_single _ (d - 1)]
  · rcases Int.units_eq_one_or (d - 1).negOnePow with h | h <;> simpa [h] using hl
  intro i hi
  have : Subsingleton ((((H i).obj (W m n)).stalk (finitePointOfFieldPoint p)).carrier) := by
    by_cases h : i = d
    · subst i
      exact topZero ι j hq m n x hx
    exact subsingleton_stalk_of_isZero (vanish ι j hq m n i hi h) _
  rw [WeilSheaf.traceFunction_eq_trace, LinearMap.trace_eq_zero_of_subsingleton, smul_zero]

private theorem virtual_bound (hq : q % 4 = 1) (m n : ℕ) (x : Kˣ) (hx : x ≠ 1) :
    ‖sumTrace ι (marginalTerms K ι m n j) x‖ ≤
      (2 + (j.natAbs : ℝ)) * 5 ^ (m + n) / Real.sqrt q := by
  have he : sumTrace ι (marginalTerms K ι m n j) x =
      evaluateWord (fun C => MellinMultConv.trace ι C x) (marginalTerms K ι m n j) := by
    simp [sumTrace, evaluateWord, zsmul_eq_mul]
  rw [he, evaluate_marginal]
  refine (norm_contract_le _ _ ((pellDegree n + (j.natAbs : ℝ) * pellWeight n) /
    Real.sqrt q)
    (pellWeight n / Real.sqrt q) ?_).trans ?_
  · intro a
    refine (norm_contract_le _ _ (2 ^ a * (a + (j.natAbs : ℝ)) / Real.sqrt q) (2 ^ a / Real.sqrt q)
      ?_).trans_eq ?_
    · intro b
      refine (raw_bound ι j hq a b x hx).trans_eq ?_
      rw [pow_add]
      ring
    ring
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h₁ := Nat.mul_le_mul (pell n).2 (pell m).1
  have h₂ := Nat.mul_le_mul (pell n).1 (pell m).2
  have h₃ := Nat.mul_le_mul (pell n).1 (pell m).1
  rw [add_comm m, pow_add]
  have e : pellDegree n * pellWeight m + pellWeight n * pellDegree m +
      j.natAbs * (pellWeight n * pellWeight m) ≤ (2 + j.natAbs) * (5 ^ n * 5 ^ m) := by
    nlinarith only [h₁, h₂, Nat.mul_le_mul_left j.natAbs h₃]
  exact_mod_cast (by nlinarith only [e] : (pellDegree n + j.natAbs * pellWeight n) *
    pellWeight m + pellWeight n * pellDegree m ≤ (2 + j.natAbs) * (5 ^ n * 5 ^ m))

variable [DecidableEq K]

private theorem kernel_eq (hq : q % 4 = 1) (m n : ℕ) (x : Kˣ) :
    AppendixASheaf.mellinKernel K hq m n x =
      (sumTrace ι (marginalTerms K ι m n 0) x⁻¹).re := by
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  let f := sumTrace ι (marginalTerms K ι m n 0)
  have he (η : MulChar K ℂ) : (mellinMult K hq m n η : ℂ) = mellinTransform f η := by
    unfold f
    rw [mellinTransform_marginalTerms, mellinTransform_phasePower ι η hq]
    simp only [mellinMult, Complex.ofReal_mul, ofReal_eval_U, Int.natAbs_zero,
      pow_zero, mul_one]
    push_cast
    have eq (ξ : MulChar K ℂ) : ((Paley.mellinSignedSum K hq ξ).re : ℂ) =
        twistedMellin ι ξ := (Complex.conj_eq_iff_re.mp
          (mellinSignedSum_real_of_quad hq ξ)).trans (mellinSignedSum_eq_traceFunction ι hq ξ)
    rw [eq, eq]
  have h (η : MulChar K ℂ) : (mellinMult K hq m n η : ℂ) * η x =
      ∑ t : Kˣ, f t * η (↑(t * x) : K) := by
    simp only [he, mellinTransform, sum_mul, Units.val_mul, map_mul]
    exact sum_congr rfl fun t _ => by ring
  unfold AppendixASheaf.mellinKernel
  dsimp only
  simp_rw [h]
  rw [sum_comm]
  have h₀ : (Fintype.card Kˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [← mul_sum, sum_mulChar_units_eq, mul_eq_one_iff_eq_inv,
    mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [mul_comm (f _), inv_mul_cancel_left₀ h₀]

end Pointwise

variable [DecidableEq K]
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)

/-- The off-diagonal estimate holds even in bidegree zero. -/
theorem abs_mellinKernel_off_one (hq : Fintype.card K % 4 = 1)
    (m n : ℕ) (x : Kˣ) (hx : x ≠ 1) :
    |AppendixASheaf.mellinKernel K hq m n x| ≤ 2 * 5 ^ (m + n) / Real.sqrt q := by
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  rw [kernel_eq ι hq]
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa using virtual_bound ι 0 hq m n _ (inv_ne_one.mpr hx)

section PureBlock

open MellinMultConv LegendreSymPower
open Row5PureCovariantMarginalClosure (degree)

variable [Fact (ringChar K ≠ 2)] (ι : PadicAlgCl 2 →+* ℂ)
variable (hq : Fintype.card K % 4 = 1)

private def modelTerms (w : OpenPath) (p : Pair) (x : Kˣ) : ℂ :=
  sumTrace ι (marginalTerms K ι p.1 p.2 (phaseDegree w)) x

private def modelRow (w : OpenPath) (x : Kˣ) : ℂ :=
  ((expansion (effectivePairs w)).map (fun p => modelTerms ι w p x)).sum

include hq in
omit [DecidableEq K] in
private theorem modelBound (w : OpenPath) (x : Kˣ) (hx : x ≠ 1) :
    ‖modelRow ι w x‖ ≤ 2 * 20 ^ wordComplexity w / Real.sqrt q := by
  let d := wordComplexity w
  have hs := size_control w
  let l := expansion (effectivePairs w)
  have hl : (l.length : ℝ) ≤ 2 ^ d := by
    exact_mod_cast (expansion_length _).trans
      (Nat.pow_le_pow_right (by decide) (by unfold d; omega : degree (effectivePairs w) ≤ d))
  have hb (p : Pair) (hp : p ∈ l) :
      ‖modelTerms ι w p x‖ ≤ 2 * 2 ^ d * 5 ^ d / Real.sqrt q := by
    have ht := degree_bound _ p hp
    refine (virtual_bound ι (phaseDegree w) hq _ _ x hx).trans ?_
    have ha : 2 + ((phaseDegree w).natAbs : ℝ) ≤ 2 * 2 ^ d := by
      have he : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
      exact_mod_cast (by unfold d at *; omega : 2 + (phaseDegree w).natAbs ≤ 2 * 2 ^ d)
    have h : p.1 + p.2 ≤ d := by unfold d; omega
    gcongr
    norm_num
  have h (ps : List Pair) (hp : ∀ p ∈ ps, p ∈ l) :
      ‖(ps.map (fun p => modelTerms ι w p x)).sum‖ ≤
        ps.length * (2 * 2 ^ d * 5 ^ d / Real.sqrt q) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm (_ * _ : ℝ)]
      exact (norm_add_le ..).trans (add_le_add (hb p (hp _ List.mem_cons_self))
        (ih fun _ h => hp _ (List.mem_cons_of_mem _ h)))
  refine (h l (fun _ e => e)).trans
    ((mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_)
  rw [show (20 : ℝ) = 2 * 2 * 5 by norm_num, mul_pow, mul_pow]
  unfold d
  ring

private theorem modelTransform (w : OpenPath) (η : MulChar K ℂ) :
    mellinTransform (modelRow ι w) η = ((effectivePairs w).map (mult hq η)).prod *
      mellinTransform (MellinMultConv.trace ι (phasePower K ι (phaseDegree w))) η := by
  have he (p : Pair) : mellinTransform (modelTerms ι w p) η = mult hq η p *
      mellinTransform (MellinMultConv.trace ι (phasePower K ι (phaseDegree w))) η := by
    unfold modelTerms
    rw [mellinTransform_marginalTerms, mult_complex]
    rw [mellinSignedSum_eq_traceFunction ι hq, mellinSignedSum_eq_traceFunction ι hq]
    rfl
  rw [mult_expansion]
  unfold modelRow
  generalize expansion (effectivePairs w) = ps
  induction ps with
  | nil => simp [mellinTransform]
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, ← ih, ← he]
    simp [mellinTransform, mul_add, sum_add_distrib]

include hq in
private theorem modelTransformBound (w : OpenPath) (η : MulChar K ℂ) :
    ‖mellinTransform (modelRow ι w) η‖ ≤ 2 ^ wordComplexity w := by
  have hb (ps : List Pair) : ‖(ps.map (mult hq η)).prod‖ ≤ 2 ^ degree ps := by
    induction ps with
    | nil => simp [degree]
    | cons p ps ih =>
      have h : ‖mult hq η p‖ ≤ 2 ^ (p.1 + p.2) := by
        rw [mult, Complex.norm_real, Real.norm_eq_abs, pow_add]
        refine (abs_mellinMult_le hq _ _ η).trans ?_
        exact mul_le_mul (by exact_mod_cast (show p.1 + 1 ≤ 2 ^ p.1 from Nat.lt_two_pow_self))
          (by exact_mod_cast (show p.2 + 1 ≤ 2 ^ p.2 from Nat.lt_two_pow_self))
          (by positivity) (by positivity)
      rw [List.map_cons, List.prod_cons, norm_mul, show degree (p :: ps) =
        p.1 + p.2 + degree ps from rfl, pow_add]
      exact mul_le_mul h ih (norm_nonneg _) (by positivity)
  rw [modelTransform ι hq, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (norm_mellinTransform_phasePower_le ι hq _ η)).trans
    ((hb _).trans (pow_le_pow_right₀ (by norm_num) (by have := size_control w; omega)))

omit [Fact (ringChar K ≠ 2)] in
private theorem inverseRow [Fintype (MulChar K ℂ)] (F : Kˣ → ℂ) (x : Kˣ) :
    ∑ η : MulChar K ℂ, mellinTransform F η * η (x⁻¹ : Kˣ).val =
      (Fintype.card Kˣ : ℂ) * F x := by
  simp only [mellinTransform, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [mul_left_comm _ (F _), ← map_mul, ← Units.val_mul, ← mul_sum, orthog,
    mul_inv_eq_one, mul_ite, mul_zero]
  simp [mul_comm]

private theorem rowApprox {w : OpenPath} (hw : Pure w) (x : Kˣ) :
    ‖(evalOpenPath K hq w 1 x : ℂ) - modelRow ι w x‖ ≤
      8 * 2 ^ wordComplexity w / Real.sqrt q := by
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
  let F := fun y => (evalOpenPath K hq w 1 y : ℂ)
  let D := fun η : MulChar K ℂ =>
    (covWordEig hq w η - mellinTransform (modelRow ι w) η) * η (x⁻¹ : Kˣ).val
  have he (η : MulChar K ℂ) : mellinTransform F η = covWordEig hq w η := by
    simpa only [mellinTransform, F, mul_comm, Units.val_one, MulChar.map_one, mul_one,
      one_mul] using word_action hq hw η 1
  have hz (η : MulChar K ℂ) (ha : η ^ 4 ≠ 1) : D η = 0 := by
    unfold D
    rw [modelTransform ι hq,
      mellinTransform_phasePower_of_admissible ι η hq _ ha,
      product_formula hq w (regular_of_four ha), sub_self, zero_mul]
  have hb (η : MulChar K ℂ) : ‖D η‖ ≤ 2 * 2 ^ wordComplexity w := by
    have hx : ‖η (x⁻¹ : Kˣ).val‖ = 1 :=
      Complex.norm_eq_one_of_mem_rootsOfUnity (η.apply_mem_rootsOfUnity x⁻¹)
    unfold D
    rw [norm_mul, hx, mul_one, two_mul]
    exact (norm_sub_le ..).trans (add_le_add ((norm_eig_le hq w η).trans
      (openPathNormBound_le_two_pow_complexity w)) (modelTransformBound ι hq w η))
  let b := univ.filter (fun η : MulChar K ℂ => η ^ 4 = 1)
  have : IsCyclic (MulChar K ℂ) :=
    (MulChar.mulEquiv_units K ℂ).some.isCyclic.mpr inferInstance
  have hc : (b.card : ℝ) ≤ 4 := by
    exact_mod_cast (show b.card ≤ 4 from IsCyclic.card_pow_eq_one_le (by decide))
  have ht : (Fintype.card Kˣ : ℂ) * (F x - modelRow ι w x) = ∑ η ∈ b, D η := by
    rw [mul_sub, ← inverseRow, ← inverseRow, ← sum_sub_distrib]
    simp only [he, ← sub_mul]
    exact (sum_subset (filter_subset _ _) (fun η hη hn =>
      hz η (fun h => hn (mem_filter.mpr ⟨hη, h⟩)))).symm
  change ‖F x - _‖ ≤ _
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right (sqrt_card_le_card_units hq) (norm_nonneg _)).trans ?_
  rw [← Complex.norm_natCast, ← norm_mul, ht]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun η _ => hb η).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

omit [Fact (ringChar K ≠ 2)] in
/-- Every covariant word has a small first row off the identity, including
words containing conference steps and words with a nonzero diagonal term. -/
theorem abs_evalOpenPath_one_off_one {w : OpenPath} (hw : Pure w) (x : Kˣ) (hx : x ≠ 1) :
    |evalOpenPath K hq w 1 x| ≤ 10 * 20 ^ wordComplexity w / Real.sqrt q := by
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  refine (norm_le_norm_sub_add _ (modelRow ι w x)).trans
    ((add_le_add (rowApprox ι hq hw x) (modelBound ι hq w x hx)).trans ?_)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : (2 : ℝ) ^ wordComplexity w ≤ 20 ^ wordComplexity w := by gcongr; norm_num
  linarith

end PureBlock

section Counting

local notation "R" => permTorusMat K permRr
local notation "J" => permTorusMat K permRj

private def step (t : Kˣ) : Matrix Kˣ Kˣ ℝ :=
  Matrix.of fun x y => if (y : K) = 1 - t.val * x.val then 1 else 0

private theorem expandR (f : Kˣ → ℝ) :
    convMat f * R = ∑ t : Kˣ, f t • step t := by
  ext x y
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Fintype.sum_equiv (Equiv.mulRight x⁻¹) _ _ fun z => ?_
  simp only [convMat_apply, Equiv.coe_mulRight, AppendixASheaf.permTorusMat_permRr_apply,
    Matrix.smul_apply, smul_eq_mul, step, Matrix.of_apply, ← Units.val_mul,
    inv_mul_cancel_right]

private def turn (r : Bool) (x : Kˣ) : Kˣ := if r then x⁻¹ else x

private def hits (r : Bool) (t u v : Kˣ) (x : Kˣ) : ℝ :=
  if (turn r x).val = 1 - v.val * (1 - u.val * (1 - t.val * x.val)) then 1 else 0

private def missY (r : Bool) (t v : Kˣ) : ℝ :=
  if (turn r t⁻¹).val = 1 - v.val then 1 else 0

private def missZ (t u : Kˣ) : ℝ := if 1 - t.val = u.val⁻¹ then 1 else 0

omit [Fintype K] [DecidableEq K] in
private theorem turn_one (r : Bool) (x : Kˣ) : (turn r x).val = 1 ↔ x = 1 := by
  rw [← Units.val_one (α := K), Units.val_inj]
  cases r <;> simp [turn]

private theorem stepEntry (r : Bool) (t u v x : Kˣ) :
    (step t * (step u * step v)) x (turn r x) = hits r t u v x -
      (if x = t⁻¹ then missY r t v else 0) - (if x = 1 then missZ t u else 0) := by
  let y := 1 - t.val * x.val
  let z := 1 - u.val * y
  have hy : y = 0 ↔ x = t⁻¹ := by
    rw [show y = 1 - t.val * x.val from rfl, sub_eq_zero, eq_comm, ← Units.val_mul,
      ← Units.val_one (α := K), Units.val_inj, mul_eq_one_iff_inv_eq, eq_comm]
  have hz : z = 0 ↔ y = u.val⁻¹ := by
    rw [show z = 1 - u.val * y from rfl, sub_eq_zero, eq_comm,
      mul_eq_one_iff_inv_eq₀ u.ne_zero, eq_comm]
  rw [Matrix.mul_apply]
  simp only [step, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  by_cases h : x = t⁻¹
  · have he := hy.mpr h
    have h' : 1 - t.val * x.val = 0 := he
    simp only [h', Units.ne_zero, ↓reduceIte, sum_const_zero, hits, mul_zero, sub_zero, mul_one]
    by_cases hx : t = 1
    · simp [h, hx, missY, missZ, u.ne_zero.symm]
    simp [h, missY, hx]
  let a := Units.mk0 y (mt hy.mp h)
  rw [sum_eq_single a (fun b _ hb =>
    ite_eq_right fun e : b.val = 1 - t.val * x.val => hb (Units.ext e)) (by simp),
    ite_eq_left (show a.val = 1 - t.val * x.val from rfl), Matrix.mul_apply]
  simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul, ite_eq_right h]
  change (∑ b : Kˣ, if b.val = z then
    (if (turn r x).val = 1 - v.val * b.val then (1 : ℝ) else 0) else 0) =
      (if (turn r x).val = 1 - v.val * z then 1 else 0) - 0 - _
  by_cases h' : z = 0
  · simp only [h', Units.ne_zero, ↓reduceIte, sum_const_zero, mul_zero, sub_zero, turn_one]
    by_cases hx : x = 1
    · have e := hz.mp h'
      simp [y, hx] at e
      simp [hx, missZ, e]
    simp [hx]
  let b := Units.mk0 z h'
  rw [sum_eq_single b (fun c _ hc => ite_eq_right fun e : c.val = z => hc (Units.ext e)) (by simp),
    ite_eq_left (show b.val = z from rfl), sub_zero]
  have he : (if x = 1 then missZ t u else 0) = 0 := by
    split
    · rename_i hx
      have e := mt hz.mpr h'
      simp [y, hx] at e
      simp [missZ, e]
    rfl
  rw [he, sub_zero]
  rfl

private def chain (r : Bool) (f g h : Kˣ → ℝ) :=
  convMat f * R * (convMat g * R * (convMat h * R)) * (if r then J else 1)

private theorem countTrace (r : Bool) (f g h : Kˣ → ℝ) :
    (chain r f g h).trace = ∑ t, f t * ∑ u, g u * ∑ v, h v *
      ((∑ x, hits r t u v x) - missY r t v - missZ t u) := by
  have e (t u v : Kˣ) :
      (step t * (step u * step v) * (if r then J else 1)).trace =
        (∑ x, hits r t u v x) - missY r t v - missZ t u := by
    have a (x : Kˣ) : (step t * (step u * step v) * (if r then J else 1)) x x =
        (step t * (step u * step v)) x (turn r x) := by
      cases r <;> simp [turn, mul_permRj_apply]
    simp only [Matrix.trace, Matrix.diag_apply, a, stepEntry, sum_sub_distrib,
      sum_ite_eq', mem_univ, ↓reduceIte]
  simp only [chain, expandR, Matrix.sum_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, e, mul_sum]
  rw [sum_comm]
  conv_lhs =>
    enter [2, u]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun u _ =>
    sum_congr rfl fun v _ => by ring

end Counting

section Estimate

variable {f g h : Kˣ → ℝ} {A B C : ℝ}

private theorem productSum (hf : Quartet.matOpNormLe (convMat f) A)
    (hg : Quartet.matOpNormLe (convMat g) B) (hh : Quartet.matOpNormLe (convMat h) C) :
    |∑ t, f t * ∑ u, g u * h (-(t * u)⁻¹)| ≤ A * B * C := by
  let k := fun y : Kˣ => h (-y⁻¹)
  have hk : ∑ y, k y ^ 2 ≤ C ^ 2 := by
    refine le_trans (le_of_eq ?_) (sum_sq_le_of_matOpNormLe_convMat hh)
    exact Equiv.sum_comp ((Equiv.inv Kˣ).trans (Equiv.neg Kˣ)) (fun y => h y ^ 2)
  have e (t : Kˣ) : ∑ u, g u * h (-(t * u)⁻¹) = (convMat g).mulVec k t := by
    refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun u => ?_
    simp [convMat, k, mul_comm t u]
  have h₀ := hg.2 k
  simp only [dotProduct, ← sq] at h₀
  have ha := hf.1
  have hb := hg.1
  have hc := hh.1
  simp_rw [e]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_assoc, mul_pow, mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul
    (sum_sq_le_of_matOpNormLe_convMat hf)
    (h₀.trans (mul_le_mul_of_nonneg_left hk (sq_nonneg _))) (by positivity) (by positivity))

private theorem matching (hf : Quartet.matOpNormLe (convMat f) A)
    (hg : Quartet.matOpNormLe (convMat g) B)
    (a b : Kˣ → K) (ha : Function.Injective a) (hb : Function.Injective b)
    (k : Kˣ → Kˣ → ℝ) (hc : 0 ≤ C) (hk : ∀ t u, a t = b u → |k t u| ≤ C) :
    |∑ t, f t * ∑ u, g u * (if a t = b u then k t u else 0)| ≤ A * B * C := by
  let S := univ.filter fun p : Kˣ × Kˣ => a p.1 = b p.2
  have h₁ : Set.InjOn Prod.fst (S : Set (Kˣ × Kˣ)) := by
    intro x hx y hy e
    exact Prod.ext e (hb (((mem_filter.mp hx).2.symm.trans
      (congrArg a e)).trans (mem_filter.mp hy).2))
  have h₂ : Set.InjOn Prod.snd (S : Set (Kˣ × Kˣ)) := by
    intro x hx y hy e
    exact Prod.ext (ha (((mem_filter.mp hx).2.trans
      (congrArg b e)).trans (mem_filter.mp hy).2.symm)) e
  have proj {l : Kˣ → ℝ} {D : ℝ} (hl : Quartet.matOpNormLe (convMat l) D)
      (p : Kˣ × Kˣ → Kˣ) (hi : Set.InjOn p (S : Set (Kˣ × Kˣ))) :
      ∑ x ∈ S, |l (p x)| ^ 2 ≤ D ^ 2 := by
    simp only [sq_abs]
    rw [← sum_image (f := fun y => l y ^ 2) hi]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (sum_sq_le_of_matOpNormLe_convMat hl)
  have eq : (∑ t, f t * ∑ u, g u * (if a t = b u then k t u else 0)) =
      ∑ p ∈ S, f p.1 * (g p.2 * k p.1 p.2) := by
    simp only [S, sum_filter, Fintype.sum_prod_type, mul_sum, mul_ite, mul_zero]
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (show ∑ p ∈ S, |f p.1| * |g p.2| ≤ A * B from ?_) hc))
  · rw [sum_mul]
    refine sum_le_sum fun p hp => ?_
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk _ _ (mem_filter.mp hp).2) (by positivity)
  have ha' := hf.1
  have hb' := hg.1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul (proj hf _ h₁) (proj hg _ h₂) (by positivity) (by positivity))

private theorem missBound (hf : Quartet.matOpNormLe (convMat f) A)
    (hg : Quartet.matOpNormLe (convMat g) B) :
    |∑ t, f t * ∑ u, g u * missZ t u| ≤ A * B := by
  simpa only [missZ, mul_one] using matching hf hg (fun x => 1 - x.val)
    (fun y => y.val⁻¹) (fun _ _ e => Units.ext (sub_right_injective e))
    (fun _ _ e => Units.ext (inv_injective e)) (fun _ _ => 1) zero_le_one
    (fun _ _ _ => (abs_one (α := ℝ)).le)

private theorem missBoundY (r : Bool) (hf : Quartet.matOpNormLe (convMat f) A)
    (hh : Quartet.matOpNormLe (convMat h) C) :
    |∑ t, f t * ∑ v, h v * missY r t v| ≤ A * C := by
  have hi : Function.Injective (fun t : Kˣ => (turn r t⁻¹).val) := by
    intro x y e
    apply Units.ext
    cases r <;> simpa [turn] using e
  simpa only [missY, mul_one] using matching hf hh _ (fun v => 1 - v.val) hi
    (fun _ _ e => Units.ext (sub_right_injective e)) (fun _ _ => 1) zero_le_one
    (fun _ _ _ => (abs_one (α := ℝ)).le)

end Estimate

section Affine

private theorem affineHits (t u v : Kˣ) :
    (∑ x, hits false t u v x) =
      1 - missZ u v - (if v = -(t * u)⁻¹ then 1 else 0) +
        (if v = -(t * u)⁻¹ then q * missZ t u else 0) := by
  let a := 1 + t.val * u.val * v.val
  let c := 1 - v.val * (1 - u.val)
  have ha : a = 0 ↔ v = -(t * u)⁻¹ := by
    rw [show a = 1 + t.val * u.val * v.val from rfl, add_comm, add_eq_zero_iff_eq_neg,
      ← Units.val_mul, ← Units.val_mul, ← Units.val_one (α := K), ← Units.val_neg,
      Units.val_inj, ← eq_inv_mul_iff_mul_eq, mul_neg_one]
  have hc : c = 0 ↔ 1 - u.val = v.val⁻¹ := by
    unfold c
    rw [sub_eq_zero, eq_comm, mul_eq_one_iff_inv_eq₀ v.ne_zero, eq_comm]
  have e (x : Kˣ) : hits false t u v x = if a * x.val = c then 1 else 0 := by
    unfold hits
    congr 1
    change (x.val = 1 - v.val * (1 - u.val * (1 - t.val * x.val))) = _
    apply propext
    unfold a c
    constructor <;> intro h <;> linear_combination h
  simp_rw [e]
  rw [sum_units_eq_sub (fun x => if a * x = c then (1 : ℝ) else 0), mul_zero]
  have hz : (if (0 : K) = c then (1 : ℝ) else 0) = missZ u v := by
    simp only [eq_comm (a := (0 : K)), hc, missZ]
  rw [hz]
  by_cases h : v = -(t * u)⁻¹
  · have eq : 1 - u.val = v.val⁻¹ ↔ 1 - t.val = u.val⁻¹ := by
      rw [h, Units.val_neg, inv_neg, Units.val_inv_eq_inv_val, inv_inv, Units.val_mul]
      rw [eq_comm (b := u.val⁻¹), ← mul_eq_one_iff_inv_eq₀ u.ne_zero]
      constructor <;> intro he <;> linear_combination -he
    have em : missZ u v = missZ t u := by simp only [missZ, eq]
    simp only [ha.mpr h, zero_mul, sum_const, card_univ, nsmul_eq_mul, hz, em, ite_eq_left h]
    ring
  have hn := mt ha.mp h
  simp only [← eq_inv_mul_iff_mul_eq₀ hn, sum_ite_eq', mem_univ, ↓reduceIte, h,
    sub_zero, add_zero]

end Affine

section Bounds

local notation "R" => permTorusMat K permRr
local notation "J" => permTorusMat K permRj

variable {f g h : Kˣ → ℝ} {A B C D : ℝ}

private def residual (r : Bool) (f g h : Kˣ → ℝ) :=
  (∑ t, f t) * ((∑ u, g u) * ∑ v, h v) -
    (∑ t, f t * ∑ v, h v * missY r t v) * (∑ u, g u) -
    (∑ t, f t * ∑ u, g u * missZ t u) * ∑ v, h v

private theorem residual_le (r : Bool) (hf : Quartet.matOpNormLe (convMat f) A)
    (hg : Quartet.matOpNormLe (convMat g) B) (hh : Quartet.matOpNormLe (convMat h) C) :
    |residual r f g h| ≤ 3 * A * B * C := by
  have a := abs_sum_le_of_matOpNormLe_convMat hf
  have b := abs_sum_le_of_matOpNormLe_convMat hg
  have c := abs_sum_le_of_matOpNormLe_convMat hh
  have ha := hf.1
  have hb := hg.1
  unfold residual
  refine (abs_sub ..).trans ((add_le_add_left (abs_sub ..) _).trans ?_)
  simp only [abs_mul]
  refine (add_le_add (add_le_add (mul_le_mul a (mul_le_mul b c (abs_nonneg _) hb)
    (by positivity) ha) (mul_le_mul (missBoundY r hf hh) b (abs_nonneg _)
      (mul_nonneg ha hh.1))) (mul_le_mul (missBound hf hg) c (abs_nonneg _)
        (mul_nonneg ha hb))).trans_eq ?_
  ring

private theorem splitTrace (r : Bool) (f g h : Kˣ → ℝ) (F : Kˣ → Kˣ → Kˣ → ℝ)
    (he : ∀ t u v, (∑ x, hits r t u v x) = 1 + F t u v) :
    (chain r f g h).trace = residual r f g h +
      ∑ t, f t * ∑ u, g u * ∑ v, h v * F t u v := by
  rw [countTrace, residual]
  simp only [he, mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib,
    ← sum_mul]
  have extract (b : ℝ) (w : Kˣ → ℝ) (k : Kˣ → ℝ) :
      (∑ x, w x * (b * k x)) = b * ∑ x, w x * k x := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [extract]
  ring

private theorem spike (hf : Quartet.matOpNormLe (convMat f) A)
    (hg : Quartet.matOpNormLe (convMat g) B) (hd : 0 ≤ D) (hh : ∀ v ≠ 1, |h v| ≤ D) :
    |∑ t, f t * ∑ u, g u * (h (-(t * u)⁻¹) * missZ t u)| ≤ A * B * D := by
  simp only [missZ, mul_ite, mul_one, mul_zero]
  have bound (t u : Kˣ) (he : 1 - t.val = u.val⁻¹) : |h (-(t * u)⁻¹)| ≤ D := by
    apply hh
    intro e
    have h' : t.val * u.val = -1 := by
      have he' : t * u = -1 := by simpa using congrArg (fun z : Kˣ => -z⁻¹) e
      rw [← Units.val_mul, he', Units.val_neg, Units.val_one]
    have hz := (mul_eq_one_iff_inv_eq₀ u.ne_zero).mpr he.symm
    exact u.ne_zero (by linear_combination hz + h')
  simpa only [mul_ite, mul_zero] using
    matching hf hg (fun x => 1 - x.val) (fun y => y.val⁻¹)
      (fun _ _ e => Units.ext (sub_right_injective e))
      (fun _ _ e => Units.ext (inv_injective e)) _ hd bound

end Bounds

section Reflection

local notation "R" => permTorusMat K permRr
variable {f g h : Kˣ → ℝ} {A B C D : ℝ}

private theorem expandAffine (f g h : Kˣ → ℝ) :
    (chain false f g h).trace =
      residual false f g h -
        (∑ t, f t) * (∑ u, g u * ∑ v, h v * missZ u v) -
        (∑ t, f t * ∑ u, g u * h (-(t * u)⁻¹)) +
        q * ∑ t, f t * ∑ u, g u * (h (-(t * u)⁻¹) * missZ t u) := by
  let F := fun t u v : Kˣ => -missZ u v - (if v = -(t * u)⁻¹ then 1 else 0) +
    (if v = -(t * u)⁻¹ then q * missZ t u else 0)
  rw [splitTrace false f g h F (fun t u v => by rw [affineHits]; unfold F; ring)]
  simp only [F, mul_add, mul_sub, mul_neg, mul_ite, mul_one, mul_zero, sum_add_distrib,
    sum_sub_distrib, sum_neg_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← sum_mul]
  simp only [mul_sum, mul_left_comm q]
  ring

/-- The full-size fibers occur on the graph of a bijection off the punctures.
Only the third kernel needs a pointwise estimate, and only off the identity. -/
theorem abs_trace_three_reflections (hf : Quartet.matOpNormLe (convMat f) A)
    (hg : Quartet.matOpNormLe (convMat g) B) (hh : Quartet.matOpNormLe (convMat h) C)
    (hd : 0 ≤ D) (hs : ∀ v ≠ 1, |h v| ≤ D) :
    |(convMat f * R * convMat g * R * convMat h * R).trace| ≤
      5 * A * B * C + q * (A * B * D) := by
  have he : convMat f * R * convMat g * R * convMat h * R = chain false f g h := by
    simp [chain, Matrix.mul_assoc]
  rw [he, expandAffine]
  have a := abs_sum_le_of_matOpNormLe_convMat hf
  have b := missBound hg hh
  have c := productSum hf hg hh
  have d := spike hf hg hd hs
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (abs_sub ..).trans ((add_le_add_left (abs_sub ..) _).trans ?_)
    rw [abs_mul]
    exact (add_le_add (add_le_add (residual_le false hf hg hh)
      (mul_le_mul a b (abs_nonneg _) hf.1)) c).trans_eq (by ring)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ q)]
  exact mul_le_mul_of_nonneg_left d (by positivity)

end Reflection

/-- A reflection with a choice of coordinates at each end. -/
def orient (i j : Bool) : Mark :=
  (if i then permRj else 1) * permRr * (if j then permRj else 1)

section Orientation

local notation "R" => permTorusMat K permRr
local notation "J" => permTorusMat K permRj

private def swapEnds (K : Type) [Field K] [Fintype K] [DecidableEq K] (i : Bool) :=
  permTorusMat K (if i then permRj else 1)

private theorem orient_eq (i j : Bool) :
    permTorusMat K (orient i j) = swapEnds K i * R * swapEnds K j := by
  cases i <;> cases j <;>
    simp [orient, swapEnds, j_perm, perm_j, Row5PunctureAndRuleCombinatorics.permTorusMat_one]

private theorem straightBlock (hq : Fintype.card K % 4 = 1) (i j : Bool)
    {X : Matrix Kˣ Kˣ ℝ} {A : ℝ} (hx : Cov (xor i j) false X)
    (hm : Quartet.matOpNormLe X A) :
    ∃ f, swapEnds K i * X * swapEnds K j = convMat f ∧ Quartet.matOpNormLe (convMat f) A := by
  have hv (b : Bool) : Cov b false (swapEnds K b) := by
    cases b
    · rw [swapEnds, ite_eq_right (by decide : false ≠ true),
        Row5PunctureAndRuleCombinatorics.permTorusMat_one]
      intro x y t
      simp [Matrix.one_apply, scale, twist]
    exact cov_letter hq (s := .det (.perm permRj)) (.inr rfl)
  have hw := ((hv i).mul hx).mul (hv j)
  rw [show xor (xor i (xor i j)) j = false by cases i <;> cases j <;> rfl] at hw
  have hn (b : Bool) : Quartet.matOpNormLe (swapEnds K b) 1 := matOpNormLe_permTorusMat' _
  have he := convolution_of_balanced hw
  refine ⟨_, he, ?_⟩
  rw [← he]
  simpa using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul (hn i) hm) (hn j)

private theorem fixMellin (hq : Fintype.card K % 4 = 1) (i : Bool) (m n : ℕ) :
    swapEnds K i * mellinOp K hq m n * swapEnds K i = mellinOp K hq m n := by
  cases i
  · simp [swapEnds, Row5PunctureAndRuleCombinatorics.permTorusMat_one]
  change J * _ * J = _
  rw [← mellinMat_mul_invPerm, Matrix.mul_assoc, show (J) * J = 1 from permJ_mul_permJ,
    Matrix.mul_one]

/-- Two arbitrary blocks with dilation covariance and a single Mellin operator.
The two choices at the Mellin operator agree because inversion commutes with it. -/
theorem abs_trace_oriented_three_mellin (hq : Fintype.card K % 4 = 1)
    (i j k l b : Bool) {X Y : Matrix Kˣ Kˣ ℝ} {A B : ℝ}
    (hx : Cov (xor b i) false X) (hy : Cov (xor j k) false Y)
    (ha : Quartet.matOpNormLe X A) (hb : Quartet.matOpNormLe Y B) (m n : ℕ) :
    |(X * permTorusMat K (orient i j) * Y * permTorusMat K (orient k l) *
      mellinOp K hq m n * permTorusMat K (orient l b)).trace| ≤
      5 * A * B * (((m : ℝ) + 1) * (n + 1)) +
        q * (A * B * (2 * 5 ^ (m + n) / Real.sqrt q)) := by
  obtain ⟨f, ef, hf⟩ := straightBlock hq b i hx ha
  obtain ⟨g, eg, hg⟩ := straightBlock hq j k hy hb
  have hc := matOpNormLe_mellinOp_uncond hq m n
  rw [mellinOp_eq_convMat_mellinKernel] at hc
  have h := abs_trace_three_reflections hf hg hc (by positivity)
    (abs_mellinKernel_off_one hq m n)
  rw [← ef, ← eg, ← mellinOp_eq_convMat_mellinKernel, ← fixMellin hq l] at h
  simp only [orient_eq, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ (swapEnds K b)]
  simpa only [Matrix.mul_assoc] using h

/-- An entire third block can supply the off-diagonal estimate. The two other
blocks need only have the indicated dilation covariance and operator bounds. -/
theorem abs_trace_oriented_three_blocks (hq : Fintype.card K % 4 = 1)
    (i j k l a b : Bool) {X Y : Matrix Kˣ Kˣ ℝ} {A B : ℝ}
    (hx : Cov (xor b i) false X) (hy : Cov (xor j k) false Y)
    (ha : Quartet.matOpNormLe X A) (hb : Quartet.matOpNormLe Y B)
    {s : OpenPath} (hs : Pure s) (hi : parity invBit s = xor l a)
    (hc : parity charBit s = false) :
    |(X * permTorusMat K (orient i j) * Y * permTorusMat K (orient k l) *
      evalOpenPath K hq s * permTorusMat K (orient a b)).trace| ≤
      5 * A * B * openPathNormBound s +
        q * (A * B * (10 * 20 ^ wordComplexity s / Real.sqrt q)) := by
  obtain ⟨f, ef, hf⟩ := straightBlock hq b i hx ha
  obtain ⟨g, eg, hg⟩ := straightBlock hq j k hy hb
  have hcov := cov_path hq hs
  rw [hi, hc] at hcov
  obtain ⟨h, eh, hh⟩ := straightBlock hq l a hcov (matOpNormLe_evalOpenPath_uncond hq s)
  have ho (v : Kˣ) (hv : v ≠ 1) : |h v| ≤ 10 * 20 ^ wordComplexity s / Real.sqrt q := by
    have he := congrArg (fun M : Matrix Kˣ Kˣ ℝ => M 1 v) eh.symm
    simp only [convMat_apply, inv_one, mul_one] at he
    rw [he]
    cases l <;> cases a <;>
      simp only [swapEnds, Bool.false_eq_true, ↓reduceIte,
        Row5PunctureAndRuleCombinatorics.permTorusMat_one, Matrix.one_mul, Matrix.mul_one,
        mul_permRj_apply, permRj_mul_apply, inv_one] <;>
      exact abs_evalOpenPath_one_off_one hq hs _ (by simp [hv])
  have h' := abs_trace_three_reflections hf hg hh (by positivity) ho
  rw [← ef, ← eg, ← eh] at h'
  simp only [orient_eq, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ (swapEnds K b)]
  simpa only [Matrix.mul_assoc] using h'

end Orientation

abbrev markStep (π : Mark) := OpenLetter.det (.perm π)

/-- Three reflection factors up to independent changes of coordinates at the
ends of each block. All three blocks may contain arbitrarily many insertions. -/
def IsThreeReflectionPath := RotClosure fun w =>
  ∃ (p r s : OpenPath) (i j k l a b : Bool),
    w = p ++ [markStep (orient i j)] ++ r ++
      [markStep (orient k l)] ++ s ++ [markStep (orient a b)] ∧
    Row5ArbitraryDegreeMobiusClosurePush.Balanced (xor b i) p ∧
    Row5ArbitraryDegreeMobiusClosurePush.Balanced (xor j k) r ∧
    Pure s ∧ parity invBit s = xor l a ∧ parity charBit s = false

private theorem scaleEstimate (hq : Fintype.card K % 4 = 1)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (5 * A + q * (10 * B / Real.sqrt q)) / N ≤
      (7 * A + 13 * B) / Real.sqrt q := by
  rw [card_units_real hq]
  have hq5 := five_le_card hq
  have hs : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by linarith)
  calc
    _ ≤ (5 * A + 10 * B) * (Real.sqrt q / (q - 1)) := by
      rw [← mul_div_assoc, ← mul_div_assoc, mul_comm q, mul_div_assoc,
        show q / Real.sqrt q = Real.sqrt q by
          rw [div_eq_iff (by positivity), Real.mul_self_sqrt (by positivity)]]
      apply div_le_div_of_nonneg_right _ (by linarith)
      nlinarith
    _ ≤ (5 * A + 10 * B) * (5 / 4 / Real.sqrt q) :=
      mul_le_mul_of_nonneg_left (sqrt_div_card_sub_one_le hq) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem normThree (hq : Fintype.card K % 4 = 1) (p r : OpenPath)
    (s : OpenPath) (i j k l a b : Bool)
    (hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced (xor b i) p)
    (hr : Row5ArbitraryDegreeMobiusClosurePush.Balanced (xor j k) r)
    (hs : Pure s) (hi : parity invBit s = xor l a) (hc : parity charBit s = false) :
    let w := p ++ [markStep (orient i j)] ++ r ++
      [markStep (orient k l)] ++ s ++ [markStep (orient a b)]
    |openPathNormTrace K hq w| ≤ 20 * 64 ^ wordComplexity w / Real.sqrt q := by
  intro w
  let A := openPathNormBound p
  let B := openPathNormBound r
  let C := openPathNormBound s
  let D : ℝ := 20 ^ wordComplexity s
  have ha : 0 ≤ A := (openPathNormBound_le p).1
  have hb : 0 ≤ B := (openPathNormBound_le r).1
  have hc₁ : C ≤ 64 ^ wordComplexity s := (openPathNormBound_le s).2
  have hd : D ≤ 64 ^ wordComplexity s :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have aux {E : ℝ} (he : 0 ≤ E) (h : E ≤ 64 ^ wordComplexity s) :
      A * B * E ≤ 64 ^ wordComplexity w := by
    refine (mul_le_mul (mul_le_mul (openPathNormBound_le p).2 (openPathNormBound_le r).2 hb
      (by positivity)) h he (by positivity)).trans ?_
    rw [← pow_add, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    simp only [w, wordComplexity_append, wordComplexity_cons, wordComplexity_nil]
    omega
  have h := abs_trace_oriented_three_blocks hq i j k l a b (hp K hq) (hr K hq)
    (matOpNormLe_evalOpenPath_uncond hq p) (matOpNormLe_evalOpenPath_uncond hq r) hs hi hc
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos]
  simp only [w, evalOpenPath_append, evalOpenPath, markStep, evalOpenLetter, evalDetLetter,
    Matrix.mul_one]
  refine (div_le_div_of_nonneg_right h card_units_real_pos.le).trans ?_
  have hc' : 0 ≤ C := (openPathNormBound_le s).1
  have hd' : 0 ≤ D := by unfold D; positivity
  refine le_trans (b := (7 * (A * B * C) + 13 * (A * B * D)) / Real.sqrt q) ?_ ?_
  · convert scaleEstimate hq (mul_nonneg (mul_nonneg ha hb) hc')
      (mul_nonneg (mul_nonneg ha hb) hd') using 1
    unfold A B C D
    ring
  exact div_le_div_of_nonneg_right (by linarith [aux hc' hc₁, aux hd' hd]) (by positivity)

theorem openWordCancellationOn_threeReflection :
    OpenWordCancellationOn IsThreeReflectionPath := by
  apply openWordCancellationOn_rotClosure
  refine ⟨20, 64, by norm_num, by norm_num, ?_⟩
  rintro w ⟨p, r, s, i, j, k, l, a, b, rfl, hp, hr, hs, hi, hc⟩ K _ _ _ hq _
  exact normThree hq p r s i j k l a b hp hr hs hi hc

def IsPostWave60ResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave59IResidualMellinOnlyPath w ∧ ¬ IsThreeReflectionPath w

theorem cliqueBound_c68634297_of_marginal_and_postWave60Residual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave60ResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  apply cliqueBound_c68634297_of_marginal_and_postWave59IResidual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_threeReflection hres).mono
    fun w hw => ?_
  by_cases h : IsThreeReflectionPath w
  · exact .inl h
  exact .inr ⟨hw, h⟩

theorem cliqueBound_c68634297_of_marginal_and_postWave60Residual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave60ResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr
    (cliqueBound_c68634297_of_marginal_and_postWave60Residual hmarg hres)

section Witnesses

open Row5EvenInversionAndPureCovariantClosure (net net_append net_square_rot)
open Row5MaskedMobiusBlocksClosurePush

private theorem middleSplit {r s p : OpenPath} {a b c d : Mark}
    (hd : d = permRr ∨ d = cycleP) (hs : Pure s)
    (he : r ++ markStep a :: (s ++ markStep b :: p) =
      [mm, markStep c, mm, markStep d, mm]) : r = [mm] ∧ s = [mm] ∧ p = [mm] := by
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨t, l⟩⟩⟩⟩
  · simp [mm, markStep] at he
  · rcases s with _ | ⟨y, _ | ⟨z, l⟩⟩
    · simp [mm, markStep] at he
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      exact ⟨by rw [he.1], by rw [he.2.2.1], he.2.2.2.2⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      have h := hs z (by simp)
      rw [he.2.2.2.1] at h
      change d = 1 ∨ d = permRj at h
      rcases hd with rfl | rfl <;> exact absurd h (by decide)
  · simp [mm, markStep] at he
  · cases s with
    | nil => simp [mm, markStep] at he
    | cons => simp only [List.length_cons, List.length_nil] at hl; omega
  · simp only [List.length_cons] at hl
    omega

/-- The lone final inversion prevents simultaneous alignment. -/
theorem postWave59WitnessPath_survives_60 :
    IsMellinOnlyPath postWave59WitnessPath ∧ AdmissibleOpenPath postWave59WitnessPath ∧
      IsPostWave60ResidualMellinOnlyPath postWave59WitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave59WitnessPath_survives_59I
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, p, r, s, i, j, k, l, a, b, he, hp, hr, hs, hi, -⟩
  have rot : List.IsRotated postWave59WitnessPath (markStep (orient i j) ::
      (r ++ markStep (orient k l) :: (s ++ markStep (orient a b) :: p))) := by
    rw [e]
    refine List.isRotated_append.trans ?_
    rw [he]
    simpa using (List.isRotated_append (l := p)
      (l' := [markStep (orient i j)] ++ r ++
        [markStep (orient k l)] ++ s ++ [markStep (orient a b)]))
  obtain ⟨σ, τ, _, hd, h⟩ := witnessRot rot
  obtain ⟨rfl, rfl, rfl⟩ := middleSplit hd hs h
  have ha : l = a := by
    change false = xor l a at hi
    cases l <;> cases a <;> first | rfl | contradiction
  subst a
  have hp' := Row5ArbitraryDegreeMobiusClosurePush.parity hp
  have hr' := Row5ArbitraryDegreeMobiusClosurePush.parity hr
  apply (by decide : net postWave59WitnessPath ^ 2 ≠ 1)
  rw [e]
  apply net_square_rot
  rw [he]
  change (orient i j * orient k l * orient l b) ^ 2 = 1
  exact (by decide : ∀ i j k l b : Bool, xor b i = false → xor j k = false →
    (orient i j * orient k l * orient l b) ^ 2 = 1) i j k l b hp' hr'

/-- The affine triple in bidegree (2,0). -/
abbrev threeReflectionWitness : OpenPath :=
  [.mellin 2 0, .det (.perm permRr), .mellin 2 0, .det (.perm permRr),
    .mellin 2 0, .det (.perm permRr)]

theorem threeReflectionWitness_closed : IsThreeReflectionPath threeReflectionWitness :=
  RotClosure.self ⟨[mm], [mm], [mm], false, false, false, false, false, false, rfl,
    balTwo, balTwo, by simp [Row5PureCovariantMarginalClosure.Pure, mm,
      IsOddInvDilationLetter], rfl, rfl⟩

theorem threeReflectionWitness_removed :
    ¬ IsPostWave60ResidualMellinOnlyPath threeReflectionWitness :=
  fun h => h.2 threeReflectionWitness_closed

open Row5EvenInversionAndPureCovariantClosure (net_det mark IsEvenInversionCovPath)

private theorem noCovTriple
    (hw : IsOddInversionCovPath threeReflectionWitness ∨
      IsEvenInversionCovPath threeReflectionWitness) : False := by
  have stop {p r : OpenPath} (hp : threeReflectionWitness = p ++ r) :
      net (r ++ p) ≠ 1 ∧ net (r ++ p) ≠ permRj := by
    by_contra h
    rcases rotClosure_six (P := fun w => ¬ (net w ≠ 1 ∧ net w ≠ permRj))
      ⟨p, r, hp, h⟩ with h | h | h | h | h | h <;> exact h (by decide)
  have test {w : OpenPath} (h : ∀ s ∈ w, IsDiagLetter s ∨ IsOddInvDilationLetter s) :
      net w = 1 ∨ net w = permRj := by
    induction w with
    | nil => exact .inl rfl
    | cons s w ih =>
      have e : mark s = 1 ∨ mark s = permRj := by
        have h' := h s List.mem_cons_self
        match s with
        | .det (.perm _) => exact h'.resolve_left id
        | .det .confStep | .mellin .. | .ordinary _ | .det (.mask ..) => exact .inl rfl
      change mark s * net w = 1 ∨ mark s * net w = permRj
      rcases ih (fun t ht => h _ (by simp [ht])) with ht | ht <;>
        rcases e with he | he <;> simp [ht, he, permRj_mul_self]
  rcases hw with h | h <;>
    obtain ⟨p, r, hp, x, y, g, u, n, e, hs, l, z, he, m, a, ha, hm, hc, -⟩ := h <;>
    have hn := stop hp <;>
    rw [e, net_append, net_append, net_det, detNormalForm_eq_of_collapseSteps hs,
      ← net_det, ← net_append, ← net_append, he] at hn <;>
    apply (not_or.mpr hn) <;> apply test <;> intro s h' <;>
    rw [List.mem_append, or_comm, ← List.mem_append, ha, List.mem_append] at h' <;>
    exact h'.imp (hm _) (hc _)

private theorem affineRot {π : Mark} {w : OpenPath}
    (h : List.IsRotated threeReflectionWitness (pp π :: w)) :
    ∃ σ τ, (σ = permRr ∨ σ = cycleP) ∧ (τ = permRr ∨ τ = cycleP) ∧
      w = [mm, pp σ, mm, pp τ, mm] := by
  refine ⟨permRr, permRr, .inl rfl, .inl rfl, ?_⟩
  rw [List.isRotated_iff_mem_map_range] at h
  obtain ⟨n, hn, e⟩ := List.mem_map.mp h
  have hn' : n < 7 := List.mem_range.mp hn
  interval_cases n <;> first | exact (List.cons.inj e).2.symm | cases (List.cons.inj e).1

private theorem affineOneBad {π : Equiv.Perm (Fin 3)} {p r : OpenPath} {i j : Bool}
    (hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced i p)
    (hr : Row5ArbitraryDegreeMobiusClosurePush.Balanced j r)
    (h : List.IsRotated threeReflectionWitness (pp π :: (p ++ r))) : False := by
  obtain ⟨σ, τ, hs, ht, he⟩ := affineRot h
  apply longBad hs ht (xor i j)
  rw [← he]
  intro K _ _ _ hq
  rw [evalOpenPath_append]
  exact (hp K hq).mul (hr K hq)

private theorem affineNoCut {π σ : Option (Equiv.Perm (Fin 3))} {p r : OpenPath} {i j : Bool}
    (hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced i p)
    (hr : Row5ArbitraryDegreeMobiusClosurePush.Balanced j r)
    (rot : List.IsRotated threeReflectionWitness (p ++ flank π ++ (r ++ flank σ))) :
    π = none ∧ σ = none := by
  cases π with
  | none =>
    cases σ with
    | none => exact ⟨rfl, rfl⟩
    | some σ =>
      simp only [flank, Option.toList_none, List.map_nil, List.append_nil] at rot
      rw [← List.append_assoc] at rot
      exact (affineOneBad (π := σ) hp hr (rot.trans List.isRotated_append)).elim
  | some π =>
    rw [List.append_assoc] at rot
    have h := rot.trans List.isRotated_append
    exfalso
    cases σ with
    | none =>
      apply affineOneBad (π := π) hr hp
      simpa [flank, pp] using h
    | some σ =>
      have a : List.IsRotated threeReflectionWitness (pp π :: (r ++ pp σ :: p)) := by
        simpa [flank, pp] using h
      obtain ⟨ρ, τ, hs, ht, he⟩ := affineRot a
      rcases splitFive he with rfl | rfl
      · exact shortBad hs j hr
      exact shortBad ht i hp

private theorem affinePrior :
    IsMellinOnlyPath threeReflectionWitness ∧ AdmissibleOpenPath threeReflectionWitness ∧
      IsPostWave55ResidualMellinOnlyPath threeReflectionWitness := by
  have hm : IsMellinOnlyPath threeReflectionWitness := fun s hs d h => by subst h; simp at hs
  have ha : AdmissibleOpenPath threeReflectionWitness := by
    refine ⟨⟨_, List.mem_cons_self, rfl⟩, ?_⟩
    simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append]
    decide
  have hx : ∀ x y : OpenPath, threeReflectionWitness = x ++ y → Excluded (y ++ x) := by
    intro x y e
    by_contra hn
    rcases rotClosure_six (P := fun r => ¬ Excluded r) ⟨x, y, e, hn⟩ with
       h | h | h | h | h | h <;>
      apply h <;> refine excludeSix (by simp) (by decide) (by simp) ?_
        (by simp [collapsingGaps, witnessGap, gapPath])
        (by simp [collapsingGaps, witnessGap, gapPath]) (by decide) (by decide) rfl <;>
      simp [dilationLetter]
  refine ⟨hm, ha, ⟨isPostSingleUResidual_of hm ha (.inr (by decide)) hx, ?_⟩, ?_⟩
  · intro h
    rcases rotClosure_six h with h | h | h | h | h | h <;>
      exact not_twoUCollapseShape_of_blocks (by decide) h
  rintro (hs | h | h | h | hs)
  · rcases rotClosure_six hs with h | h | h | h | h | h <;>
      exact (Row5TwoPermMellinClosurePush.interior (by simp)).1 h
  · exact noCovTriple (.inl h)
  · exact noCovTriple (.inr h)
  · have h' := h.1.1 (.det (.perm permRr)) (by simp)
    exact absurd h' (by change ¬ (permRr = 1 ∨ permRr = permRj); decide)
  · rcases rotClosure_six hs with h | h | h | h | h | h <;>
      exact (Row5TwoPermMellinClosurePush.interior (by simp)).2 h

private theorem noAffineSlide {x y : OpenPath} (e : threeReflectionWitness = x ++ y)
    {s : OpenLetter} (hs : s ∈ y ++ x) : ¬ SlideLetter s := by
  have hm : s ∈ threeReflectionWitness := by
    rw [e, List.mem_append, or_comm]
    exact List.mem_append.mp hs
  simp only [threeReflectionWitness, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [SlideLetter, BridgeLetter, show permRr ≠ permRj by decide,
      show permRr ≠ 1 by decide]

private theorem affinePrior58 :
    IsMellinOnlyPath threeReflectionWitness ∧ AdmissibleOpenPath threeReflectionWitness ∧
      IsPostWave58ResidualMellinOnlyPath threeReflectionWitness := by
  obtain ⟨hm, ha, hr⟩ := affinePrior
  refine ⟨hm, ha, ⟨⟨hr, ?_⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨x, y, e, h⟩
    obtain ⟨p, s, v, he, hs⟩ := first_two h
    exact noAffineSlide e (by rw [he]; simp : s ∈ y ++ x) (.inr hs)
  · rintro ⟨x, y, e, p, i, rev, b, he, _⟩
    have hd : OpenLetter.det (.mask false true) ∈ threeReflectionWitness := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      cases rev <;> simp [tailBlock]
    simp [threeReflectionWitness] at hd
  · rintro ⟨x, y, e, p, r, g, u, he, hn, hg, _⟩
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil g hn
    exact noAffineSlide e (by rw [he]; simp [hs] : s ∈ y ++ x) (hg s hs)
  · rintro ⟨x, y, e, p, i, b, π, σ, he, _⟩
    have hd : letter (axis b) ∈ threeReflectionWitness := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      simp [cut]
    cases b <;> simp [threeReflectionWitness, letter, axis] at hd

private theorem threeReflectionWitness_prior59 :
    IsMellinOnlyPath threeReflectionWitness ∧ AdmissibleOpenPath threeReflectionWitness ∧
      IsPostWave59ResidualMellinOnlyPath threeReflectionWitness := by
  obtain ⟨hm, ha, hw⟩ := affinePrior58
  refine ⟨hm, ha, ⟨⟨hw, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨x, y, e, p, r, i, j, π, σ, eq, hp, hr, h⟩
    obtain ⟨rfl, rfl⟩ := affineNoCut (π := π) (σ := σ) hp hr (by
      rw [e, ← eq]
      exact List.isRotated_append)
    have hh := h.imp_right And.left
    cases i <;> cases j <;> revert hh <;>
      unfold IsDegFreeMobiusPair IsInverseMovingPair Moving <;> decide
  · rintro ⟨x, y, e, p, i, π, σ, a, l, b, c, f, he, _⟩
    have hd : letter (axis b) ∈ threeReflectionWitness := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      simp [maskedCut]
    cases b <;> simp [threeReflectionWitness, letter, axis] at hd
  · rintro ⟨x, y, e, p, r, i, j, π, σ, eq, hp, hr, h, _⟩
    obtain ⟨rfl, rfl⟩ := affineNoCut (π := π) (σ := σ) hp hr (by
      rw [e, ← eq]
      exact List.isRotated_append)
    exact h.elim (fun h => h.1 rfl) (fun h => h.1 rfl)

/-- This admissible example passed every earlier cut. -/
theorem threeReflectionWitness_survives_59I :
    IsMellinOnlyPath threeReflectionWitness ∧ AdmissibleOpenPath threeReflectionWitness ∧
      IsPostWave59IResidualMellinOnlyPath threeReflectionWitness := by
  obtain ⟨hm, ha, hw⟩ := threeReflectionWitness_prior59
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, ⟨a, b, h⟩, _⟩
  have he : OpenLetter.det (.mask a b) ∈ threeReflectionWitness := by
    rw [e, List.mem_append, or_comm, ← List.mem_append]
    exact h
  simp [threeReflectionWitness] at he

end Witnesses

section Twisted

local notation "χ" => fun x : K => (quadraticChar K x : ℝ)
local notation "R" => permTorusMat K permRr
local notation "J" => permTorusMat K permRj

/-- The root of the discriminant as a function of the first dilation. -/
def conicParameter (u v : Kˣ) : K :=
  (1 - v.val + u.val * v.val) ^ 2 / (4 * (u.val * v.val))

/-- Signed pushforward of the two kernels along the conic parameter. -/
def conicMass (g h : Kˣ → ℝ) (w : K) : ℝ :=
  ∑ p ∈ univ.filter (fun p : Kˣ × Kˣ => conicParameter p.1 p.2 = w),
    g p.1 * h p.2 * χ (p.1.val * p.2.val)

private theorem twistedHits (hq : Fintype.card K % 4 = 1) (t u v : Kˣ) :
    (∑ x, hits true t u v x) = 1 + χ (u.val * v.val) * χ (conicParameter u v - t.val) := by
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  have h₂ := Ring.two_ne_zero hk
  have h₄ : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by ring]; exact pow_ne_zero _ h₂
  have huv := mul_ne_zero u.ne_zero v.ne_zero
  let a := t.val * (u.val * v.val)
  let b := -(1 - v.val + u.val * v.val)
  let H := fun x : K => if a * x ^ 2 + b * x + 1 = 0 then (1 : ℝ) else 0
  have e (x : Kˣ) : hits true t u v x = H x.val := by
    unfold hits H
    congr 1
    apply propext
    simp only [turn, ↓reduceIte, Units.val_inv_eq_inv_val]
    rw [← mul_eq_one_iff_inv_eq₀ x.ne_zero]
    unfold a b
    constructor <;> intro h <;> linear_combination -h
  simp_rw [e]
  rw [sum_units_eq_sub H, show H 0 = 0 by simp [H], sub_zero]
  unfold H
  rw [quadratic_fiber_count hk (show a ≠ 0 from mul_ne_zero t.ne_zero huv)]
  have hd : b ^ 2 - 4 * a * 1 =
      2 ^ 2 * (u.val * v.val * (conicParameter u v - t.val)) := by
    unfold a b conicParameter
    rw [show (2 : K) ^ 2 = 4 by ring, ← mul_assoc (4 : K) (u.val * v.val),
      mul_sub, mul_div_cancel₀ _ (mul_ne_zero h₄ huv)]
    ring
  rw [hd]
  simp only [map_mul, map_pow, quadraticChar_sq_one h₂, one_mul, Int.cast_mul]

private theorem sumConic (g h : Kˣ → ℝ) (k : K → ℝ) :
    (∑ w, conicMass g h w * k w) =
      ∑ u, ∑ v, g u * h v * χ (u.val * v.val) * k (conicParameter u v) := by
  let F := fun p : Kˣ × Kˣ =>
    g p.1 * h p.2 * χ (p.1.val * p.2.val) * k (conicParameter p.1 p.2)
  refine Eq.trans (b := ∑ p, F p) ?_ (Fintype.sum_prod_type F)
  conv_rhs => rw [← sum_fiberwise univ (fun p : Kˣ × Kˣ => conicParameter p.1 p.2)]
  refine sum_congr rfl fun w _ => ?_
  rw [conicMass, sum_mul]
  exact sum_congr rfl fun p hp => by unfold F; rw [(mem_filter.mp hp).2]

private theorem expandTwisted (hq : Fintype.card K % 4 = 1) (f g h : Kˣ → ℝ) :
    (chain true f g h).trace = residual true f g h +
      ∑ w, conicMass g h w * confSum f w := by
  rw [splitTrace true f g h _ (twistedHits hq), sumConic]
  congr 1
  simp only [confSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun t _ => by ring

variable {f g h : Kˣ → ℝ} {A B C : ℝ}

/-- Inserting a single inversion replaces the linear fixed point equation by a
quadratic. The error accounts for the constant term and the two omitted points. -/
theorem abs_trace_three_reflections_inv (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) A) (hg : Quartet.matOpNormLe (convMat g) B)
    (hh : Quartet.matOpNormLe (convMat h) C) :
    |(convMat f * R * convMat g * R * convMat h * R * J).trace| ≤
      3 * A * B * C + Real.sqrt q * A * Real.sqrt (∑ w, conicMass g h w ^ 2) := by
  have he : convMat f * R * convMat g * R * convMat h * R * J = chain true f g h := by
    simp [chain, Matrix.mul_assoc]
  rw [he, expandTwisted hq]
  refine (abs_add_le ..).trans (add_le_add (residual_le true hf hg hh) ?_)
  have ha := hf.1
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [mul_comm (q * A ^ 2)]
  exact (sum_mul_sq_le_sq_mul_sq univ (conicMass g h) (confSum f)).trans
    (mul_le_mul_of_nonneg_left (confEnergy hq hf) (by positivity))

/-- A bound for the surviving word in terms of a two-kernel sum over conics. -/
theorem abs_openPathNormTrace_postWave59WitnessPath (hq : Fintype.card K % 4 = 1) :
    let f := AppendixASheaf.mellinKernel K hq 2 0
    |openPathNormTrace K hq postWave59WitnessPath| ≤
      (81 + Real.sqrt q * 3 * Real.sqrt (∑ w, conicMass f f w ^ 2)) / N := by
  intro f
  have hf : Quartet.matOpNormLe (convMat f) 3 := by
    have he := matOpNormLe_mellinOp_uncond hq 2 0
    rw [mellinOp_eq_convMat_mellinKernel] at he
    norm_num at he
    exact he
  have he := abs_trace_three_reflections_inv hq hf hf hf
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos]
  apply div_le_div_of_nonneg_right _ card_units_real_pos.le
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter,
    Matrix.mul_one, perm_j, mellinOp_eq_convMat_mellinKernel, ← Matrix.mul_assoc]
  norm_num at he
  exact he

/-- A uniform bound on the squared masses would suffice for the twisted word. -/
theorem openWordCancellation_postWave59WitnessPath_of_conicMass
    (D : ℝ) (hd : 0 ≤ D)
    (h : ∀ (L : Type) [Field L] [Fintype L] [DecidableEq L] (hL : Fintype.card L % 4 = 1),
      let f := AppendixASheaf.mellinKernel L hL 2 0
      ∑ w, conicMass f f w ^ 2 ≤ D ^ 2) :
    OpenWordCancellationOn (fun w => w = postWave59WitnessPath) := by
  refine ⟨(81 + 3 * D) * (5 / 4), 1, by positivity, le_rfl, ?_⟩
  rintro _ rfl K _ _ _ hq _
  let f := AppendixASheaf.mellinKernel K hq 2 0
  have he : Real.sqrt (∑ w, conicMass f f w ^ 2) ≤ D :=
    Real.sqrt_le_iff.mpr ⟨hd, h K hq⟩
  refine (abs_openPathNormTrace_postWave59WitnessPath hq).trans ?_
  rw [card_units_real hq, one_pow, mul_one]
  have hq5 := five_le_card hq
  have hs : 1 ≤ Real.sqrt (Fintype.card K : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  refine le_trans ?_ (show (81 + 3 * D) * (Real.sqrt (Fintype.card K : ℝ) /
    ((Fintype.card K : ℝ) - 1)) ≤ _ from ?_)
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg (Fintype.card K))]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sqrt_div_card_sub_one_le hq) (by positivity)

/-- Exact trace in the dilation order of `convMat`. The two subtractions
exclude zero intermediate coordinates. The last permutation acts on a row
indexed by $x$ by selecting column $(1-x)^{-1}$ when $x$ differs from one. -/
theorem trace_three_reflections_inv_eq (hq : Fintype.card K % 4 = 1) (f g h : Kˣ → ℝ) :
    (convMat f * R * convMat g * R * convMat h * permTorusMat K (permRr * permRj)).trace =
      (∑ t, f t) * ((∑ u, g u) * ∑ v, h v) -
        (∑ t, f t * ∑ v, h v * (if t.val = 1 - v.val then 1 else 0)) * (∑ u, g u) -
        (∑ t, f t * ∑ u, g u * (if 1 - t.val = u.val⁻¹ then 1 else 0)) * (∑ v, h v) +
        ∑ w, conicMass g h w * ∑ t, χ (w - t.val) * f t := by
  simpa only [chain, perm_j, Matrix.mul_assoc, residual, missY, missZ, turn,
    ↓reduceIte, inv_inv, confSum] using expandTwisted hq f g h

private theorem fiberCard (hq : Fintype.card K % 4 = 1) (w : K)
    {a b c : K} (hb : b ≠ 0) (hac : a ≠ 0 ∨ c ≠ 0) :
    (univ.filter fun x : Kˣ => (c + a * x.val) ^ 2 / (4 * (b * x.val)) = w).card ≤ 2 := by
  let S := univ.filter fun x : Kˣ => (c + a * x.val) ^ 2 / (4 * (b * x.val)) = w
  have h₂ := Ring.two_ne_zero (Basic.ringChar_ne_two_of_card_mod_four hq)
  have h₄ : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by ring]; exact pow_ne_zero _ h₂
  by_cases h : S.Nonempty
  · obtain ⟨x, hx⟩ := h
    have hs : S.image Units.val ⊆ {x.val, c ^ 2 / (a ^ 2 * x.val)} := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      have h₁ := (div_eq_iff (mul_ne_zero h₄ (mul_ne_zero hb x.ne_zero))).mp
        (mem_filter.mp hx).2
      have h₂ := (div_eq_iff (mul_ne_zero h₄ (mul_ne_zero hb t.ne_zero))).mp
        (mem_filter.mp ht).2
      have e : (t.val - x.val) * (a ^ 2 * x.val * t.val - c ^ 2) = 0 := by
        linear_combination x.val * h₂ - t.val * h₁
      rcases mul_eq_zero.mp e with he | he
      · exact mem_insert.mpr (.inl (sub_eq_zero.mp he))
      have ha : a ≠ 0 := by
        rintro rfl
        simp [hac.resolve_left (not_not.mpr rfl)] at he
      exact mem_insert_of_mem (mem_singleton.mpr
        ((eq_div_iff (mul_ne_zero (pow_ne_zero 2 ha) x.ne_zero)).mpr
          ((mul_comm _ _).trans (sub_eq_zero.mp he))))
    change S.card ≤ 2
    rw [← card_image_of_injective S Units.val_injective]
    exact (card_le_card hs).trans card_le_two
  exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)).le.trans (by decide)

private theorem fiberSq {T : Type} {S : Finset T} (π : T → Kˣ)
    (he : ∀ x : Kˣ, (S.filter fun p => π p = x).card ≤ 2)
    (hg : Quartet.matOpNormLe (convMat g) B) :
    ∑ p ∈ S, g (π p) ^ 2 ≤ 2 * B ^ 2 := by
  rw [← sum_fiberwise S π]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_sq_le_of_matOpNormLe_convMat hg)
    (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  calc
    _ = ∑ _p ∈ S.filter (fun p => π p = x), g x ^ 2 :=
      sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast he x) (sq_nonneg _)

/-- The two projections have degree at most two, even on singular fibers. -/
theorem abs_conicMass_le (hq : Fintype.card K % 4 = 1)
    (hg : Quartet.matOpNormLe (convMat g) B) (hh : Quartet.matOpNormLe (convMat h) C)
    (w : K) : |conicMass g h w| ≤ 2 * B * C := by
  let S := univ.filter (fun p : Kˣ × Kˣ => conicParameter p.1 p.2 = w)
  have hx (x : Kˣ) : (S.filter fun p => p.1 = x).card ≤ 2 := by
    refine le_trans ?_ (fiberCard hq w (a := x.val - 1) (c := 1) x.ne_zero (.inr one_ne_zero))
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
      simp only [SetLike.mem_coe, mem_filter, mem_univ, true_and]
      rw [← h₂, ← (mem_filter.mp h₁).2]
      unfold conicParameter
      ring
    intro p hp r hr e
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm) e
  have hy (y : Kˣ) : (S.filter fun p => p.2 = y).card ≤ 2 := by
    refine le_trans ?_ (fiberCard hq w (a := y.val) (c := 1 - y.val) y.ne_zero
      (.inl y.ne_zero))
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
      simp only [SetLike.mem_coe, mem_filter, mem_univ, true_and]
      rw [← h₂, ← (mem_filter.mp h₁).2]
      unfold conicParameter
      ring
    intro p hp r hr e
    exact Prod.ext e ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm)
  have hb := hg.1
  have hc := hh.1
  have he (p : Kˣ × Kˣ) : |g p.1 * h p.2 * χ (p.1.val * p.2.val)| =
      |g p.1| * |h p.2| := by
    have hχ : |(quadraticChar K (p.1.val * p.2.val) : ℝ)| = 1 := by
      rw [← Real.sqrt_sq_eq_abs, show (quadraticChar K (p.1.val * p.2.val) : ℝ) ^ 2 = 1 by
        exact_mod_cast quadraticChar_sq_one (mul_ne_zero p.1.ne_zero p.2.ne_zero), Real.sqrt_one]
    rw [abs_mul, hχ, mul_one, abs_mul]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp_rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq ..).trans ?_
  simp only [sq_abs]
  exact (mul_le_mul (fiberSq Prod.fst hx hg) (fiberSq Prod.snd hy hh)
    (by positivity) (by positivity)).trans_eq (by ring)

/-- It suffices to prove a pointwise estimate away from parameters zero and one.
The two exceptional parameters contribute at most 648 to the squared norm. -/
theorem openWordCancellation_postWave59WitnessPath_of_regular_conics
    (D : ℝ)
    (h : ∀ (L : Type) [Field L] [Fintype L] [DecidableEq L] (hL : Fintype.card L % 4 = 1),
      let f := AppendixASheaf.mellinKernel L hL 2 0
      ∀ w : L, w ≠ 0 → w ≠ 1 →
        |conicMass f f w| ≤ D / Real.sqrt (Fintype.card L)) :
    OpenWordCancellationOn (fun w => w = postWave59WitnessPath) := by
  apply openWordCancellation_postWave59WitnessPath_of_conicMass
    (Real.sqrt (D ^ 2 + 648)) (by positivity)
  intro L _ _ _ hL f
  have hf : Quartet.matOpNormLe (convMat f) 3 := by
    have he := matOpNormLe_mellinOp_uncond hL 2 0
    rw [mellinOp_eq_convMat_mellinKernel] at he
    norm_num at he
    exact he
  let Q := (Fintype.card L : ℝ)
  have hQ : 0 < Q := by unfold Q; positivity
  have hb (w : L) : conicMass f f w ^ 2 ≤ D ^ 2 / Q +
      (if w = 0 then 324 else 0) + (if w = 1 then 324 else 0) := by
    have ht : conicMass f f w ^ 2 ≤ 324 := by
      have e := abs_conicMass_le hL hf hf w
      nlinarith [sq_abs (conicMass f f w), abs_nonneg (conicMass f f w)]
    by_cases h₀ : w = 0
    · rw [ite_eq_left h₀, ite_eq_right (h₀ ▸ zero_ne_one : w ≠ 1), add_zero]
      exact ht.trans (le_add_of_nonneg_left (by positivity))
    by_cases h₁ : w = 1
    · rw [ite_eq_right h₀, ite_eq_left h₁, add_zero]
      exact ht.trans (le_add_of_nonneg_left (by positivity))
    simp only [h₀, h₁, ↓reduceIte, add_zero]
    have e : |conicMass f f w| ≤ D / Real.sqrt Q := h L hL w h₀ h₁
    refine (sq_le_sq.mpr (e.trans (le_abs_self _))).trans_eq ?_
    rw [div_pow, Real.sq_sqrt hQ.le]
  refine (sum_le_sum fun w _ => hb w).trans_eq ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ,
    ↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ D ^ 2 + 648)]
  rw [mul_div_cancel₀ _ hQ.ne']
  ring

end Twisted

section Obstruction

local notation "R" => permTorusMat K permRr

private def delta (t x : Kˣ) : ℝ := if x = t then 1 else 0

private theorem deltaNorm (t : Kˣ) : Quartet.matOpNormLe (convMat (delta t)) 1 := by
  refine ⟨zero_le_one, fun w => ?_⟩
  have hw (x : Kˣ) : (convMat (delta t)).mulVec w x = w (t * x) := by
    simp [Matrix.mulVec, dotProduct, convMat_apply, delta, mul_inv_eq_iff_eq_mul]
  simp only [dotProduct, hw, one_pow, one_mul]
  exact (Equiv.sum_comp (Equiv.mulLeft t) (fun x => w x * w x)).le

/-- Even with three moving permutations of nonidentity product, operator norm
bounds alone permit a trace of order $q$. The dilations are 2, -1 and 1/2. -/
theorem exists_large_trace_three_reflections (hq : Fintype.card K % 4 = 1) :
    ∃ f g h : Kˣ → ℝ, Quartet.matOpNormLe (convMat f) 1 ∧
      Quartet.matOpNormLe (convMat g) 1 ∧ Quartet.matOpNormLe (convMat h) 1 ∧
      (convMat f * R * convMat g * R * convMat h * R).trace = q - 3 := by
  have h₂ := Ring.two_ne_zero (Basic.ringChar_ne_two_of_card_mod_four hq)
  let t := Units.mk0 (2 : K) h₂
  refine ⟨delta t, delta (-1), delta t⁻¹, deltaNorm _, deltaNorm _, deltaNorm _, ?_⟩
  have he := countTrace false (delta t) (delta (-1)) (delta t⁻¹)
  simp only [chain, Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, ← Matrix.mul_assoc,
    delta, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ] at he
  rw [he]
  have h (x : Kˣ) : hits false t (-1) t⁻¹ x = 1 := by
    rw [hits, ite_eq_left]
    simp only [turn, Bool.false_eq_true, ↓reduceIte, Units.val_inv_eq_inv_val, Units.val_neg,
      Units.val_one, t, Units.val_mk0]
    field_simp
    ring
  have hy : missY false t t⁻¹ = 1 := by
    rw [missY, ite_eq_left]
    simp only [turn, Bool.false_eq_true, ↓reduceIte, Units.val_inv_eq_inv_val, t, Units.val_mk0]
    field_simp
    ring
  have hz : missZ t (-1) = 1 := by
    rw [missZ, ite_eq_left]
    simp [t]
    ring
  rw [hy, hz]
  simp only [h, sum_const, card_univ, nsmul_eq_mul, mul_one, card_units_real hq]
  ring

end Obstruction

section Dilation

local notation "R" => permTorusMat K permRr
local notation "J" => permTorusMat K permRj
local notation "χ" => fun x : K => (quadraticChar K x : ℝ)

variable {f g h : Kˣ → ℝ} {A B C : ℝ}

private def column (f g : Kˣ → ℝ) (v : Kˣ) := (chain true f g (delta v)).trace

private theorem columnBound (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) A) (hg : Quartet.matOpNormLe (convMat g) B)
    (v : Kˣ) :
    |column f g v| ≤ (3 + Real.sqrt (2 * q)) * A * B := by
  let T := fun u : Kˣ => χ (u.val * v.val) * confSum f (conicParameter u v)
  have ht : ∑ u, T u ^ 2 ≤ 2 * (q * A ^ 2) := by
    refine le_trans (le_of_eq ?_) (vertexEnergy hq (1 - v.val) hf)
    refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun u => ?_
    have he : (quadraticChar K (u.val * v.val) : ℝ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one (mul_ne_zero u.ne_zero v.ne_zero)
    simp only [T, mul_pow, he, one_mul, Equiv.coe_mulRight, vertex, Units.val_mul,
      conicParameter, add_comm (u.val * v.val)]
  have ha := hf.1
  have hb := hg.1
  have hm : |∑ u, g u * T u| ≤ Real.sqrt (2 * q) * A * B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact (sum_mul_sq_le_sq_mul_sq ..).trans
      ((mul_le_mul (sum_sq_le_of_matOpNormLe_convMat hg) ht (by positivity)
        (sq_nonneg _)).trans_eq (by ring))
  rw [column, expandTwisted hq, sumConic]
  have he : (∑ u, ∑ w, g u * delta v w * χ (u.val * w.val) *
      confSum f (conicParameter u w)) = ∑ u, g u * T u := by
    simp only [delta, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, sum_ite_eq', mem_univ,
      ↓reduceIte, T, mul_assoc]
  rw [he]
  exact (abs_add_le ..).trans ((add_le_add (residual_le true hf hg (deltaNorm v))
    hm).trans_eq (by ring))

private theorem columnTrace (f g h : Kˣ → ℝ) :
    (convMat f * R * convMat g * R * convMat h * R * J).trace = ∑ v, h v * column f g v := by
  have he : convMat f * R * convMat g * R * convMat h * R * J = chain true f g h := by
    simp [chain, Matrix.mul_assoc]
  rw [he, countTrace]
  simp only [column, countTrace, delta, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

/-- Square-root cancellation for the twisted triple when the last kernel
has bounded absolute sum. -/
theorem abs_trace_three_reflections_inv_le_l1 (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) A) (hg : Quartet.matOpNormLe (convMat g) B)
    (h : Kˣ → ℝ) :
    |(convMat f * R * convMat g * R * convMat h * R * J).trace| ≤
      (∑ v, |h v|) * ((3 + Real.sqrt (2 * q)) * A * B) := by
  rw [columnTrace, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (columnBound hq hf hg v) (abs_nonneg _)

/-- Mean square over multiplicative translates of just the last kernel.
This gives square-root cancellation in root mean square for arbitrary bounded
convolutions. It does not single out the untranslated kernel. -/
theorem sum_sq_trace_three_reflections_inv (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) A) (hg : Quartet.matOpNormLe (convMat g) B)
    (hh : Quartet.matOpNormLe (convMat h) C) :
    (∑ a : Kˣ, (convMat f * R * convMat g * R *
      convMat (fun v => h (v * a⁻¹)) * R * J).trace ^ 2) ≤
      N * ((3 + Real.sqrt (2 * q)) * A * B * C) ^ 2 := by
  have ht := hh.2 (column f g)
  simp only [dotProduct, ← sq] at ht
  simp_rw [columnTrace]
  refine ht.trans ?_
  have he : ∑ v, column f g v ^ 2 ≤ ∑ _v : Kˣ, ((3 + Real.sqrt (2 * q)) * A * B) ^ 2 :=
    sum_le_sum fun v _ => sq_le_sq.mpr ((columnBound hq hf hg v).trans (le_abs_self _))
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

end Dilation

end Paley.Arithmetic.Row5ThreeMellinClosurePush
