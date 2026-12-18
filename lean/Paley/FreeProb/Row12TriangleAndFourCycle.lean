/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12SignedBoundaryCommutator
public import Paley.FreeProb.Row12ChebyshevBasisAndMarkedTwoReduction
public import Paley.Arithmetic.Toolkit.RankOneClassification
import all Paley.Arithmetic.Toolkit.RankOneClassification
import all Paley.FreeProb.Row12SingleMarkPairCancellation
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import all Paley.FreeProb.Row12SignedBoundaryCommutator
import all Paley.Arithmetic.Toolkit.MovingBettiControl
import all Paley.Arithmetic.Toolkit.MultiStepDilatedChains
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.SymPowerRegularExpansion
import Mathlib.Tactic

/-!
# Triangles and four-cycles with centered Chebyshev weights

A quadratic twist at a fixed vertex turns a two-edge path into one middle convolution.
For a triangle, a large row correlation forces geometric isomorphism. Consequently the
absolute values along that row nearly coincide with a single Chebyshev weight. Symmetry
then forces all exceptional vertices into a thin level set. The semicircle limit gives
`tendsto_triangle`.

For four-cycles the analogous row involves a tensor product of three sheaves.
`tendsto_four_iff_top` isolates its top compactly supported cohomology. After a cyclic
rotation, that group vanishes by a rank comparison when one index is sufficiently large
relative to its two neighbors. The final section gives the two Fourier formulas, with
compression incorporated into the vertex weights.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12TriangleAndFourCyclePush

open Paley.Spectral Paley.Quartet Matrix Filter Topology Finset
open Row12CenteredCycleExpansionPush Row12GrowingShiftedMomentsBridge
open Row12SecondMomentPush Row12ChebyshevBasisAndMarkedTwoReductionPush
open Row12SignedBoundaryCommutatorPush AmalgamatedCentering
open Paley.Arithmetic LegendreSymPower

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "Q" => (Fintype.card K : ℝ)
local notation "R" => Real.sqrt Q
local notation "T" => localSet K
local notation "L" => localX K
local notation "χ" => ch (K := K)

/-- The positive-degree Chebyshev weight, before compression. -/
def weight (i : ℕ) (x : K) : ℝ := chebUHalf (i + 1) (legendreV K x)

section Sheaves

open AlgebraicGeometry CategoryTheory WeilSheaf
open TameCurveBound LegendreSheaf NecklaceMC AppendixAColumnL2
open AppendixATameFourier NecklaceSealing
open AppendixAL2 AppendixAAdmissible AppendixASheaf AppendixAS3

local notation "E" => PadicAlgCl 2

omit [DecidableEq K] in
private theorem profile [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ) (s : ℕ) :
    MovingProfile ι (normSymPower (K := K) ι s) (s + 1) := by
  refine ⟨LegendreSymIrred.isGeometricallyIrreducible_legendreSymPower K 2 s,
    (isPunctuallyPureOfWeight_legendreSymPower K 2 ι s).constantTwist_zero
      (norm_map_halfTwist_pow ι s), fun z ↦ ?_, ?_⟩
  · exact (finrank_stalk_constantTwist _ _ z).trans (finrank_stalk_legendreSymPower K 2 s z)
  have he : compactlySupportedEulerChar (normSymPower (K := K) ι s) = -((s : ℤ) + 1) :=
    (TameEulerChar.eulerChar_constantTwist _ _).trans
      (LegendreSymEuler.eulerChar_legendreSymPower_two K s)
  refine he.trans ?_
  simp [punctures]

private theorem cut_bound [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {S Z : Finset K}
    {F : WeilSheaf K 2 (puncturedAffineLine K S)} {r : ℕ} (p : MovingProfile ι F r)
    (u : MovingExpansion F) (hr : 2 ≤ r) (h0 : 0 ∈ S) (hz : Z ⊆ S) :
    |∑ x : Kˣ, mask Z (x : K) * movingTrace ι F x| ≤
      ((S.card - 1 : ℕ) : ℝ) * r * R := by
  let M := maskTwistOnPunctured S Z hz F
  have hg : M.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_maskTwistOnPunctured S Z hz p.geom
  have hw : M.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ hz p.pure
  have : IrreducibleSpace (puncturedAffineLine K S ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S F p.geom.1).irreducibleSpace_geometricFiber
  obtain ⟨a, ha⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  have hd : Module.finrank E (M.stalk ⟨a, ha⟩).carrier = r :=
    (finrank_stalk_maskTwistOnPunctured _ _ _ _ _).trans (p.rank _)
  have hc := subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank
    hg (hr.trans_eq hd.symm)
  have ht := cohomology_of_euler hg.1 hc ((RegularExpansion.masked u hz).2.trans p.euler)
  have h := sum_movingTrace_le h0 hg.1 hw hc
  rw [ht.2.2, Nat.cast_mul] at h
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) h
  intro x _
  change mask Z x * movingTrace ι F x = movingTrace ι (maskTwistOnPunctured S Z hz F) x
  by_cases hx : (x : K) ∈ S
  · simp [movingTrace, h_raw, hx]
  rw [movingTrace, movingTrace, h_raw, h_raw, dite_eq_left hx, dite_eq_left hx,
    one_mul, one_mul, map_traceFunction_maskTwistOnPunctured, Complex.re_ofReal_mul]

/-- A split quadratic twist on any open obtained by deleting more rational points. -/
theorem abs_twisted_sum_le (hq : Fintype.card K % 4 = 1) (i : ℕ) {S Z : Finset K}
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) (hz : Z ⊆ S) :
    |∑ x : K, if x ∈ S then 0 else mask Z x * weight i x| ≤
      ((S.card - 1 : ℕ) : ℝ) * (i + 2 : ℝ) * R := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hs : punctures K ⊆ S := by
    intro x hx
    rcases (mem_punctures_iff x).mp hx with rfl | rfl <;> assumption
  let F := normSymPower (K := K) ι (i + 1)
  have p := profile (K := K) ι (i + 1)
  have u : MovingExpansion F :=
    MovingExpansion.constantTwist (SymPowerRegularExpansion.regular_legendreSymPower _) _
  have h := cut_bound (p.cut hs) (u.cut p.geom.1 hs) (by omega) h0 hz
  have e (x : Kˣ) : movingTrace ι (cutColumn F p.geom.1 hs) x =
      if (x : K) ∈ S then 0 else (-1 : ℝ) ^ (i + 1) * weight i (x : K) := by
    split_ifs with hx
    · simp [movingTrace, h_raw, hx]
    have hy : (x : K) ∉ punctures K := fun h ↦ hx (hs h)
    refine (cut_value ι (F := F) p.geom.1 hs x hx).trans ?_
    have ht := congrFun (realTrace_normSymPower ι (i + 1) hq) x
    rw [realTrace, torusTrace_of_not_mem ι _ hy, Pi.smul_apply, smul_eq_mul, ordinaryOp,
      mulVec_diagonal, yInd, ite_eq_right hy, mul_one, Nat.add_sub_cancel,
      torusVertexV_eq_legendreV hq] at ht
    rw [movingTrace, h_raw, dite_eq_left hy, one_mul]
    exact ht
  rw [sum_eq_zero_add_sum_units (K := K), ite_eq_left h0, zero_add]
  rw [← one_mul |∑ x : Kˣ, _|, ← one_pow (i + 1), ← show |(-1 : ℝ)| = 1 by simp, ← abs_pow,
    ← abs_mul, mul_sum]
  convert h using 1
  · apply congrArg abs
    refine sum_congr rfl fun x _ ↦ ?_
    erw [e x]
    split <;> ring
  · push_cast
    ring

end Sheaves

/-- The chart restriction is an average of four twists, with 0 and 1 already removed. -/
theorem abs_chart_twisted_sum_le (hq : Fintype.card K % 4 = 1) (i : ℕ) {S Z : Finset K}
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) (hz : Z ⊆ S) (z0 : 0 ∉ Z) (z1 : 1 ∉ Z) :
    |∑ x ∈ T, if x ∈ S then 0 else mask Z x * weight i x| ≤
      ((S.card - 1 : ℕ) : ℝ) * (i + 2 : ℝ) * R := by
  let f (U : Finset K) (x : K) := if x ∈ S then 0 else mask U x * weight i x
  let g (U : Finset K) := ∑ x, f U x
  let c := ((S.card - 1 : ℕ) : ℝ) * (i + 2 : ℝ) * R
  have b (U : Finset K) (hu : U ⊆ S) : |g U| ≤ c := abs_twisted_sum_le hq i h0 h1 hu
  have e : 4 * ∑ x ∈ T, f Z x =
      g Z + g (insert 0 Z) + g (insert 1 Z) + g (insert 0 (insert 1 Z)) := by
    simp only [g, ← sum_add_distrib, localSet, sum_filter, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ S
    · simp [f, hx]
    have h : x ≠ 0 := fun hy ↦ hx (hy.symm ▸ h0)
    have h' : x ≠ 1 := fun hy ↦ hx (hy.symm ▸ h1)
    simp only [f, ite_eq_right hx, mask, prod_insert z0, prod_insert z1,
      prod_insert (show (0 : K) ∉ insert 1 Z by simp [z0]), sub_zero]
    rcases quadraticChar_dichotomy h with a | a <;>
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr h') with d | d <;>
      norm_num [a, d]
    ring
  have h := insert_subset h1 hz
  have j := (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add (b Z hz) (b _ (insert_subset h0 hz)))) (b _ h)))
    (b _ (insert_subset h0 h)))
  rw [← e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at j
  change |∑ x ∈ T, f Z x| ≤ c
  linarith only [j]

/-- The two moving roots are allowed to coincide. -/
def kernel (i : ℕ) (x y : K) : ℝ :=
  (∑ z ∈ T, weight i z * χ (z - x) * χ (z - y)) / R

theorem kernel_symm (i : ℕ) (x y : K) : kernel i x y = kernel i y x := by
  unfold kernel
  congr 1
  exact sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

private lemma regular (x : T) : x.val ≠ 0 ∧ x.val ≠ 1 := by
  have hx := (mem_filter.mp x.property).2
  constructor
  · intro h
    simp [h] at hx
  · intro h
    simp [h] at hx

omit [DecidableEq K] in
private lemma rootPos : 0 < R := by
  have : 0 < Q := by exact_mod_cast Fintype.card_pos
  positivity

omit [DecidableEq K] in
private lemma rootSq : R ^ 2 = Q := Real.sq_sqrt (by positivity)

private lemma charSq {x : K} (h : x ≠ 0) : χ x ^ 2 = 1 := by
  unfold ch
  exact_mod_cast quadraticChar_sq_one h

theorem kernel_diag (i : ℕ) (x : K) :
    kernel i x x = (∑ z ∈ T, if z = x then 0 else weight i z) / R := by
  unfold kernel
  congr 1
  refine sum_congr rfl fun z _ ↦ ?_
  by_cases h : z = x
  · simp [h, ch]
  rw [ite_eq_right h, mul_assoc, ← sq, charSq (sub_ne_zero.mpr h), mul_one]

theorem abs_kernel_diag_le (hq : Fintype.card K % 4 = 1) (i : ℕ) (x : K) :
    |kernel i x x| ≤ 2 * (i + 2 : ℝ) := by
  let S : Finset K := {x, 0, 1}
  have hc : S.card ≤ 3 := card_le_three
  have b := abs_chart_twisted_sum_le hq i (S := S) (Z := ∅) (by simp [S])
    (by simp [S]) (empty_subset _) (by simp) (by simp)
  have e : kernel i x x =
      (∑ z ∈ T, if z ∈ S then 0 else mask ∅ z * weight i z) / R := by
    rw [kernel_diag]
    congr 1
    refine sum_congr rfl fun z hz ↦ ?_
    obtain ⟨a, d⟩ := regular (K := K) ⟨z, hz⟩
    simp [mask, S, show z ≠ 0 from a, show z ≠ 1 from d]
  rw [e, abs_div, abs_of_pos rootPos, div_le_iff₀ rootPos]
  refine b.trans ?_
  have : ((S.card - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show S.card - 1 ≤ 2 by omega)
  gcongr

theorem abs_kernel_offDiag_le (hq : Fintype.card K % 4 = 1) (i : ℕ)
    (x y : T) (h : x ≠ y) :
    |kernel i x.val y.val| ≤ 3 * (i + 2 : ℝ) := by
  let S : Finset K := {x.val, y.val, 0, 1}
  let Z : Finset K := {x.val, y.val}
  obtain ⟨hx, hx'⟩ := regular x
  obtain ⟨hy, hy'⟩ := regular y
  have hxy : x.val ≠ y.val := fun he ↦ h (Subtype.ext he)
  have hc : S.card ≤ 4 := (card_insert_le ..).trans (Nat.add_le_add_right card_le_three 1)
  have hz : Z ⊆ S := by intro z h; simp_all only [Z, S, mem_insert, mem_singleton]; tauto
  have b := abs_chart_twisted_sum_le hq i (S := S) (by simp [S]) (by simp [S]) hz
    (by simp [Z, Ne.symm hx, Ne.symm hy]) (by simp [Z, Ne.symm hx', Ne.symm hy'])
  have e : kernel i x.val y.val =
      (∑ z ∈ T, if z ∈ S then 0 else mask Z z * weight i z) / R := by
    unfold kernel
    congr 1
    refine sum_congr rfl fun z hzt ↦ ?_
    obtain ⟨a, d⟩ := regular (K := K) ⟨z, hzt⟩
    by_cases he : z = x.val
    · simp [he, ch, S]
    by_cases hf : z = y.val
    · simp [hf, ch, S]
    simp [S, he, hf, show z ≠ 0 from a, show z ≠ 1 from d, Z, mask, hxy, ch]
    ring
  rw [e, abs_div, abs_of_pos rootPos, div_le_iff₀ rootPos]
  refine b.trans ?_
  have : ((S.card - 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show S.card - 1 ≤ 3 by omega)
  gcongr

private lemma entry (hq : Fintype.card K % 4 = 1) (x y : T) :
    L x y = χ (x.val - y.val) / R := by
  simp only [localX, of_apply, projU, Matrix.smul_apply, smul_eq_mul,
    projConfR_some_some hq, ch, div_eq_inv_mul, mul_one]

private lemma symmetric (hq : Fintype.card K % 4 = 1) (x y : K) : χ (x - y) = χ (y - x) := by
  unfold ch
  rw [Basic.quadraticChar_sub_comm hq]

private lemma eval_weight (hq : Fintype.card K % 4 = 1) (i : ℕ) (x : T) :
    (centeredCheb i).val.eval (vertexV K x) = weight i x.val := by
  simp [centeredCheb, chebUPoly_eval, vertexV_eq_legendreV hq, weight]

theorem abs_weight_le (hq : Fintype.card K % 4 = 1) (i : ℕ) (x : T) :
    |weight i x.val| ≤ (i + 2 : ℝ) := by
  rw [← eval_weight hq]
  exact (markBound hq _ x).trans (markMax_centeredCheb_le i)

theorem sandwich_entry (hq : Fintype.card K % 4 = 1) (i : ℕ) (x y : T) :
    sandwich K (centeredCheb i) x y = kernel i x.val y.val / R := by
  rw [sandwich, Matrix.mul_apply, kernel, ← sum_coe_sort T, sum_div, sum_div]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [D, Matrix.mul_diagonal, eval_weight hq, entry hq, entry hq, symmetric hq x.val]
  ring

theorem abs_sandwich_diag_le (hq : Fintype.card K % 4 = 1) (i : ℕ) (x : T) :
    |sandwich K (centeredCheb i) x x| ≤ 2 * (i + 2 : ℝ) / R := by
  rw [sandwich_entry hq, abs_div, abs_of_pos rootPos]
  exact div_le_div_of_nonneg_right (abs_kernel_diag_le hq i _) rootPos.le

theorem abs_sandwich_offDiag_le (hq : Fintype.card K % 4 = 1) (i : ℕ)
    (x y : T) (h : x ≠ y) :
    |sandwich K (centeredCheb i) x y| ≤ 3 * (i + 2 : ℝ) / R := by
  rw [sandwich_entry hq, abs_div, abs_of_pos rootPos]
  exact div_le_div_of_nonneg_right (abs_kernel_offDiag_le hq i x y h) rootPos.le

section Comparison

open AlgebraicGeometry CategoryTheory WeilSheaf
open TameCurveBound LegendreSheaf NecklaceMC AppendixAColumnL2 AppendixATameFourier
open Row12SingleMarkPairCancellationPush

local notation "E" => PadicAlgCl 2
local notation "Ω" S:max => (univ.filter (· ∉ S))

variable [Fact (ringChar K ≠ 2)] {S : Finset K} {ι : E →+* ℂ}
  {A B : WeilSheaf K 2 (puncturedAffineLine K S)} {r t : ℕ} {f g : K → ℝ}

omit [DecidableEq K] in
private lemma unit_twist (ha : MovingProfile ι A r) (hb : Column ι B t g)
    {c : Eˣ} (e : A ≅ B.constantTwist c) : ‖ι c‖ = 1 := by
  obtain ⟨a, h⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  let x := (⟨a, h⟩ : (puncturedAffineLine K S).finitePoints)
  have hpos : 0 < Module.finrank E (A.stalk x).carrier := by rw [ha.rank]; exact ha.rank_pos
  have := Module.finrank_pos_iff.mp hpos
  obtain ⟨b, he⟩ := Module.End.exists_eigenvalue (A.stalk x).frobeniusEnd
  obtain ⟨u⟩ := nonempty_equiv_stalk_of_iso e x
  obtain ⟨v⟩ := B.nonempty_equiv_stalk_constantTwist c x
  let n := (puncturedAffineLine K S ↘ Spec (.of K)).degreeOver x.val
  have hn : n ≠ 0 := Scheme.Hom.degreeOver_ne_zero _ x.property
  have hne : (c : E) ^ n ≠ 0 := pow_ne_zero _ c.ne_zero
  have hv := v.hasEigenvalue (u.hasEigenvalue he)
  obtain ⟨d, hd⟩ : ∃ d, b = (c : E) ^ n * d :=
    ⟨((c : E) ^ n)⁻¹ * b, (mul_inv_cancel_left₀ hne _).symm⟩
  rw [hd] at hv
  have h₁ := ha.pure x b he
  have h₂ := hb.pure x d
    ((FrobeniusModule.hasEigenvalue_frobeniusEnd_rescale_iff hne d).mp hv)
  rw [hd, map_mul, map_pow, norm_mul, norm_pow, h₂] at h₁
  simp only [zero_div, Real.rpow_zero, mul_one] at h₁
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp (h₁.trans (one_pow _).symm)

def coeff (ι : E →+* ℂ) (A : WeilSheaf K 2 (puncturedAffineLine K S)) (x : K) :
    ℂ := if h : x ∉ S then ι (A.traceFunction 1 (puncturedAffineLinePoint K S x h)) else 0

private lemma coeff_pair (ha : MovingProfile ι A r) (ua : Paired A) (hb : Column ι B t g)
    (hs : S.card = 3) (hq : 3 < Fintype.card K)
    (hne : ¬ Nonempty (A.obj.carrier ≅ B.obj.carrier)) :
    |∑ x ∈ Ω S, (coeff ι A x).re * g x| ≤ 2 * r * t * R := by
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset K).card by rwa [card_univ, hs])
  have hl : A.IsLisse := ha.geom.1
  have hm : B.IsLisse := hb.geom.1
  let H := A.tensorObj (B.dual hm) hl
  have hw : H.IsPunctuallyPureOfWeight ι 0 := by
    simpa only [neg_zero, add_zero] using ha.pure.tensorObj hl (hb.pure.dual hm)
  have hr (x) : Module.finrank E (H.stalk x).carrier = r * t := by
    rw [KatzMC.finrank_stalk_tensorObj, ha.rank]
    exact congrArg (r * ·) ((finrankStalk_dual hm x).trans (hb.rank x))
  have hp : Paired H := by
    obtain ⟨_, u, e⟩ := ua
    obtain ⟨_, v, d⟩ := pairedDual hm hb.pure hb.paired
    exact ⟨_, v.mul u, fun n h y ↦ by rw [traceFunction_tensorObj, d n h, e n h]⟩
  have h := norm_sum_puncturedAffineLine_le_of_eulerChar
    (card_pos.mp (show 0 < S.card by omega))
    (hl.tensorObj hm.dual) (moving_coinvariants_dual ha.geom hb.geom hne) hw
    (pairedEuler (hl.tensorObj hm.dual) hr hp hz)
  rw [hs, Nat.card_eq_fintype_card, zero_add, ← Real.sqrt_eq_rpow, Nat.cast_mul,
    show ((↑(3 + 1 - 2 : ℕ)) : ℝ) = 2 by norm_num, Nat.cast_mul, ← mul_assoc] at h
  refine le_trans ?_ ((Complex.abs_re_le_norm _).trans h)
  rw [Complex.re_sum]
  apply le_of_eq
  apply congrArg abs
  refine sum_congr rfl fun x hx ↦ ?_
  rw [coeff, dite_eq_left (mem_filter.mp hx).2, dite_eq_left (mem_filter.mp hx).2,
    traceFunction_tensorObj, map_mul, map_traceFunction_dual hm hb.pure, hb.value,
    Complex.conj_ofReal, Complex.re_ofReal_mul, mul_comm]

private lemma coeff_iso (ha : MovingProfile ι A r) (hb : Column ι B t g)
    (e : A.obj.carrier ≅ B.obj.carrier) (x : K) (hx : x ∉ S) :
    ‖coeff ι A x‖ = |g x| := by
  have : IrreducibleSpace (puncturedAffineLine K S ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S A ha.geom.1).irreducibleSpace_geometricFiber
  have hn : e.hom ≠ 0 := by
    intro h
    apply ha.geom.2.1
    exact (Limits.IsZero.iff_id_eq_zero _).mpr (by rw [← e.hom_inv_id, h, Limits.zero_comp])
  obtain ⟨c, ⟨u⟩⟩ := MellinMultConv.geometric_twist_iso ha.geom hb.geom e.hom hn
  rw [coeff, dite_eq_left hx, traceFunction_eq_of_iso u, traceFunction_constantTwist, pow_one,
    map_mul, hb.value, norm_mul, unit_twist ha hb u, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma mc_approx {a : K} {D : Finset K} (hs : (insert a D).card = 3) (hd : D.card = 2)
    (hq : 3 < Fintype.card K) {F : WeilSheaf K 2 (puncturedAffineLine K (insert a D))}
    (hf : Column ι F r f) (hr : 2 ≤ r) (hzero : ∀ x ∈ insert a D, f x = 0) :
    ∃ (G : WeilSheaf K 2 (puncturedAffineLine K (insert a D))) (m : ℕ),
      MovingProfile ι G m ∧ Paired G ∧ m ≤ 3 * r ∧
        ∀ y ∉ insert a D, ‖(convOp f y : ℂ) - coeff ι G y‖ ≤ 15 * r / R := by
  let U := insert a D
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card
    (show U.card < (univ : Finset K).card by rwa [card_univ, hs])
  let hZ := empty_subset U
  have hg := hf.twist hZ
  have p : MovingProfile ι (maskTwistOnPunctured U ∅ hZ F) r :=
    ⟨hg.geom, hg.pure, hg.rank, (pairedEuler hg.geom.1 hg.rank hg.paired hw).trans (by
      rw [compactlySupportedEulerChar_adicConstant_puncturedAffineLine])⟩
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  obtain ⟨P, G, hG, m, ft, _, inv, h, out, pair⟩ := paired_partner hψ p hg.paired hr hs
  refine ⟨_, m, out, pair, by omega, fun y hy ↦ ?_⟩
  obtain ⟨a', ha'⟩ := (puncturedAffineLine K U ↘ Spec (.of K)).exists_mem_finitePoints
  let v := (⟨a', ha'⟩ : (puncturedAffineLine K U).finitePoints)
  have ht : (maskedDatum U ∅ hZ F hf.geom.1).IsFourierPartner ψ P := ft
  let b := coeff ι (movingOutput ι hψ G) y
  let d := (convOp f y : ℂ) - b
  change ‖d‖ ≤ _
  by_cases he : d = 0
  · rw [he, norm_zero]; positivity
  let z := (starRingEnd ℂ) d / (‖d‖ : ℂ)
  have hz : ‖z‖ = 1 := by simp [z, he]
  have bound := regular_step_bound_of_partners (ι := ι) (r := 3 * r) hψ hf.pure ht inv
    ((hf.rank v).le.trans (by omega)) (by omega) hz y
  have u : (fun x ↦ mask ∅ x * h_raw ι F x z) = fun x ↦ z.re * f x := by
    funext x
    simp only [mask, prod_empty, one_mul, h_raw]
    split
    next hx => rw [hf.value x hx, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    next hx => rw [hzero x (not_not.mp hx), mul_zero]
  have e : h_mc ι ψ (puncturedDatum U G hG) y z = (z * b).re := by
    rw [h_mc_eq_normalize]
    dsimp only [b, coeff, movingOutput]
    rw [dite_eq_left hy, traceFunction_constantTwist, pow_one, map_mul, map_phaseUnit,
      ← lineValue_puncturedDatum (hG.constantTwist (b := cyclotomicUnit K 2)) _ hy, mul_assoc]
    rfl
  have c : convOp (fun x ↦ z.re * f x) y = (z * (convOp f y : ℂ)).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    simp only [convOp, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [u, c, e, ← Complex.sub_re, ← mul_sub, hd] at bound
  have hzd : z * d = (‖d‖ : ℂ) := by
    unfold z
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (by simp [he])]
  change |(z * d).re| ≤ _ at bound
  rw [hzd, Complex.ofReal_re, abs_of_nonneg (norm_nonneg _)] at bound
  exact bound.trans_eq (by push_cast; ring)

private lemma alternative {a : K} {D : Finset K} (hs : (insert a D).card = 3) (hd : D.card = 2)
    (hq : 3 < Fintype.card K) {F G : WeilSheaf K 2 (puncturedAffineLine K (insert a D))}
    (hf : Column ι F r f) (hg : Column ι G t g) (hr : 2 ≤ r)
    (hzero : ∀ x ∈ insert a D, f x = 0) :
    |∑ y ∈ Ω(insert a D), convOp f y * g y| ≤ 21 * r * t * R ∨
      t ≤ 3 * r ∧ ∀ y ∉ insert a D, abs (|convOp f y| - |g y|) ≤ 15 * r / R := by
  obtain ⟨H, m, p, u, hm, he⟩ := mc_approx hs hd hq hf hr hzero
  by_cases hi : Nonempty (H.obj.carrier ≅ G.obj.carrier)
  · right
    have e : m = t := by_contra fun h ↦ moving_not_iso_of_rank_ne p.rank hg.rank h hi
    refine ⟨e ▸ hm, fun y hy ↦ ?_⟩
    rw [← coeff_iso p hg hi.some y hy, ← Real.norm_eq_abs (convOp f y), ← Complex.norm_real]
    exact (abs_norm_sub_norm_le ..).trans (he y hy)
  left
  have h := coeff_pair p u hg hs hq hi
  have err : |∑ y ∈ Ω(insert a D), (convOp f y - (coeff ι H y).re) * g y| ≤
      15 * r * t * R := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (15 * r / R * t) ?_).trans ?_)
    · intro y hy
      have hn := (mem_filter.mp hy).2
      have ht : |g y| ≤ t := by
        have h' := norm_map_traceFunction_le hg.pure.hasWeightsAtMost 1
          (puncturedAffineLinePoint K _ y hn)
        rw [hg.value y hn] at h'
        simpa [hg.rank] using h'
      rw [abs_mul]
      exact mul_le_mul ((Complex.abs_re_le_norm _).trans (he y hn)) ht
        (abs_nonneg _) (by positivity)
    rw [nsmul_eq_mul]
    have hu := card_le_univ (univ.filter (· ∉ insert a D))
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hu)
      (by positivity : 0 ≤ 15 * (r : ℝ) / R * t)).trans_eq ?_
    have := rootPos (K := K)
    field_simp
    rw [rootSq]
  simp only [sub_mul, sum_sub_distrib] at err
  have h' := (abs_sub_abs_le_abs_sub _ _).trans err
  have hm' : (m : ℝ) ≤ 3 * r := by exact_mod_cast hm
  linarith only [h', h, mul_le_mul_of_nonneg_right hm' (show 0 ≤ 2 * (t : ℝ) * R by positivity)]

end Comparison

open AppendixASheaf

/-- Full-field weight of one of the four quadratic twists. -/
def twist (i : ℕ) (b : Bool × Bool) (x : K) : ℝ :=
  if x = 0 ∨ x = 1 then 0 else mask (maskSet b.1 b.2) x * weight i x

def slice (i : ℕ) (b : Bool × Bool) (x y : K) : ℝ :=
  χ (y - x) * twist i b y

/-- One middle convolution with the extra root x. -/
def transform (i : ℕ) (b : Bool × Bool) (x y : K) : ℝ :=
  convOp (slice i b x) y

theorem transform_symm (hq : Fintype.card K % 4 = 1) (i : ℕ) (b : Bool × Bool) (x y : K) :
    transform i b x y = transform i b y x := by
  simp only [transform, convOp, slice, ch]
  congr 1
  refine sum_congr rfl fun z _ ↦ ?_
  rw [Basic.quadraticChar_sub_comm hq y z, Basic.quadraticChar_sub_comm hq x z]
  ring

private lemma slice_zero (i : ℕ) (b : Bool × Bool) (x y : K)
    (hy : y ∈ ({x, 0, 1} : Finset K)) : slice i b x y = 0 := by
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> simp [slice, twist, ch]

private lemma slice_abs (i : ℕ) (b : Bool × Bool) {x y : K}
    (hy : y ∉ ({x, 0, 1} : Finset K)) : |slice i b x y| = |weight i y| := by
  simp only [mem_insert, mem_singleton, not_or] at hy
  have h : y ∉ (maskSet b.1 b.2 : Finset K) := fun e ↦
    (not_or.mpr hy.2) ((mem_punctures_iff y).mp (maskSet_subset _ _ e))
  rw [slice, twist, ite_eq_right (not_or.mpr hy.2), abs_mul, abs_mul]
  have hc : |χ (y - x)| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, charSq (sub_ne_zero.mpr hy.1), Real.sqrt_one]
  rw [hc, one_mul]
  rcases NecklaceSealing.mask_sign h with e | e <;> simp [e]

private lemma slice_column [Fact (ringChar K ≠ 2)] (ι : PadicAlgCl 2 →+* ℂ) (i : ℕ)
    (b : Bool × Bool) (x : T) :
    ∃ A, Row12SingleMarkPairCancellationPush.Column (S := {x.val, 0, 1}) ι A (i + 2)
      (fun y ↦ (-1 : ℝ) ^ (i + 1) * slice i b x.val y) := by
  let S : Finset K := {x.val, 0, 1}
  let Z : Finset K := maskSet b.1 b.2
  have hn : x.val ∉ Z := fun e ↦ (not_or.mpr (regular x))
    ((mem_punctures_iff _).mp (maskSet_subset _ _ e))
  have hz : insert x.val Z ⊆ S :=
    insert_subset (mem_insert_self ..) ((maskSet_subset _ _).trans
       (by simp [S, LegendreSheaf.punctures]))
  have h := (Row12SingleMarkPairCancellationPush.column ι (a := (1 : Kˣ)) (S := S)
    (by simp [S]) (by simp [S]) (i + 1)).twist hz
  refine ⟨_, h.geom, h.pure, h.rank, h.paired, fun y hy ↦ ?_⟩
  rw [h.value y hy]
  have hh : ¬ (y = 0 ∨ y = 1) := by simp at hy; tauto
  apply congrArg Complex.ofReal
  simp only [Row12SingleMarkPairCancellationPush.u, Units.val_one, div_one, slice, twist,
    ite_eq_right hh, weight, chebUHalf, mask, prod_insert hn, ch, Z]
  ring

def correlation (j k : ℕ) (b c : Bool × Bool) (x : K) : ℝ :=
  (∑ y, transform j b x y * slice k c x y) / Q

private lemma negUnit (i : ℕ) : |(-1 : ℝ) ^ i| = 1 := by simp [abs_pow]

/-- Off a small correlation, the entire row has prescribed absolute values. -/
theorem correlation_alternative (hq : Fintype.card K % 4 = 1)
    (j k : ℕ) (b c : Bool × Bool) (x : T) :
    |correlation j k b c x.val| ≤ 21 * (j + 2 : ℝ) * (k + 2 : ℝ) / R ∨
      k + 2 ≤ 3 * (j + 2) ∧ ∀ y : T, y ≠ x →
        abs (|transform j b x.val y.val| - |weight k y.val|) ≤
        15 * (j + 2 : ℝ) / R := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨A, hf⟩ := slice_column ι j b x
  obtain ⟨B, hg⟩ := slice_column ι k c x
  obtain ⟨a, d⟩ := regular x
  have hs : ({x.val, 0, 1} : Finset K).card = 3 := by simp [a, d]
  have hm := alternative hs (by simp) (by have := Basic.card_ge_five_of_card_mod_four hq; omega)
    hf hg (by omega) (by intro y hy; rw [slice_zero j b _ _ hy, mul_zero])
  have e (y : K) : convOp (fun t ↦ (-1 : ℝ) ^ (j + 1) * slice j b x.val t) y =
      (-1 : ℝ) ^ (j + 1) * transform j b x.val y := by
    simp only [transform, convOp, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp only [e, Nat.cast_add, Nat.cast_ofNat] at hm
  rcases hm with h | h
  · left
    rw [sum_filter] at h
    have he (y : K) : (if y ∉ ({x.val, 0, 1} : Finset K) then
        (-1 : ℝ) ^ (j + 1) * transform j b x.val y * ((-1) ^ (k + 1) * slice k c x.val y)
        else 0) = (-1) ^ (j + 1) * (-1) ^ (k + 1) *
          (transform j b x.val y * slice k c x.val y) := by
      split
      · ring
      next hy => rw [slice_zero k c _ _ (not_not.mp hy)]; ring
    simp only [he, ← mul_sum, abs_mul, negUnit, one_mul] at h
    rw [correlation, abs_div, Nat.abs_cast]
    refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ Q)).trans_eq ?_
    have := rootPos (K := K)
    field_simp
    rw [rootSq]
  right
  refine ⟨h.1, fun y hy ↦ ?_⟩
  have hn : y.val ∉ ({x.val, 0, 1} : Finset K) := by
    simp [show y.val ≠ x.val from fun h ↦ hy (Subtype.ext h), (regular y).1, (regular y).2]
  simpa only [abs_mul, negUnit, one_mul, slice_abs _ _ hn] using h.2 _ hn

private lemma slice_l2 (hq : Fintype.card K % 4 = 1) (i : ℕ) (b : Bool × Bool) (x : K) :
    l2Norm (slice i b x) ≤ R * (i + 2 : ℝ) := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [l2Norm_sq, mul_pow, rootSq]
  refine (sum_le_card_nsmul _ _ ((i + 2 : ℝ) ^ 2) ?_).trans_eq (by simp)
  intro y _
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  by_cases hy : y ∈ ({x, 0, 1} : Finset K)
  · rw [slice_zero i b _ _ hy, abs_zero]; positivity
  rw [slice_abs i b hy]
  simp only [mem_insert, mem_singleton, not_or] at hy
  exact (AppendixAS3.abs_chebyshev_legendreV_le (i + 1) hy.2.1 hy.2.2).trans_eq
    (by push_cast; ring)

theorem abs_correlation_le (hq : Fintype.card K % 4 = 1)
    (j k : ℕ) (b c : Bool × Bool) (x : K) :
    |correlation j k b c x| ≤ (j + 2 : ℝ) * (k + 2 : ℝ) := by
  rw [correlation, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
  refine (abs_sum_mul_le_l2Norm_mul ..).trans ?_
  exact (mul_le_mul ((l2Norm_convOp_le hq _).trans (slice_l2 hq j b x))
    (slice_l2 hq k c x) (l2Norm_nonneg _) (by positivity)).trans_eq (by
      rw [mul_mul_mul_comm, ← sq, rootSq, mul_comm])

def exceptional (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (j k : ℕ) (b c : Bool × Bool) : Finset (localSet K) :=
  univ.filter fun x ↦ 21 * (j + 2 : ℝ) * (k + 2 : ℝ) / Real.sqrt (Fintype.card K) <
    |correlation j k b c x.val|

theorem exceptional_diameter (hq : Fintype.card K % 4 = 1)
    {j k : ℕ} {b c : Bool × Bool} {x y : T}
    (hx : x ∈ exceptional K j k b c) (hy : y ∈ exceptional K j k b c) :
    abs (|weight k x.val| - |weight k y.val|) ≤ 30 * (j + 2 : ℝ) / R := by
  by_cases h : x = y
  · rw [h, sub_self, abs_zero]; positivity
  have a := (correlation_alternative hq j k b c x).resolve_left
    (not_le.mpr (mem_filter.mp hx).2) |>.2 y (Ne.symm h)
  have d := (correlation_alternative hq j k b c y).resolve_left
    (not_le.mpr (mem_filter.mp hy).2) |>.2 x h
  rw [transform_symm hq] at d
  exact (abs_sub_le _ |transform j b x.val y.val| _).trans
    ((add_le_add ((abs_sub_comm ..).le.trans d) a).trans_eq (by ring))

section Density

open MeasureTheory Polynomial Row12FromOpenWordBridge
open Paley.Tree.Realization (semicircle semicircle_integral semicircle_interval)

private lemma scInt {f : ℝ → ℝ} (h : Continuous f) : Integrable f semicircle := by
  rw [← Measure.restrict_eq_self_of_ae_mem semicircle_interval]
  exact h.continuousOn.integrableOn_compact isCompact_Icc

private lemma polyMean (p : ℝ[X]) : mean p = ∫ x, p.eval x ∂semicircle := by
  suffices h : ∀ l, (∫ x, evalChebList l x ∂semicircle) = chebListMean l by
    simpa only [(exists_chebList_eq_poly p).choose_spec.2, mean] using
      (h (exists_chebList_eq_poly p).choose).symm
  intro l
  induction l with
  | nil => simp [evalChebList, chebListMean]
  | cons u l ih =>
    let f := fun t : ℝ ↦ (Chebyshev.U ℝ ((u.2 - 1 : ℕ) : ℤ)).eval (t / 2)
    have hf : Continuous f := by unfold f; fun_prop
    have hl : Continuous (evalChebList l) := by
      rw [show evalChebList l = (asPoly l).eval from (funext (eval_asPoly l)).symm]
      exact Polynomial.continuous _
    simp only [evalChebList_cons, chebListMean_cons]
    rw [integral_add (scInt (f := fun t ↦ u.1 * f t) (continuous_const.mul hf)) (scInt hl),
      ih, integral_const_mul, semicircle_integral]
    simp only [f, smul_eq_mul, semicircleDensity, Paley.Mellin.integral_semicircle_chebyshev_U,
      Nat.sub_eq_zero_iff_le]
    split <;> ring

/-- A continuous peak with arbitrarily small mass at any absolute Chebyshev level. -/
private lemma peak (k : ℕ) (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ y, 0 ≤ f y) ∧
      (∀ᶠ y in 𝓝 a, 1 / 2 ≤ f y) ∧
      (∫ x, f |(chebUPoly (k + 1)).eval x| ∂semicircle) < ε := by
  let p := chebUPoly (k + 1)
  have hn (z : ℝ) : p - C z ≠ 0 := by
    intro h
    have := chebUPoly_degree (k + 1)
    change p.natDegree = _ at this
    rw [sub_eq_zero.mp h, natDegree_C] at this
    omega
  have hz (z : ℝ) : ∀ᵐ x ∂semicircle, p.eval x ≠ z := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    apply ae_restrict_of_ae
    have h := (finite_setOfPred_isRoot (hn z)).measure_zero (μ := volume)
    simpa [ae_iff, IsRoot, eval_sub, sub_eq_zero] using h
  let f (n : ℕ) (y : ℝ) := (1 + |y - a|)⁻¹ ^ n
  have hc (n : ℕ) : Continuous (f n) := by
    unfold f
    fun_prop (disch := intros; positivity)
  have ht : Tendsto (fun n ↦ ∫ x, f n |p.eval x| ∂semicircle) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂semicircle)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ ((hc n).comp p.continuous.abs).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f n _ by unfold f; positivity)]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by simp))
    filter_upwards [hz a, hz (-a)] with x hx hy
    have hd : |p.eval x| ≠ a := by
      rcases le_total 0 (p.eval x) with h | h
      · rwa [abs_of_nonneg h]
      rw [abs_of_nonpos h, ne_eq, neg_eq_iff_eq_neg]
      exact hy
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by simpa using abs_pos.mpr (sub_ne_zero.mpr hd)))
  rw [integral_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  exact ⟨f n, hc n, fun _ ↦ by unfold f; positivity,
    (hc n).continuousAt.eventually (le_mem_nhds (by norm_num [f])), hn⟩

private lemma contAvg (hq : Fintype.card K % 4 = 1) {a : ℝ → ℝ}
    {p : ℝ[X]} {ε : ℝ} (he : 0 < ε)
    (hp : ∀ x ∈ Set.Icc (-2 : ℝ) 2, |p.eval x - a x| < ε) :
    |((∑ x : T, a (legendreV K x.val)) / Fintype.card T) - normTrace (D K p)| ≤ ε := by
  rw [D, normTrace, trace_diagonal, ← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib]
  refine div_le_of_le_mul₀ (by positivity) he.le ?_
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [mul_comm]
  refine (sum_le_card_nsmul _ _ ε ?_).trans_eq (by simp)
  intro x _
  rw [← vertexV_eq_legendreV hq, abs_sub_comm]
  exact (hp _ (abs_le.mp (show |vertexV K x| ≤ 2 from
    ChartToOpenPathComparison.abs_torusVertexV_le_two hq
      (ChartToOpenPathComparison.localToUnit x)))).le

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]

private lemma contLimit (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    {a : ℝ → ℝ} (ha : Continuous a) :
    Tendsto (fun n ↦ (∑ x : localSet (F n), a (legendreV (F n) x.val)) /
      Fintype.card (localSet (F n))) atTop (𝓝 (∫ x, a x ∂semicircle)) := by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-2) 2 a ha.continuousOn _ hd
  have hi : |mean p - ∫ t, a t ∂semicircle| ≤ ε / 4 := by
    rw [polyMean, ← integral_sub (scInt p.continuous) (scInt ha), ← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := semicircle)
      (f := fun t ↦ p.eval t - a t) (C := ε / 4)
      (semicircle_interval.mono fun t hx ↦ by rw [Real.norm_eq_abs]; exact (hp t hx).le)
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  filter_upwards [hgrow.eventually_ge_atTop 13,
    (hs.const_div_atTop (err p)).eventually (gt_mem_nhds hd)] with n hn he'
  have ht := (abs_trace_D (hq n) hn p).trans he'.le
  have hu := contAvg (hq n) hd hp
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [abs_le.mp ht, abs_le.mp hu, abs_le.mp hi, he]

private lemma concentration (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (j k : ℕ) (b c : Bool × Bool) {z : ℕ → ℝ} {a : ℝ} (hz : Tendsto z atTop (𝓝 a))
    (hx : ∀ n, ∀ x ∈ exceptional (F n) j k b c,
      abs (|weight k x.val| - z n) ≤ 30 * (j + 2 : ℝ) / Real.sqrt (Fintype.card (F n))) :
    Tendsto (fun n ↦ ((exceptional (F n) j k b c).card : ℝ) /
      Fintype.card (localSet (F n))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  obtain ⟨f, hf, hp, hl, hm⟩ := peak k a (show 0 < ε / 2 by positivity)
  obtain ⟨δ, hd, hu⟩ := Metric.eventually_nhds_iff.mp hl
  have ht := contLimit F hq hgrow (hf.comp (chebUPoly (k + 1)).continuous.abs)
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  have hδ : 0 < δ / 2 := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds hm), Metric.tendsto_nhds.mp hz _ hδ,
    (hs.const_div_atTop (30 * (j + 2 : ℝ))).eventually (gt_mem_nhds hδ)] with n hn hzn hen
  let P (x : localSet (F n)) := f |weight k x.val|
  have hsum : ((exceptional (F n) j k b c).card : ℝ) * (1 / 2) ≤ ∑ x, P x := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ ↦ hp _))
    intro x h
    apply hu
    refine (dist_triangle _ (z n) _).trans_lt ?_
    rw [Real.dist_eq]
    linarith only [(hx n x h).trans_lt hen, hzn]
  have hn' : (∑ x, P x) / Fintype.card (localSet (F n)) < ε / 2 := by
    simpa only [Function.comp_apply, Pi.abs_apply, chebUPoly_eval, P, weight] using hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hbound := (div_le_div_of_nonneg_right hsum
    (by positivity : 0 ≤ (Fintype.card (localSet (F n)) : ℝ))).trans_lt hn'
  rw [mul_one_div, div_right_comm] at hbound
  linarith only [hbound]

/-- The rows not controlled by square-root cancellation have density tending to zero. -/
theorem tendsto_exceptional (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (j k : ℕ) (b c : Bool × Bool) :
    Tendsto (fun n ↦ ((exceptional (F n) j k b c).card : ℝ) /
      Fintype.card (localSet (F n))) atTop (𝓝 0) := by
  have ex (n : ℕ) : ∃ z ∈ Set.Icc 0 (k + 2 : ℝ), ∀ x ∈ exceptional (F n) j k b c,
      abs (|weight k x.val| - z) ≤ 30 * (j + 2 : ℝ) / Real.sqrt (Fintype.card (F n)) := by
    by_cases h : (exceptional (F n) j k b c).Nonempty
    · obtain ⟨x, hx⟩ := h
      exact ⟨_, ⟨abs_nonneg _, abs_weight_le (hq n) k x⟩,
        fun _ hy ↦ exceptional_diameter (hq n) hy hx⟩
    exact ⟨0, ⟨le_rfl, by positivity⟩, fun x hx ↦ (h ⟨x, hx⟩).elim⟩
  choose z hz hx using ex
  refine tendsto_of_subseq_tendsto fun u hu ↦ ?_
  obtain ⟨a, _, v, hv, ha⟩ := isCompact_Icc.tendsto_subseq (x := z ∘ u) (fun n ↦ hz (u n))
  exact ⟨v, concentration (fun n ↦ F (u (v n))) (fun _ ↦ hq _)
    (hgrow.comp (hu.comp hv.tendsto_atTop)) j k b c ha (fun _ ↦ hx _)⟩

end Density

open Row12BothEdgesCancellationPush

local notation "N" => (Fintype.card T : ℝ)
local notation "P" => centeredCheb

/-- Each twist of the two summed vertices gives a separate triangle. -/
def piece (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (i j k : ℕ) (b c : Bool × Bool) : ℝ :=
  (∑ x : localSet K, weight i x.val * correlation j k b c x.val) / Fintype.card (localSet K)

theorem abs_piece_le (hq : Fintype.card K % 4 = 1) (i j k : ℕ) (b c : Bool × Bool) :
    |piece K i j k b c| ≤ (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ) *
      (((exceptional K j k b c).card : ℝ) / N + 21 / R) := by
  let s := exceptional K j k b c
  let A := (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have h (x : T) : |weight i x.val * correlation j k b c x.val| ≤
      (if x ∈ s then A else 0) + A * (21 / R) := by
    rw [abs_mul]
    split
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact (mul_le_mul (abs_weight_le hq i x) (abs_correlation_le hq j k b c x.val)
        (abs_nonneg _) (by positivity)).trans_eq (by unfold A; ring)
    next hx =>
      have hc : |correlation j k b c x.val| ≤ 21 * (j + 2 : ℝ) * (k + 2 : ℝ) / R :=
        le_of_not_gt (fun e ↦ hx (mem_filter.mpr ⟨mem_univ _, e⟩))
      exact (mul_le_mul (abs_weight_le hq i x) hc (abs_nonneg _) (by positivity)).trans_eq
        (by unfold A; ring)
  rw [piece, abs_div, Nat.abs_cast]
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum (fun x _ ↦ h x))) (by positivity : 0 ≤ N)).trans ?_
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const,
    card_univ, nsmul_eq_mul, nsmul_eq_mul, add_div, mul_add A]
  refine add_le_add (le_of_eq (by unfold s A; ring)) ?_
  rw [mul_comm N, mul_div_assoc]
  exact mul_le_of_le_one_right (by positivity) (div_self_le_one _)

theorem sum_twist (i : ℕ) (x : K) :
    ∑ b, twist i b x = if x ∈ T then 4 * weight i x else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases h : x = 0 ∨ x = 1
  · rcases h with rfl | rfl <;> simp [twist, localSet]
  obtain ⟨a, d⟩ := not_or.mp h
  simp only [Fintype.sum_bool, twist, ite_eq_right h, mask, prod_maskSet, localSet,
    mem_filter, mem_univ, true_and]
  rcases quadraticChar_dichotomy a with u | u <;>
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr d) with v | v <;>
    norm_num [u, v]
  ring

theorem sum_transform (hq : Fintype.card K % 4 = 1) (i : ℕ) (x y : K) :
    ∑ b, transform i b x y = 4 * kernel i x y := by
  simp only [transform, convOp, slice, ← mul_sum]
  rw [sum_comm, kernel, one_div, div_eq_inv_mul, mul_left_comm (4 : ℝ)]
  congr 1
  rw [← show univ.filter (· ∈ T) = T by simp, sum_filter, mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← mul_sum, ← mul_sum, sum_twist, Basic.quadraticChar_sub_comm hq y t]
  unfold ch
  split <;> ring

private lemma sum_corr (hq : Fintype.card K % 4 = 1) (j k : ℕ) (x : K) :
    ∑ b, ∑ c, correlation j k b c x =
      16 * ((∑ y ∈ T, kernel j x y * (χ (y - x) * weight k y)) / Q) := by
  have h (b : Bool × Bool) : ∑ c, correlation j k b c x =
      (∑ y, transform j b x y * (χ (y - x) * ∑ c, twist k c y)) / Q := by
    simp only [correlation, ← sum_div, slice]
    rw [sum_comm]
    simp only [mul_sum]
  simp only [h, ← sum_div]
  rw [sum_comm, ← mul_div_assoc]
  congr 1
  rw [← show univ.filter (· ∈ T) = T by simp, sum_filter, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← sum_mul, sum_transform hq, sum_twist]
  split <;> ring

theorem triangle_sum (hq : Fintype.card K % 4 = 1) (i j k : ℕ) :
    evaluate K (.triangle (P i) (P j) (P k)) =
      (∑ x : T, weight i x.val * ((∑ y ∈ T, kernel k x.val y *
        (χ (y - x.val) * weight j y)) / Q)) / N := by
  rw [evaluate, value, pairing, normTrace, trace]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply, ← sum_coe_sort T, sum_div, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [D, D, mul_diagonal, diagonal_mul, eval_weight hq, eval_weight hq, entry hq,
    sandwich_entry hq, symmetric hq x.val]
  rw [kernel_symm _ y.val]
  have := rootPos (K := K)
  field_simp
  rw [rootSq]
  ring

theorem triangle_pieces (hq : Fintype.card K % 4 = 1) (i j k : ℕ) :
    evaluate K (.triangle (P i) (P j) (P k)) =
      (∑ b, ∑ c, piece K i k j b c) / 16 := by
  have h (b : Bool × Bool) : ∑ c, piece K i k j b c =
      (∑ x : T, weight i x.val * ∑ c, correlation k j b c x.val) / N := by
    simp only [piece, ← sum_div]
    rw [sum_comm]
    simp only [mul_sum]
  simp only [h, ← sum_div]
  rw [sum_comm, triangle_sum hq, div_right_comm]
  congr 1
  rw [sum_div]
  exact sum_congr rfl fun x _ ↦ by rw [← mul_sum, sum_corr hq]; ring

private lemma sum_mask_le (g : Bool × Bool → ℝ) (d : ℝ) (hg : ∀ b, |g b| ≤ d) :
    |∑ b, g b| ≤ 4 * d := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ d (fun b _ ↦ hg b)).trans_eq ?_)
  norm_num [nsmul_eq_mul, Fintype.card_prod]

/-- A finite error bound in terms of the largest of the sixteen exceptional sets. -/
theorem abs_triangle_le (hq : Fintype.card K % 4 = 1) (i j k : ℕ) {δ : ℝ}
    (h : ∀ b c, ((exceptional K k j b c).card : ℝ) / N ≤ δ) :
    |evaluate K (.triangle (P i) (P j) (P k))| ≤
      (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ) * (δ + 21 / R) := by
  let A := (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ)
  let C := A * (δ + 21 / R)
  have ha : 0 ≤ A := by unfold A; positivity
  have hp (b c : Bool × Bool) : |piece K i k j b c| ≤ C := by
    refine (abs_piece_le hq i k j b c).trans ?_
    rw [mul_right_comm (i + 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (h b c) _) ha
  rw [triangle_pieces hq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  exact (div_le_div_of_nonneg_right (sum_mask_le _ _ fun b ↦ sum_mask_le _ _ (hp b))
    (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by unfold C A; ring)

theorem abs_triangle_of_rank (hq : Fintype.card K % 4 = 1) (i j k : ℕ)
    (h : 3 * (k + 2) < j + 2) :
    |evaluate K (.triangle (P i) (P j) (P k))| ≤
      21 * (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ) / R := by
  refine (abs_triangle_le hq i j k (δ := 0) ?_).trans_eq (by ring)
  intro b c
  have he : exceptional K k j b c = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    exact h.not_ge ((correlation_alternative hq k j b c x).resolve_left
      (not_le.mpr (mem_filter.mp hx).2)).1
  simp [he]

section Limits

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]

theorem tendsto_piece (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)
    (i j k : ℕ) (b c : Bool × Bool) :
    Tendsto (fun n ↦ piece (F n) i j k b c) atTop (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  have ht := ((tendsto_exceptional F hq hgrow j k b c).add
    (hs.const_div_atTop 21)).const_mul ((i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ))
  rw [add_zero, mul_zero] at ht
  exact squeeze_zero_norm (fun n ↦ abs_piece_le (hq n) i j k b c) ht

theorem tendsto_triangle (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (i j k : ℕ) :
    Tendsto (fun n ↦ evaluate (F n) (.triangle (P i) (P j) (P k))) atTop (𝓝 0) := by
  have ht := (tendsto_finsetSum univ fun b _ ↦ tendsto_finsetSum univ fun c _ ↦
    tendsto_piece F hq hgrow i k j b c).div_const 16
  simp only [sum_const_zero, zero_div] at ht
  exact ht.congr fun n ↦ (triangle_pieces (hq n) i j k).symm

end Limits

section Top

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open TameCurveBound NecklaceSealing AppendixAColumnL2 Row12SingleMarkPairCancellationPush

local notation "E" => PadicAlgCl 2
local notation "Ω" S:max => (univ.filter (· ∉ S))

attribute [local instance] extensionFintype extensionDecidableEq

variable [Fact (ringChar K ≠ 2)]

/- As in the marked pair argument, simultaneous recurrence detects the full
dimension of the top cohomology. Here we keep those eigenvalues. -/
private lemma spectrum_le {α : Type*} [Fintype α] (z : α → Circle) {c r M : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n : ℕ, n ≠ 0 → ‖∑ i, (z i : ℂ) ^ n‖ ≤ M + c * r ^ n) :
    (Fintype.card α : ℝ) ≤ M := by
  obtain ⟨a, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq (fun n : ℕ ↦ z ^ n)
  let d := fun n ↦ φ (n + n) - φ n
  have hd : Tendsto d atTop atTop := tendsto_atTop_mono
    (f := id) (fun n ↦ by have := hφ.add_le_nat n n; unfold d; simp only [id]; omega) tendsto_id
  have hu : Tendsto (fun n ↦ z ^ d n) atTop (𝓝 1) := by
    have h₂ : Tendsto (fun n : ℕ ↦ n + n) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n ↦ Nat.le_add_right _ _) tendsto_id
    have hp := (ht.comp h₂).div' ht
    rw [div_self'] at hp
    refine hp.congr fun n ↦ ?_
    change z ^ φ (n + n) / z ^ φ n = _
    rw [← Nat.sub_add_cancel (hφ.monotone (Nat.le_add_left n n)), pow_add,
      mul_div_cancel_right]
  have hc : Continuous (fun y : α → Circle ↦ ‖∑ i, (y i : ℂ)‖) :=
    (continuous_finsetSum _ fun i _ ↦ continuous_subtypeVal.comp (continuous_apply i)).norm
  have he := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').comp hd).const_mul c
  have hh := le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp hu)
    (he.const_add (M)) (by
      filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
      exact h (d n) hn.ne')
  simpa using hh

variable {S : Finset K} {ι : E →+* ℂ}
local notation "Y" => puncturedAffineLine K S

omit [DecidableEq K] in
private lemma top_rank (hs : 3 < Fintype.card K) {F : WeilSheaf K 2 Y} (hl : F.IsLisse)
    (hw : F.IsPunctuallyPureOfWeight ι 0) {r : ℕ}
    (hr : ∀ x, Module.finrank E (F.stalk x).carrier = r) :
    Module.finrank E (F.compactlySupportedCohomology 2).carrier ≤ r := by
  classical
  have h (n : ℕ) (hn : n ≠ 0) : ‖ι (∑ᶠ y, F.traceFunction n y)‖ ≤ r * Q ^ n := by
    let e := puncturedAffineLinePointsEquiv K S (galoisExtension K n)
    rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype, map_sum]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (r : ℝ) ?_).trans ?_)
    · intro y _
      simpa [hr] using norm_map_traceFunction_le hw.hasWeightsAtMost n (e.symm y)
    rw [nsmul_eq_mul, mul_comm]
    gcongr
    rw [← Nat.cast_pow, Nat.cast_le, ← Nat.card_eq_fintype_card,
      ← nat_card_galoisExtension K n hn, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective _ Subtype.val_injective
  let A := F.compactlySupportedCohomology 2
  let B := F.compactlySupportedCohomology 1
  have h₁ : B.HasWeightsAtMost ι (Nat.card K) 1 := by
    have h₀ := ((WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr
      hw.isMixedOfWeightsAtMost).hasWeightsAtMostOver_compactlySupportedCohomology 1
    rw [Int.cast_one, zero_add] at h₀
    exact h₀
  have h₂ : A.IsPureOfWeight ι (Nat.card K) 2 := by
    have h₀ := isPureOfWeightOver_compactlySupportedCohomology_two ι F hl hw
    rw [zero_add] at h₀
    exact h₀
  let W := A.frobeniusEnd.charpoly.roots
  have ht (i : W) : ‖ι (i : E) / (Fintype.card K : ℂ)‖ = 1 := by
    have e := h₂ i ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp
        (Multiset.count_pos.mp (Nat.zero_lt_of_lt i.snd.isLt))))
    rw [norm_div, e, Complex.norm_natCast, Nat.card_eq_fintype_card]
    norm_num [Fintype.card_ne_zero]
  let z (i : W) : Circle := ⟨_, mem_sphere_zero_iff_norm.mpr (ht i)⟩
  have hq : 1 < Q := by exact_mod_cast (show 1 < Fintype.card K by omega)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [← LinearMap.card_roots_charpoly A.frobeniusEnd, ← Multiset.card_coe]
  refine spectrum_le z (c := Module.finrank E B.carrier) (r := R / Q)
    (by positivity) ((div_lt_one (by positivity)).mpr (by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_lt_self_of_one_lt hq (by norm_num))) ?_
  intro n hn
  have hb : ‖ι (LinearMap.trace E _ (B.frobeniusEnd ^ n))‖ ≤
      Module.finrank E B.carrier * R ^ n := by
    simpa only [Nat.card_eq_fintype_card, Real.sqrt_eq_rpow] using
      h₁.norm_map_trace_frobeniusEnd_pow_le n
  have he : ∑ i : W, ι (i : E) ^ n = ι (LinearMap.trace E _ (A.frobeniusEnd ^ n)) := by
    rw [LinearMap.trace_pow_eq_sum_pow_roots_charpoly, map_multiset_sum, Multiset.map_map]
    change _ = (W.map _).sum
    rw [← Multiset.map_univ]
    simp
  change ‖∑ i : W, (ι (i : E) / (Fintype.card K : ℂ)) ^ n‖ ≤ _
  simp only [div_pow, ← sum_div, he, norm_div, norm_pow, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity), add_mul, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have ha := h n hn
  rw [MellinMultConv.curve_trace F hl hn, map_sub] at ha
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add ha hb).trans ?_)
  exact le_of_eq (by ring)

omit [DecidableEq K] in
private lemma first_trace {F : WeilSheaf K 2 Y}
    (hl : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι 0)
    {r : ℕ} (hr : ∀ x, Module.finrank E (F.stalk x).carrier = r)
    (hu : Paired F) (hs : S.card = 3) (hq : 3 < Fintype.card K) :
    ‖ι (LinearMap.trace E _ (F.compactlySupportedCohomology 1).frobeniusEnd)‖ ≤
      3 * (r : ℝ) * R := by
  classical
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset K).card by rwa [card_univ, hs])
  have e := pairedEuler hl hr hu hz
  rw [compactlySupportedEulerChar_curve hl,
    compactlySupportedEulerChar_adicConstant_puncturedAffineLine, hs] at e
  have h₂ := top_rank hq hl hw hr
  have h₁ : Module.finrank E (F.compactlySupportedCohomology 1).carrier ≤ 3 * r := by
    norm_num at e
    omega
  have h := ((WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr
    hw.isMixedOfWeightsAtMost).hasWeightsAtMostOver_compactlySupportedCohomology 1
  rw [Int.cast_one, zero_add] at h
  have u := h.norm_map_trace_frobeniusEnd_pow_le 1
  simp only [pow_one, Nat.card_eq_fintype_card, ← Real.sqrt_eq_rpow] at u
  exact u.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) (Real.sqrt_nonneg _))

/-- A real sign records the convention for the elliptic trace. The expansion
witness is retained so that tensor products have controlled Euler characteristic. -/
structure Factor (ι : E →+* ℂ) (S : Finset K) where
  sheaf : WeilSheaf K 2 (puncturedAffineLine K S)
  lisse : sheaf.IsLisse
  pure : sheaf.IsPunctuallyPureOfWeight ι 0
  rank : ℕ
  dim : ∀ z, Module.finrank E (sheaf.stalk z).carrier = rank
  expansion : Restartable sheaf
  sign : ℝ
  unit : |sign| = 1

namespace Factor

variable (A B : Factor ι S)

/-- Tensor multiplication retains all the error bookkeeping. -/
def prod : Factor ι S where
  sheaf := A.sheaf.tensorObj B.sheaf A.lisse
  lisse := A.lisse.tensorObj B.lisse
  pure := by simpa only [add_zero] using A.pure.tensorObj A.lisse B.pure
  rank := A.rank * B.rank
  dim z := by rw [KatzMC.finrank_stalk_tensorObj, A.dim, B.dim]
  expansion := by
    obtain ⟨_, u, e⟩ := (show Paired A.sheaf from A.expansion)
    obtain ⟨_, v, d⟩ := (show Paired B.sheaf from B.expansion)
    exact ⟨_, v.mul u, fun n h y ↦ by rw [traceFunction_tensorObj, d n h, e n h]⟩
  sign := A.sign * B.sign
  unit := by rw [abs_mul, A.unit, B.unit, one_mul]

def atPoint (y : K) : ℂ := A.sign * coeff ι A.sheaf y

/-- Only the Frobenius action on the geometric coinvariants contributes at scale q. -/
def top : ℝ := A.sign * (ι (LinearMap.trace E _
  (A.sheaf.compactlySupportedCohomology 2).frobeniusEnd)).re

theorem atPoint_prod (y : K) :
    (A.prod B).atPoint y = A.atPoint y * B.atPoint y := by
  simp only [prod, atPoint, coeff, Complex.ofReal_mul]
  split
  · rw [traceFunction_tensorObj, map_mul]; ring
  ring

theorem norm_atPoint_le (y : K) : ‖A.atPoint y‖ ≤ A.rank := by
  rw [atPoint, norm_mul, Complex.norm_real, Real.norm_eq_abs, A.unit, one_mul, coeff]
  split
  next h =>
    simpa [A.dim] using norm_map_traceFunction_le A.pure.hasWeightsAtMost 1
      (puncturedAffineLinePoint K S y h)
  simp

theorem abs_sum_sub_top_le (hs : S.card = 3) (hq : 3 < Fintype.card K) :
    |(∑ y ∈ Ω S, (A.atPoint y).re) - A.top| ≤ 3 * (A.rank : ℝ) * R := by
  have e : ∑ y ∈ Ω S, coeff ι A.sheaf y = ι (∑ᶠ y, A.sheaf.traceFunction 1 y) :=
    sum_puncturedAffineLine_eq ι A.sheaf
  have h := first_trace A.lisse A.pure A.dim A.expansion hs hq
  simp only [atPoint, top, Complex.re_ofReal_mul, ← mul_sum, ← Complex.re_sum, e,
    MellinMultConv.curve_trace A.sheaf A.lisse one_ne_zero, pow_one, map_sub, Complex.sub_re]
  rw [mul_sub, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, A.unit, one_mul]
  exact (Complex.abs_re_le_norm _).trans h

open ProEtale NecklaceMC

omit [DecidableEq K] in
/-- A contribution in degree two requires a geometric map to the dual. -/
theorem top_prod_eq_zero_of_no_map
    (h : Subsingleton (A.sheaf.obj.carrier ⟶ (B.sheaf.dual B.lisse).obj.carrier)) :
    (A.prod B).top = 0 := by
  have : Subsingleton ((A.prod B).sheaf.compactlySupportedCohomology 2).carrier :=
    subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants (A.prod B).lisse
      (coinvariants_of_hom_dual A.lisse B.lisse h)
  rw [top, LinearMap.trace_eq_zero_of_subsingleton, map_zero, Complex.zero_re, mul_zero]

omit [DecidableEq K] in
theorem top_prod_eq_zero_of_rank (hg : A.sheaf.IsGeometricallyIrreducible)
    (hr : B.rank < A.rank) : (A.prod B).top = 0 := by
  classical
  have : IrreducibleSpace (Y ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S A.sheaf A.lisse).irreducibleSpace_geometricFiber
  refine A.top_prod_eq_zero_of_no_map B (subsingleton_of_forall_eq 0 fun f ↦ ?_)
  by_contra hf
  have g : IsIrreducibleAdicLocalSystem A.sheaf.obj.carrier := hg
  have := g.mono_of_ne_zero B.lisse.dual f hf
  obtain ⟨a, ha⟩ := (Y ↘ Spec (.of K)).exists_mem_finitePoints
  let x : (Y).finitePoints := ⟨a, ha⟩
  let z := (Y ↘ Spec (.of K)).geometricFiberPointOfFinitePoint x
  have h := finrank_geometricStalkFunctor_le_of_mono B.lisse.dual f z
  exact hr.not_ge ((A.dim x).symm.le.trans
    (h.trans ((finrankStalk_dual B.lisse x).trans (B.dim x)).le))

end Factor

local notation "U" x:max => ({x, 0, 1} : Finset K)
local notation "M" => Bool × Bool

/-- The two opposite vertices use the same
family of middle convolutions. At the remaining inner vertex use the seed itself. -/
structure Models (ι : E →+* ℂ) (x : T) where
  side : ℕ → M → Factor ι (U x.val)
  center : ℕ → M → Factor ι (U x.val)
  side_geom : ∀ i b, (side i b).sheaf.IsGeometricallyIrreducible
  center_geom : ∀ i b, (center i b).sheaf.IsGeometricallyIrreducible
  side_rank : ∀ i b, (side i b).rank ≤ 3 * (i + 2)
  center_rank : ∀ i b, (center i b).rank = i + 2
  side_error : ∀ i b y, y ∉ U x.val →
    ‖(transform i b x.val y : ℂ) - (side i b).atPoint y‖ ≤ 15 * (i + 2 : ℝ) / R
  center_value : ∀ i b y, y ∉ U x.val → (center i b).atPoint y = twist i b y

omit [Fact (ringChar K ≠ 2)] in
private lemma three (x : T) : (U x.val).card = 3 := by
  simp [(regular x).1, (regular x).2]

private lemma side_exists (ι : E →+* ℂ) (x : T) (hq : 3 < Fintype.card K) (i : ℕ) (b : M) :
    ∃ A : Factor ι (U x.val), A.sheaf.IsGeometricallyIrreducible ∧ A.rank ≤ 3 * (i + 2) ∧
      ∀ y ∉ U x.val, ‖(transform i b x.val y : ℂ) - A.atPoint y‖ ≤ 15 * (i + 2 : ℝ) / R := by
  obtain ⟨F, h⟩ := slice_column ι i b x
  obtain ⟨G, m, p, u, hd, hu⟩ := mc_approx (three x) (by simp) hq h (by omega)
    (by intro y hy; rw [slice_zero i b _ _ hy, mul_zero])
  let s := (-1 : ℝ) ^ (i + 1)
  refine ⟨⟨G, p.geom.1, p.pure, m, p.rank, u, s, negUnit _⟩, p.geom, hd, fun y hy ↦ ?_⟩
  have ee : convOp (fun t ↦ s * slice i b x.val t) y = s * transform i b x.val y := by
    simp only [transform, convOp, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have e := hu y hy
  rw [ee, Complex.ofReal_mul, Nat.cast_add, Nat.cast_ofNat] at e
  change ‖(transform i b x.val y : ℂ) - s * coeff ι G y‖ ≤ _
  have hn : ‖(s : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, negUnit]
  have hsq : (s : ℂ) * s = 1 := by
    rw [← sq, ← Complex.ofReal_pow, ← sq_abs s, negUnit, one_pow, Complex.ofReal_one]
  rw [← one_mul ‖_‖, ← hn, ← norm_mul, mul_sub, ← mul_assoc, hsq, one_mul]
  exact e

private lemma center_exists (ι : E →+* ℂ) (x : T) (i : ℕ) (b : M) :
    ∃ A : Factor ι (U x.val), A.sheaf.IsGeometricallyIrreducible ∧ A.rank = i + 2 ∧
      ∀ y ∉ U x.val, A.atPoint y = twist i b y := by
  have hz : maskSet b.1 b.2 ⊆ U x.val :=
    (maskSet_subset _ _).trans (by simp [LegendreSheaf.punctures])
  have h := (column ι (a := (1 : Kˣ)) (S := U x.val)
    (by simp) (by simp) (i + 1)).twist hz
  refine ⟨⟨_, h.geom.1, h.pure, i + 2, h.rank, h.paired, _, negUnit (i + 1)⟩,
    h.geom, rfl, fun y hy ↦ ?_⟩
  have hh : ¬ (y = 0 ∨ y = 1) := by simp at hy; tauto
  rw [Factor.atPoint, coeff, dite_eq_left hy, h.value]
  simp only [u, Units.val_one, div_one, twist, ite_eq_right hh, weight, chebUHalf]
  rw [← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have e : ((-1 : ℝ) ^ (i + 1)) ^ 2 = 1 := by rw [← sq_abs, negUnit, one_pow]
  change _ * (_ * (_ * weight i y)) = mask (maskSet b.1 b.2) y * weight i y
  linear_combination mask (maskSet b.1 b.2) y * weight i y * e

theorem models_exist (ι : E →+* ℂ) (x : T) (hq : 3 < Fintype.card K) :
    Nonempty (Models ι x) := by
  choose A g d e using side_exists ι x hq
  choose B h r v using center_exists ι x
  exact ⟨A, B, g, h, d, r, e, v⟩

namespace Models

variable {x : localSet K} (m : Models ι x)

def triple (j k l : ℕ) (b c d : M) : Factor ι (U x.val) :=
  (m.center k c).prod ((m.side j b).prod (m.side l d))

private lemma side_bound (i : ℕ) (b : M) (y : K) :
    ‖(m.side i b).atPoint y‖ ≤ 3 * (i + 2 : ℝ) :=
  ((m.side i b).norm_atPoint_le y).trans (by exact_mod_cast m.side_rank i b)

include m in
private lemma transform_bound (hq : 3 < Fintype.card K) (i : ℕ) (b : M)
    {y : K} (hy : y ∉ U x.val) : ‖(transform i b x.val y : ℂ)‖ ≤ 18 * (i + 2 : ℝ) := by
  have hr : 1 ≤ R := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ Fintype.card K by omega))
  have h := norm_le_norm_sub_add (transform i b x.val y : ℂ) ((m.side i b).atPoint y)
  have hu := (m.side_error i b y hy).trans (div_le_self (by positivity) hr)
  linarith only [h, hu, m.side_bound i b y]

private lemma point_error (hq : 3 < Fintype.card K) (j k l : ℕ) (b c d : M)
    {y : K} (hy : y ∉ U x.val) :
    |transform j b x.val y * twist k c y * transform l d x.val y -
      ((m.triple j k l b c d).atPoint y).re| ≤
      315 * (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ) / R := by
  let a : ℂ := transform j b x.val y
  let a' := (m.side j b).atPoint y
  let u := (m.center k c).atPoint y
  let v : ℂ := transform l d x.val y
  let v' := (m.side l d).atPoint y
  have hu : ‖u‖ ≤ k + 2 := ((m.center k c).norm_atPoint_le y).trans_eq
    (by rw [m.center_rank]; push_cast; rfl)
  have e : transform j b x.val y * twist k c y * transform l d x.val y -
      ((m.triple j k l b c d).atPoint y).re =
      ((a - a') * u * v + a' * u * (v - v')).re := by
    rw [show (a - a') * u * v + a' * u * (v - v') =
      a * u * v - u * (a' * v') by ring]
    simp only [triple, Factor.atPoint_prod, a, a', u, v, v', m.center_value k c y hy,
      Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le ..).trans ?_)
  simp only [norm_mul]
  exact (add_le_add (mul_le_mul (mul_le_mul (m.side_error j b y hy) hu
    (norm_nonneg _) (by positivity)) (m.transform_bound hq l d hy) (norm_nonneg _)
    (by positivity)) (mul_le_mul (mul_le_mul (m.side_bound j b y) hu (norm_nonneg _)
    (by positivity)) (m.side_error l d y hy) (norm_nonneg _) (by positivity))).trans_eq (by ring)

theorem abs_triple_sub_top_le (hq : 3 < Fintype.card K) (j k l : ℕ) (b c d : M) :
    |(∑ y ∈ Ω(U x.val), transform j b x.val y * twist k c y * transform l d x.val y) -
      (m.triple j k l b c d).top| ≤
      342 * (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ) * R := by
  let A := m.triple j k l b c d
  let B := (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ)
  have hb : 0 ≤ B := by unfold B; positivity
  have ht : (A.rank : ℝ) ≤ 9 * B := by
    have h : A.rank ≤ (k + 2) * (3 * (j + 2) * (3 * (l + 2))) :=
      Nat.mul_le_mul (m.center_rank k c).le (Nat.mul_le_mul (m.side_rank j b) (m.side_rank l d))
    refine (Nat.cast_le (α := ℝ) |>.mpr h).trans_eq ?_
    unfold B
    push_cast
    ring
  refine (abs_sub_le _ (∑ y ∈ Ω(U x.val), (A.atPoint y).re) _).trans ?_
  rw [← sum_sub_distrib]
  refine (add_le_add ((abs_sum_le_sum_abs ..).trans
    (sum_le_card_nsmul _ _ (315 * B / R) ?_)) ((A.abs_sum_sub_top_le (three x) hq).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
        (Real.sqrt_nonneg _)))).trans ?_
  · intro y hy
    exact (m.point_error hq j k l b c d (mem_filter.mp hy).2).trans_eq (by unfold B; ring)
  · rw [nsmul_eq_mul]
    have hc : ((Ω(U x.val)).card : ℝ) ≤ Q := by exact_mod_cast card_le_univ _
    refine (add_le_add (mul_le_mul_of_nonneg_right hc
      (show 0 ≤ 315 * B / R by positivity)) (le_refl _)).trans_eq ?_
    have := rootPos (K := K)
    unfold B
    field_simp
    rw [rootSq]
    ring

/-- The sum over the 64 choices of twists, before dividing by q. -/
def obstruction (j k l : ℕ) : ℝ :=
  (∑ b, ∑ c, ∑ d, (m.triple j k l b c d).top) / 64

theorem obstruction_eq_zero_of_rank {j k l : ℕ}
    (h : 9 * (j + 2) * (l + 2) < k + 2) : m.obstruction j k l = 0 := by
  have e (b c d : M) : (m.triple j k l b c d).top = 0 := by
    apply Factor.top_prod_eq_zero_of_rank _ _ (m.center_geom k c)
    rw [m.center_rank]
    refine lt_of_le_of_lt (Nat.mul_le_mul (m.side_rank j b) (m.side_rank l d)) ?_
    exact lt_of_eq_of_lt (by ring) h
  simp only [obstruction, e, sum_const_zero, zero_div]

end Models

/-- A four-cycle cut at x. The remaining normalization is 1/q. -/
def fourRow (j k l : ℕ) (x : K) : ℝ :=
  ∑ y ∈ T, kernel j x y * weight k y * kernel l x y

omit [Fact (ringChar K ≠ 2)] in
theorem four_sum (hq : Fintype.card K % 4 = 1) (i j k l : ℕ) :
    evaluate K (.four (P i) (P j) (P k) (P l)) =
      (∑ x : T, weight i x.val * (fourRow j k l x.val / Q)) / N := by
  rw [evaluate, value, pairing, normTrace, trace]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply, fourRow, ← sum_coe_sort T, sum_div, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [D, D, mul_diagonal, diagonal_mul, eval_weight hq, eval_weight hq, sandwich_entry hq,
    sandwich_entry hq]
  rw [kernel_symm _ y.val]
  have := rootPos (K := K)
  field_simp
  rw [rootSq]
  ring

omit [Fact (ringChar K ≠ 2)] in
private lemma row_split (hq : Fintype.card K % 4 = 1) (j k l : ℕ) (x : T) :
    fourRow j k l x.val =
      kernel j x.val x.val * weight k x.val * kernel l x.val x.val +
        (∑ b, ∑ c, ∑ d, ∑ y ∈ Ω(U x.val),
          transform j b x.val y * twist k c y * transform l d x.val y) / 64 := by
  rw [fourRow, ← add_sum_erase _ _ x.property]
  congr 1
  have e : (Ω(U x.val)).filter (· ∈ T) = (localSet K).erase x.val := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_erase, mem_insert, mem_singleton]
    by_cases hy : y ∈ T
    · obtain ⟨h₁, h₂⟩ := regular (K := K) ⟨y, hy⟩
      simp [hy, show y ≠ 0 from h₁, show y ≠ 1 from h₂]
    simp [hy]
  rw [← e, sum_filter]
  have aux (b c : M) : (∑ d, ∑ y ∈ Ω(U x.val),
      transform j b x.val y * twist k c y * transform l d x.val y) =
      ∑ y ∈ Ω(U x.val), transform j b x.val y * twist k c y * (4 * kernel l x.val y) := by
    rw [sum_comm]
    simp only [← mul_sum, sum_transform hq]
  have aux' (b : M) : (∑ c, ∑ y ∈ Ω(U x.val),
      transform j b x.val y * twist k c y * (4 * kernel l x.val y)) =
      ∑ y ∈ Ω(U x.val), transform j b x.val y * (∑ c, twist k c y) * (4 * kernel l x.val y) := by
    rw [sum_comm]
    simp only [mul_sum, sum_mul]
  simp only [aux, aux']
  rw [sum_comm (s := univ), sum_div]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← sum_mul, ← sum_mul, sum_transform hq, sum_twist]
  split <;> ring

omit [Fact (ringChar K ≠ 2)] in
private lemma sum_masks_bound (f : M → M → M → ℝ) (C : ℝ)
    (h : ∀ b c d, |f b c d| ≤ C) : |∑ b, ∑ c, ∑ d, f b c d| ≤ 64 * C := by
  exact (sum_mask_le _ _ fun b ↦ sum_mask_le _ _ fun c ↦ sum_mask_le _ _ (h b c)).trans_eq
    (by ring)

theorem Models.abs_fourRow_sub_le {x : T} (m : Models ι x)
    (hq : Fintype.card K % 4 = 1) (j k l : ℕ) :
    |fourRow j k l x.val - m.obstruction j k l| ≤
      346 * (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ) * R := by
  have h3 := Basic.card_ge_five_of_card_mod_four hq
  have h4 : 3 < Fintype.card K := by omega
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ Fintype.card K by omega))
  rw [row_split hq, Models.obstruction, add_sub_assoc, ← sub_div, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  refine (abs_add_le ..).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64), abs_mul, abs_mul]
  have hd := mul_le_mul (mul_le_mul (abs_kernel_diag_le hq j x.val) (abs_weight_le hq k x)
    (abs_nonneg _) (by positivity)) (abs_kernel_diag_le hq l x.val) (abs_nonneg _) (by positivity)
  refine (add_le_add (hd.trans (le_mul_of_one_le_right (by positivity) hR))
    (div_le_div_of_nonneg_right (sum_masks_bound _ _ (m.abs_triple_sub_top_le h4 j k l))
      (by norm_num))).trans_eq (by ring)

/-- The only term left is a weighted trace on top cohomology, averaged over x. -/
def fourTop (m : ∀ x : T, Models ι x) (i j k l : ℕ) : ℝ :=
  (∑ x : T, weight i x.val * ((m x).obstruction j k l / Q)) / N

theorem abs_four_sub_top_le (hq : Fintype.card K % 4 = 1)
    (m : ∀ x : T, Models ι x) (i j k l : ℕ) :
    |evaluate K (.four (P i) (P j) (P k) (P l)) - fourTop m i j k l| ≤
      346 * (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ) / R := by
  rw [four_sum hq, fourTop, ← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  rw [mul_comm]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _
    (346 * (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ) / R) ?_).trans_eq ?_)
  · intro x _
    rw [← mul_sub, ← sub_div, abs_mul, abs_div, Nat.abs_cast]
    refine (mul_le_mul (abs_weight_le hq i x)
      (div_le_div_of_nonneg_right ((m x).abs_fourRow_sub_le hq j k l)
        (by positivity : 0 ≤ Q)) (by positivity) (by positivity)).trans_eq ?_
    have := rootPos (K := K)
    field_simp
    rw [rootSq]
  simp

theorem fourTop_eq_zero_of_rank (m : ∀ x : T, Models ι x) {i j k l : ℕ}
    (h : 9 * (j + 2) * (l + 2) < k + 2) : fourTop m i j k l = 0 := by
  simp only [fourTop, fun x ↦ (m x).obstruction_eq_zero_of_rank h, zero_div, mul_zero,
    sum_const_zero]

end Top

/-- One choice of sheaves suffices. The finite bound above holds for every choice. -/
def topAverage (hq : Fintype.card K % 4 = 1) (i j k l : ℕ) : ℝ := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  let ι := (PadicAlgCl.nonempty_ringHom_complex 2).some
  have h : 3 < Fintype.card K := by
    have := Basic.card_ge_five_of_card_mod_four hq
    omega
  exact fourTop (fun x : T ↦ (models_exist ι x h).some) i j k l

theorem abs_four_sub_topAverage_le (hq : Fintype.card K % 4 = 1) (i j k l : ℕ) :
    |evaluate K (.four (P i) (P j) (P k) (P l)) - topAverage hq i j k l| ≤
      346 * (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ) / R := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  unfold topAverage
  apply abs_four_sub_top_le hq

theorem tendsto_four_iff_top
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (i j k l : ℕ) :
    Tendsto (fun n ↦ evaluate (F n) (.four (P i) (P j) (P k) (P l))) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ topAverage (hq n) i j k l) atTop (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  have hd : Tendsto (fun n ↦ evaluate (F n) (.four (P i) (P j) (P k) (P l)) -
      topAverage (hq n) i j k l) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ abs_four_sub_topAverage_le (hq n) i j k l)
      (hs.const_div_atTop (346 * (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ)))
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub hd
  · intro h
    simpa only [sub_add_cancel, add_zero] using hd.add h

/-- No restriction on the degree opposite the large weight. -/
theorem abs_four_of_rank (hq : Fintype.card K % 4 = 1) (i j k l : ℕ)
    (h : 9 * (j + 2) * (l + 2) < k + 2) :
    |evaluate K (.four (P i) (P j) (P k) (P l))| ≤
      346 * (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ) / R := by
  have e : topAverage hq i j k l = 0 := by
    let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
    unfold topAverage
    exact fourTop_eq_zero_of_rank _ h
  simpa only [e, sub_zero] using abs_four_sub_topAverage_le hq i j k l

theorem four_rotate (K : Type) [Field K] [Fintype K] [DecidableEq K] (i j k l : ℕ) :
    evaluate K (.four (P i) (P j) (P k) (P l)) =
      evaluate K (.four (P j) (P k) (P l) (P i)) := by
  simp only [evaluate, value, pairing, normTrace, sandwich, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (D K (P i)), Matrix.mul_assoc, Matrix.trace_mul_comm (localX K)]
  simp only [Matrix.mul_assoc]

/-- One of the four possible central ranks can exclude all geometric maps. -/
def rankGap (i j k l : ℕ) : Prop :=
  9 * (j + 2) * (l + 2) < k + 2 ∨ 9 * (k + 2) * (i + 2) < l + 2 ∨
  9 * (l + 2) * (j + 2) < i + 2 ∨ 9 * (i + 2) * (k + 2) < j + 2

theorem abs_four_of_rankGap (hq : Fintype.card K % 4 = 1) (i j k l : ℕ)
    (h : rankGap i j k l) :
    |evaluate K (.four (P i) (P j) (P k) (P l))| ≤
      346 * (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ) / R := by
  rcases h with h | h | h | h
  · exact abs_four_of_rank hq i j k l h
  · rw [four_rotate]
    exact (abs_four_of_rank hq j k l i h).trans_eq (by ring)
  · rw [four_rotate, four_rotate K j]
    exact (abs_four_of_rank hq k l i j h).trans_eq (by ring)
  · rw [four_rotate, four_rotate K j, four_rotate K k]
    exact (abs_four_of_rank hq l i j k h).trans_eq (by ring)

theorem tendsto_four_of_rank
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop) (i j k l : ℕ)
    (h : rankGap i j k l) :
    Tendsto (fun n ↦ evaluate (F n) (.four (P i) (P j) (P k) (P l))) atTop (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  exact squeeze_zero_norm (fun n ↦ abs_four_of_rankGap (hq n) i j k l h)
    (hs.const_div_atTop (346 * (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ)))

section Fourier

open QuadraticGauss FiniteField

variable (ψ : AddChar K ℂ)

/-- The full additive transform uses a quadratic multiplier, including zero at frequency zero. -/
theorem transform_fourier (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (j : ℕ) (b : Bool × Bool) (x y : K) :
    (transform j b x y : ℂ) = fourierTransform ψ⁻¹ (fun ξ ↦ (quadraticChar K ξ : ℂ) *
      fourierTransform ψ (fun t ↦ (slice j b x t : ℂ)) ξ) y / (quadGaussSum ψ⁻¹ * ↑R) := by
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  rw [fourierTransform_mul_quadraticChar_fourierTransform hk, ← div_div,
    mul_div_cancel_left₀ _ (quadGaussSum_ne_zero hk (inv_ne_one.mpr hψ))]
  simp only [transform, convOp, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_intCast, div_eq_inv_mul, Complex.ofReal_inv, mul_one]
  simp only [mul_comm]

def wave : Matrix T K ℂ := .of fun x ξ ↦
  (quadraticChar K ξ : ℂ) * ψ (x.val * ξ) / (quadGaussSum ψ * ↑R)

def back : Matrix K T ℂ := .of fun ξ x ↦ ψ (-(x.val * ξ))

private lemma wave_back (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1) :
    wave ψ * back ψ = (L).map Complex.ofRealHom := by
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  ext x y : 1
  simp only [wave, back, Matrix.mul_apply, of_apply, div_mul_eq_mul_div, mul_assoc,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul, ← sum_div]
  rw [quadGaussSum_mul_left hk, ← div_div, mul_div_cancel_right₀ _ (quadGaussSum_ne_zero hk hψ),
    map_apply, entry hq]
  simp [ch]

/-- One frequency step. Its trace products use the original chart size as denominator. -/
def dualStep (i : ℕ) : Matrix K K ℂ :=
  back ψ * ((D K (P i)).map Complex.ofRealHom * wave ψ)

theorem dualStep_apply (hq : Fintype.card K % 4 = 1) (i : ℕ) (ξ η : K) :
    dualStep ψ i ξ η =
      (∑ x : T, (weight i x.val : ℂ) * ψ (x.val * (η - ξ))) * (quadraticChar K η : ℂ) /
        (quadGaussSum ψ * ↑R) := by
  have e : (D K (P i)).map Complex.ofRealHom =
      diagonal (fun x : T ↦ (weight i x.val : ℂ)) := by
    ext x y : 1
    simp only [map_apply, D, diagonal_apply, eval_weight hq]
    split <;> simp
  rw [dualStep, e, Matrix.mul_apply, sum_mul, sum_div]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [diagonal_mul]
  rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  simp only [wave, back, of_apply]
  ring

theorem triangle_fourier (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1) (i j k : ℕ) :
    (evaluate K (.triangle (P i) (P j) (P k)) : ℂ) =
      trace (dualStep ψ i * dualStep ψ j * dualStep ψ k) / (Fintype.card T : ℂ) := by
  rw [evaluate, value, pairing, normTrace, sandwich, Complex.ofReal_div, Complex.ofReal_natCast]
  congr 1
  change Complex.ofRealHom (trace _) = _
  rw [AddMonoidHom.map_trace]
  simp only [Matrix.map_mul, ← wave_back ψ hq hψ, dualStep, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (back ψ)]
  simp only [Matrix.mul_assoc]

theorem four_fourier (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1) (i j k l : ℕ) :
    (evaluate K (.four (P i) (P j) (P k) (P l)) : ℂ) =
      trace (dualStep ψ i * dualStep ψ j * dualStep ψ k * dualStep ψ l) /
        (Fintype.card T : ℂ) := by
  rw [evaluate, value, pairing, normTrace, sandwich, sandwich, Complex.ofReal_div,
    Complex.ofReal_natCast]
  congr 1
  change Complex.ofRealHom (trace _) = _
  rw [AddMonoidHom.map_trace]
  simp only [Matrix.map_mul, ← wave_back ψ hq hψ, dualStep, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (back ψ)]
  simp only [Matrix.mul_assoc]

end Fourier


end Paley.FreeProb.Row12TriangleAndFourCyclePush
