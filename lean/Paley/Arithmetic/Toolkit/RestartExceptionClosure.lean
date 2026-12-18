/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.RankOneClassification
import all Paley.Arithmetic.Toolkit.RankOneClassification
import all Paley.Arithmetic.Toolkit.MovingBettiControl
import all Paley.Arithmetic.Toolkit.MovingAutomatonClosure
import all Paley.Arithmetic.Toolkit.MultiStepDilatedChains
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.Toolkit.MixedOneUMellinOrdinary
import all Paley.Arithmetic.Toolkit.TwoUOrdinaryAndMixed
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Arithmetic.Toolkit.OrdinaryChains
import all Paley.Arithmetic.Toolkit.SheafPairingAndChains
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceSealingComplete
import all Paley.Arithmetic.NecklaceMiddleConvStep
import all Paley.Arithmetic.FourierGeometricIrred
import all Paley.Arithmetic.MellinModTwoEuler

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

/-!
# Trace cancellation through repeated restarts

The old exception is existential. A good approximation does not exclude another
approximation that passes its collision test. In characteristic five all columns
can pass that test, even for a nonidentity permutation.

Instead we carry one moving mark. The Fourier transform either gives a partner
or has finite support. In the latter case the only possible large entry on the
torus lies at one or at the moving mark. This lets the iteration continue after
rank drops. A nonidentity closing permutation has at most two fixed points.

The signed estimates use the number of gaps. The open-path estimate uses word
complexity. The closure includes convolution blocks and iterated pair removals.
Admissibility alone does not force a nonidentity permutation.
-/

noncomputable section

namespace Paley.Arithmetic.AppendixAColumnL2

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField Matrix
open TameCurveBound LegendreSheaf LegendreSymPower QuadraticGauss QuadraticKummer
open AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2 AppendixATameFourier
open NecklaceMC NecklaceLocalFourier NecklaceSealing FourierGeom MellinModTwoEuler
open AppendixAMellinMulti AppendixAMellinStep AppendixAOrdinary
open Row5ExactFrozen Row5TwoUCollapse MellinOnlyPathClassification
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics Paley.FreeProb.Row5FromMellinOnlyOpenWord

variable {K : Type} [Field K]
local notation "E" => PadicAlgCl 2
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)
local notation "U" => confTorusOp K
local notation "L" n:max => galoisExtension K n
local notation "T" y:max => ({0, 1, (y : K)} : Finset K)
local notation "Act" => fun π ↦ Spectral.pgl2Act (Quartet.permPGL (K := K) π)

attribute [local instance] extensionFintype extensionDecidableEq

/-- The total action reads the rightmost gap first. -/
def restartPerm (gs : List (List DetLetter)) : Equiv.Perm (Fin 3) := (gs.map gapPerm).prod

section Punctual

variable [Finite K] [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {ψ : AddChar K E}
  {D P : LisseOnDenseOpen K 2} {S : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
  {G : WeilSheaf K 2 (affineLine K)} {r : ℕ}

private lemma punctual_formula
    (e : (AlgebraicGeometry.fourierTransform ψ).obj D.middleExtension ≅ toComplex.obj G)
    {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] (t : L n) :
    G.affineLineTraceFunction n t =
      FiniteField.fourierTransform ψ (D.directImage.affineLineTraceFunction n) t := by
  have h := (WeilComplex.traceFunction_congr e.symm n _).trans
    (WeilComplex.traceFunction_fourierTransform ψ D.middleExtension hn t)
  rw [KatzMC.affineLineTraceFunction_middleExtension, FiniteField.fourierTransform_neg,
    neg_neg] at h
  exact (WeilComplex.traceFunction_toComplex G n _).symm.trans h

private lemma punctual_twist (hp : D.IsFourierPartner ψ P)
    (e : (AlgebraicGeometry.fourierTransform ψ⁻¹).obj P.kummerTwist.middleExtension ≅
      toComplex.obj G) {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] [DecidableEq (L n)]
    (y : L n) :
    -G.affineLineTraceFunction n y =
      FiniteField.fourierTransform ψ⁻¹ (fun t ↦ (quadraticChar (L n) t : E) *
        FiniteField.fourierTransform ψ (D.directImage.affineLineTraceFunction n) t) y -
      FiniteField.fourierTransform ψ⁻¹ (KatzMC.boundaryCorrection P n) y := by
  rw [punctual_formula e hn]
  unfold FiniteField.fourierTransform
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← neg_mul, ← sub_mul]
  apply congrArg (· * _)
  have h := KatzMC.affineLineTraceFunction_kummerTwist_sub P hn t
  rw [KatzMC.affineLineTraceFunction_fourierPartner hp hn, mul_neg, sub_neg_eq_add] at h
  rw [← h, add_comm]
  simp only [FiniteField.fourierTransform, sub_add_cancel_left]

private lemma sparse_rank (hψ : ψ ≠ 1) (hG : G.support.Finite)
    (e : (AlgebraicGeometry.fourierTransform ψ⁻¹).obj D.middleExtension ≅ toComplex.obj G)
    (hr : Module.finrank E (D.directImage.stalk (affineLine.origin K)).carrier ≤ 1)
    {a b : K} (ha : rationalStalkRank G a ≠ 0) (hb : rationalStalkRank G b ≠ 0) :
    a = b := by
  classical
  let := Fintype.ofFinite K
  let pointOf (t : L 1) := finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv K _).symm t)
  let A := Finset.univ.filter fun t : L 1 ↦ pointOf t ∈ hG.toFinset
  have hc : A.card ≤ 1 := by
    refine (card_above (n := 1) hG.toFinset).trans (le_trans ?_
      ((punctual_rank G hG hψ e).trans_le hr))
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have : Nontrivial (G.stalk x).carrier := hG.mem_toFinset.mp hx
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos
  have hm (t : K) (ht : rationalStalkRank G t ≠ 0) : algebraMap K (L 1) t ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG.mem_toFinset.mpr ?_⟩
    rw [point_rank] at ht
    change Nontrivial (G.stalk (linePoint t)).carrier
    by_contra! h
    exact ht Module.finrank_zero_of_subsingleton
  exact (algebraMap K (L 1)).injective (Finset.card_le_one.mp hc _ (hm a ha) _ (hm b hb))

private lemma rank_zero_value {a : K} (ha : rationalStalkRank G a = 0) :
    G.affineLineTraceFunction 1 (algebraMap K (L 1) a) = 0 := by
  let := Fintype.ofFinite K
  rw [point_rank] at ha
  have : Subsingleton (G.stalk (finitePointOfFieldPoint
      ((AffineSpace.fieldPointsEquiv K (L 1)).symm (algebraMap K (L 1) a)))).carrier := by
    change Subsingleton (G.stalk (linePoint a)).carrier
    exact (Module.finrank_zero_iff (R := E)).mp ha
  rw [affineLineTraceFunction, traceFunction_eq_trace]
  apply LinearMap.trace_eq_zero_of_subsingleton

private lemma twist_rank (hψ : ψ ≠ 1) (hg : D.sheaf.IsGeometricallyIrreducible)
    (hp : D.IsFourierPartner ψ P) (hG : G.support.Finite)
    (e : (AlgebraicGeometry.fourierTransform ψ⁻¹).obj P.kummerTwist.middleExtension ≅
      toComplex.obj G) :
    Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin K)).carrier ≤ 1 := by
  have hu := isGeometricallyIrreducible_kummerTwist_sheaf
    (isGeometricallyIrreducible_fourierPartner hψ hg hp)
  have hi := isIrreducibleLisse_of_geometricallyIrreducible hu
  obtain ⟨x, -⟩ := P.kummerTwist.sheaf.exists_nontrivial_stalk_of_not_isZero hi.2.1
  refine (finrank_stalk_directImage_le P.kummerTwist x _).trans ?_
  obtain ⟨b, hb⟩ := P.kummerTwist.exists_hasLinearArtinSchreierConstituent_of_iso
    ψ⁻¹ (inv_ne_one.mpr hψ) hi.2.1 G hG e
  by_contra! hr
  exact isNonexceptional_of_geometricallyIrreducible_of_two_le_finrank
    (D := P.kummerTwist) hu hr ψ⁻¹ b hb

end Punctual

variable [Fintype K] [DecidableEq K]

section Boundary

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {ψ : AddChar K E}
  {D P : LisseOnDenseOpen K 2} {S : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
  {G : WeilSheaf K 2 (affineLine K)} {r : ℕ}

omit [DecidableEq K] in
private lemma open_rank (p : MovingProfile ι F r) {a : K} (ha : a ∉ S) :
    rationalStalkRank (puncturedDatum S F p.geom.1).directImage a = r := by
  let x := puncturedAffineLinePoint K S a ha
  rw [point_rank]
  have hx : (puncturedAffineLineIncl K S).base (finitePointOfFieldPoint x).val =
      (linePoint a).val := by
    rw [linePoint, ← fieldPointsEquiv_puncturedAffineLinePoint K S a ha,
      Equiv.symm_apply_apply]
    rfl
  obtain ⟨e⟩ := nonempty_equiv_stalk_directImage (puncturedAffineLineIncl K S) F
    (finitePointOfFieldPoint x) (linePoint a) hx
  exact e.toLinearEquiv.finrank_eq.trans (p.rank _)

omit [DecidableEq K] in
-- At two unmarked points the input stalks have equal ranks. Compare the two
-- convolution power sums at degree zero. Both origin corrections cancel.
private lemma punctual_same_rank (p : MovingProfile ι F r) (w : Restartable F)
    (hp : (puncturedDatum S F p.geom.1).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (e : (AlgebraicGeometry.fourierTransform ψ⁻¹).obj P.kummerTwist.middleExtension ≅
      toComplex.obj G) {a b : K} (ha : a ∉ S) (hb : b ∉ S) :
    rationalStalkRank G a = rationalStalkRank G b := by
  let H := (puncturedDatum S F p.geom.1).directImage
  obtain ⟨g, hg, eg⟩ := gauss_series ψ
  have eval (x : K) (hx : x ∉ S) :
      (P.kummerTwist.directImage.affineLineTraceFunction 0 0 -
        (rationalStalkRank G x : E)) =
        g 0 * ((compactlySupportedEulerChar H : E) - r) := by
    obtain ⟨v, hv, hv0, ev⟩ := conv_value (Paired.regular w |>.direct p.geom.1) x
      (geometric_series H) (rational_series H x) (fun _ hn ↦ affine_sum H hn)
      (fun _ _ ↦ rfl)
    have ht : Series ⊤ fun n ↦ P.kummerTwist.directImage.affineLineTraceFunction n 0 := by
      simpa only [map_zero] using rational_series P.kummerTwist.directImage 0
    have he := (ht.sub (rational_series G x)).eq_zero (mul_series hg hv) (by
      intro n hn
      have h := punctual_twist hp e hn (algebraMap K (L n) x)
      rw [fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out,
        gm_correction ho _ hn] at h
      rw [eg _ hn, ev _ hn]
      unfold conv signAt
      linear_combination h)
    rw [hv0, altTrace_zero, rational_zero, rational_zero, show rationalStalkRank H x = r from
      open_rank p hx] at he
    exact he
  exact Nat.cast_injective (R := E) (sub_right_inj.mp ((eval a ha).trans (eval b hb).symm))

private lemma power_series {f : ℕ → E} (h : Series ⊤ f) (k : ℕ) :
    Series ⊤ fun n ↦ f n ^ k := by
  induction k with
  | zero => simpa using (Series.term (R := ⊤) 1 (one_ne_zero' E) trivial)
  | succ k ih => simp_rw [pow_succ]; exact mul_series ih h

omit [DecidableEq K] in
private lemma forward_origin (hψ : ψ ≠ 1) (p : MovingProfile ι F 1)
    (hs : S.card < Fintype.card K) (hG : G.support.Finite)
    (e : (AlgebraicGeometry.fourierTransform ψ⁻¹).obj
      (puncturedDatum S F p.geom.1).middleExtension ≅ toComplex.obj G) :
    rationalStalkRank G 0 = 1 := by
  let A := puncturedDatum S F p.geom.1
  obtain ⟨z, hz⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  have hr := (finrank_stalk_directImage_le A ⟨z, hz⟩ (affineLine.origin K)).trans_eq
    (p.rank _)
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (hs.trans_eq Finset.card_univ.symm)
  have h (x : K) : rationalStalkRank A.directImage x = 1 := by
    let k := ringChar K
    have hh (t : K) := power_series (rational_series A.directImage t) k
    have he := (hh x).eq_zero (hh a) (by
      intro n hn
      obtain ⟨b, hb⟩ := trace_punctual_inverse G hG hψ e hr hn
      have hm (t : L n) : ψ.compTrace (L n) t ^ k = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, show (k : L n) = 0 by
          rw [show k = ringChar (L n) from Algebra.ringChar_eq _ _, ringChar.Nat.cast_ringChar],
          zero_mul, AddChar.map_zero_eq_one]
      rw [hb (algebraMap K (L n) x), hb (algebraMap K (L n) a),
        mul_pow, mul_pow, hm, hm])
    rw [rational_zero, rational_zero, show rationalStalkRank A.directImage a = 1 from
      open_rank p ha] at he
    rw [← Nat.cast_pow, ← Nat.cast_pow] at he
    exact Nat.pow_left_injective (char_ne_zero K) (Nat.cast_injective he)
  have he := compactlySupportedEulerChar_puncturedAffineLine F
  change _ = compactlySupportedEulerChar A.directImage -
    ∑ x ∈ S, (rationalStalkRank A.directImage x : ℤ) at he
  simp [h, p.euler] at he
  have hv := (rational_series G 0).eq_zero (geometric_series A.directImage) (by
    intro n hn
    rw [map_zero, punctual_formula e hn, affine_sum _ hn]
    simp [FiniteField.fourierTransform, A])
  rw [rational_zero, altTrace_zero, show compactlySupportedEulerChar A.directImage = 1 by
    omega, Int.cast_one] at hv
  exact_mod_cast hv

private def completeSum (D : LisseOnDenseOpen K 2) (x : K) : E :=
  ∑ t, lineValue D t * (quadraticChar K (x - t) : E)

omit [DecidableEq K] in
private lemma forward_constant (hψ : ψ ≠ 1) (p : MovingProfile ι F 1)
    (hs : S.card < Fintype.card K) (hG : G.support.Finite)
    (e : (AlgebraicGeometry.fourierTransform ψ⁻¹).obj
      (puncturedDatum S F p.geom.1).middleExtension ≅ toComplex.obj G)
    (x : K) : lineValue (puncturedDatum S F p.geom.1) x =
      lineValue (puncturedDatum S F p.geom.1) 0 := by
  let A := puncturedDatum S F p.geom.1
  obtain ⟨z, hz⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  have hr := (finrank_stalk_directImage_le A ⟨z, hz⟩ (affineLine.origin K)).trans_eq
    (p.rank _)
  have ho := forward_origin hψ p hs hG e
  have van (t : L 1) (ht : t ≠ 0) : G.affineLineTraceFunction 1 t = 0 := by
    obtain ⟨b, rfl⟩ := (degreeOneEquiv K).surjective t
    apply rank_zero_value (a := b)
    by_contra hn
    have := sparse_rank hψ hG e hr hn (by omega : rationalStalkRank G 0 ≠ 0)
    exact ht (by rw [this, map_zero])
  have eq (t : K) : (Fintype.card (L 1) : E) * lineValue A t =
      G.affineLineTraceFunction 1 0 := by
    rw [NecklaceMC.lineValue, ← punctual_inversion G hψ e 1 one_ne_zero,
      FiniteField.fourierTransform, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp
    intro b _ hb
    rw [van b hb, zero_mul]
  exact mul_left_cancel₀ (by positivity : (Fintype.card (L 1) : E) ≠ 0)
    ((eq x).trans (eq 0).symm)

private lemma inverse_bound (hψ : ψ ≠ 1) (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hp : D.IsFourierPartner ψ P)
    (e : (AlgebraicGeometry.fourierTransform ψ⁻¹).obj P.kummerTwist.middleExtension ≅
      toComplex.obj G) (hc : correctionRank P ≤ 1)
    {x : K} (hx : rationalStalkRank G x = 0) : ‖ι (completeSum D x)‖ ≤ 1 := by
  classical
  let := Fintype.ofEquiv K (degreeOneEquiv K).toEquiv
  have he := punctual_twist hp e one_ne_zero (algebraMap K (L 1) x)
  rw [rank_zero_value hx, neg_zero, fourier_one,
    fourier_one ψ⁻¹ (KatzMC.boundaryCorrection P 1)] at he
  simp_rw [NecklaceMC.quadraticChar_one, fourier_one ψ] at he
  rw [fourierTransform_mul_quadraticChar_fourierTransform Fact.out] at he
  have eq : quadGaussSum ψ⁻¹ * completeSum D x =
      FiniteField.fourierTransform ψ⁻¹ (correctionValue P) x := by
    refine (sub_eq_zero.mp he.symm).trans ?_
    rfl
  have h := norm_fourier_correction_le (mixed_fourierPartner hw hp).hasWeightsAtMost ψ⁻¹ x
  rw [← eq, map_mul, norm_mul, norm_quadGaussSum Fact.out (inv_ne_one.mpr hψ),
    mul_comm] at h
  exact ((mul_le_mul_iff_left₀ (by positivity : 0 < Real.sqrt q)).mp h).trans
    (by exact_mod_cast hc)

private lemma to_torus (hq : Fintype.card K % 4 = 1) (p : MovingProfile ι F 1)
    (hs : S.card = 3) (hz : 0 ∈ S) (x : Kˣ)
    (h : ‖ι (completeSum (maskedDatum S ∅ (Finset.empty_subset _) F p.geom.1) x)‖ ≤ 1) :
    |(U *ᵥ movingTrace ι F) x| ≤ 4 / Real.sqrt q := by
  let A := maskedDatum S ∅ (Finset.empty_subset _) F p.geom.1
  have hw : A.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ _ p.pure
  obtain ⟨z, hzm⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  have hb := boundary_sum_le (D := A) (S := S) (r := 1) hw (fun t _ ↦
    (finrank_stalk_directImage_le A ⟨z, hzm⟩ (linePoint t)).trans_eq
      ((finrank_stalk_maskTwistOnPunctured _ _ _ F _).trans (p.rank _))) (z := 1) (by simp) x
  have he : (ι (completeSum A x)).re = ∑ t, realKernel ι 1 A x t := by
    rw [completeSum, map_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [realKernel, one_mul, map_mul, map_intCast, mul_comm]
    simp
  have hh := (Complex.abs_re_le_norm _).trans h
  rw [he] at hh
  unfold A at hh hb
  rw [split_kernel_sum p.geom.1 (Finset.empty_subset _) ι 1 (x : K)] at hh
  simp only [mask, Finset.prod_empty, one_mul] at hh
  norm_num [hs] at hb
  change |∑ y : Kˣ, U x y * h_raw ι F y| ≤ _
  rw [sum_confTorusOp_h_raw hq hz, convOp, one_div, inv_mul_eq_div, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have triangle {a b : ℝ} (h₁ : |a + b| ≤ 1) (h₂ : |a| ≤ 3) : |b| ≤ 4 :=
    abs_le.mpr (by constructor <;> linarith [abs_le.mp h₁, abs_le.mp h₂])
  exact triangle hh hb

set_option maxHeartbeats 600000 in
-- The two branches compare the masked datum with its underlying punctured sheaf.
private lemma punctual_bound (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (p : MovingProfile ι F 1) (w : Restartable F) (hs : S.card = 3) (hz : 0 ∈ S)
    (h : PunctualTransform ψ (maskedDatum S ∅ (Finset.empty_subset _) F p.geom.1) ∨
      ∃ P : LisseOnDenseOpen K 2,
        (maskedDatum S ∅ (Finset.empty_subset _) F p.geom.1).IsFourierPartner ψ P ∧
        (gmOpen K : Set _) ⊆ Set.range P.j.base ∧ PunctualTransform ψ⁻¹ P.kummerTwist) :
    ∃ a ∈ S, ∀ x : Kˣ, (x : K) ≠ a → |(U *ᵥ movingTrace ι F) x| ≤ 4 / Real.sqrt q := by
  have hk : 5 ≤ Fintype.card K := by have := Fintype.one_lt_card (α := K); omega
  have m : ∅ ⊆ S := Finset.empty_subset _
  let H := maskTwistOnPunctured S _ m F
  have k : MovingProfile ι H 1 :=
    ⟨isGeometricallyIrreducible_maskTwistOnPunctured _ _ m p.geom,
      isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ m p.pure,
      fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ m F z).trans (p.rank z),
      ((Paired.regular w).masked m).2.trans p.euler⟩
  rcases h with ⟨G, hG, ⟨e⟩⟩ | ⟨P, hp, ho, G, hG, ⟨e⟩⟩
  · refine ⟨0, hz, fun x _ ↦ to_torus hq p hs hz x ?_⟩
    have he := forward_constant (inv_ne_one.mpr hψ) k (by omega) hG (by rw [inv_inv]; exact e)
    change ‖ι (completeSum (puncturedDatum S H k.geom.1) x)‖ ≤ 1
    have hsum : ∑ t : K, quadraticChar K ((x : K) - t) = 0 :=
      (Equiv.sum_comp (Equiv.subLeft (x : K)) (quadraticChar K)).trans
        (quadraticChar_sum_zero Fact.out)
    unfold completeSum
    simp only [he]
    rw [← Finset.mul_sum, ← Int.cast_sum, hsum]
    simp
  have hr := twist_rank (D := puncturedDatum S H k.geom.1) hψ k.geom hp hG e
  have hc : correctionRank P ≤ 1 := by rwa [correctionRank_eq_finrank_origin ho]
  have hsupp : ∃ a ∈ S, ∀ x, x ≠ a → rationalStalkRank G x = 0 := by
    by_cases hx : ∃ x, rationalStalkRank G x ≠ 0
    · obtain ⟨a, ha⟩ := hx
      have hu : ∀ x, x ≠ a → rationalStalkRank G x = 0 :=
        fun x hn ↦ Classical.byContradiction fun h ↦ hn (sparse_rank hψ hG e hr h ha)
      refine ⟨a, ?_, hu⟩
      by_contra hn
      have ht : (insert a S).card < (Finset.univ : Finset K).card := by
        rw [Finset.card_univ]; have := Finset.card_insert_le a S; omega
      obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
      simp only [Finset.mem_insert, not_or] at hb
      exact ha ((punctual_same_rank k (Paired.mask w _ m) hp ho e hn hb.2).trans (hu b hb.1))
    push Not at hx
    exact ⟨0, hz, fun x _ ↦ hx x⟩
  obtain ⟨a, ha, he⟩ := hsupp
  exact ⟨a, ha, fun x hx ↦ to_torus hq p hs hz x
    (inverse_bound (D := puncturedDatum S H k.geom.1) hψ k.pure hp e hc (he _ hx))⟩

-- Present the ordinary branch on the same open, even at rank one.
private lemma partner_or_support
    (hψ : ψ ≠ 1) (p : MovingProfile ι F r) (u : Paired F) (hs : S.card = 3) :
    (r = 1 ∧ (PunctualTransform ψ (puncturedDatum S F p.geom.1) ∨
      ∃ P : LisseOnDenseOpen K 2, (puncturedDatum S F p.geom.1).IsFourierPartner ψ P ∧
        (gmOpen K : Set _) ⊆ Set.range P.j.base ∧ PunctualTransform ψ⁻¹ P.kummerTwist)) ∨
    ∃ (P : LisseOnDenseOpen K 2) (G : WeilSheaf K 2 (puncturedAffineLine K S)) (hG : G.IsLisse)
      (t : ℕ), (puncturedDatum S F p.geom.1).IsFourierPartner ψ P ∧
      (gmOpen K : Set _) ⊆ Set.range P.j.base ∧
      P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S G hG) ∧
      t + correctionRank P ≤ 3 * r ∧ MovingProfile ι (movingOutput ι hψ G) t ∧
      Paired (movingOutput ι hψ G) := by
  let D := puncturedDatum S F p.geom.1
  obtain ⟨z, hz⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  let v := (⟨z, hz⟩ : (puncturedAffineLine K S).finitePoints)
  by_cases hr : 2 ≤ r
  · exact .inr (paired_partner hψ p u hr hs)
  have hk : r = 1 := by have := p.rank_pos; omega
  rcases exists_fourierPartner_or_punctual (D := D) hψ
      (isIrreducibleLisse_of_geometricallyIrreducible p.geom) with ⟨R, hp⟩ | he
  case inr => exact .inl ⟨hk, .inl he⟩
  obtain ⟨a, ha⟩ := (R.U ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨_, _, red, hred⟩ := u.direct p.geom.1
  obtain ⟨P, ho, ⟨e⟩⟩ := exists_presentation_of_full_rank R (gmOpen K) ⟨a, ha⟩
    (fun x hx ↦ full_of_flat hp (red.flat hψ _ hred) x hx _)
  have hq := change_partner hp e
  have hg := isGeometricallyIrreducible_kummerTwist_sheaf
    (isGeometricallyIrreducible_fourierPartner (D := D) hψ p.geom hq)
  rcases exists_fourierPartner_or_punctual (D := P.kummerTwist) (inv_ne_one.mpr hψ)
      (isIrreducibleLisse_of_geometricallyIrreducible hg) with ⟨W, hi⟩ | he
  case inr => exact .inl ⟨hk, .inr ⟨P, hq, ho, he⟩⟩
  right
  obtain ⟨G, hG, hI⟩ := exists_punctured_partner hi S
    (NecklaceSealingComplete.full_output hψ u.regular hq hi ho)
  let t := Module.finrank E (G.stalk v).carrier
  have hb (w : (puncturedAffineLine K S).finitePoints) :
      Module.finrank E (G.stalk w).carrier + correctionRank P =
        r + Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier := by
    rw [correctionRank_eq_finrank_origin ho, ← p.rank w]
    exact NecklaceSealing.rank_open u.regular hψ hq hI ho w
  have hm : KatzMC.IsMiddleConvolutionPartner ψ D (puncturedDatum S G hG) := ⟨P, hq, hI⟩
  refine ⟨P, G, hG, t, hq, ho, hI, ?_, ⟨(isGeometricallyIrreducible_middleConvolution
    (D := D) hψ p.geom hm).2, ?_, ?_, ?_⟩, ((u.middle hq ho hI).twist _).twist _⟩
  · have he := compactlySupportedEulerChar_puncturedAffineLine F
    change _ = compactlySupportedEulerChar D.directImage - _ at he
    rw [p.euler, hs, eulerChar_directImage_fourierPartner hq] at he
    have hn : 0 ≤ ∑ a ∈ S,
        (rationalStalkRank ((lowerStar (puncturedAffineLineIncl K S)).obj F) a : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    unfold t
    rw [hb]
    norm_num at he
    omega
  · have hw := normalized_pure (D := D) ι hψ p.geom p.pure hq hI
    have ht := hw.constantTwist (b := phaseUnit ι hψ) (c := 0) (by
      rw [norm_map_phaseUnit, Real.logb_one, mul_zero])
    rw [add_zero] at ht
    exact ht
  · intro w
    rw [movingOutput, finrank_stalk_constantTwist, finrank_stalk_constantTwist]
    exact Nat.add_right_cancel ((hb w).trans (hb v).symm)
  · exact (TameEulerChar.eulerChar_constantTwist (G.constantTwist (cyclotomicUnit K 2))
      (phaseUnit ι hψ)).trans ((TameEulerChar.eulerChar_constantTwist G _).trans
        (propagate_euler u.regular hψ hq hI ho v (by rw [p.rank, p.euler])))

omit [Fact (ringChar K ≠ 2)] in
private lemma one_mark {y : Kˣ} {v : Kˣ → ℝ} (hv : torusL2 v ≤ 1)
    (h : ∃ a ∈ T y, ∀ x : Kˣ, (x : K) ≠ a → |v x| ≤ 4 / Real.sqrt q) :
    ∃ (z : Kˣ) (s : ℝ), (z = 1 ∨ z = y) ∧ |s| ≤ 1 ∧
      torusL2 (s • prepCol 1 z - v) ≤ 4 / Real.sqrt N := by
  obtain ⟨a, ha, he⟩ := h
  have hz : ∃ z : Kˣ, (z = 1 ∨ z = y) ∧ ∀ x : Kˣ, x ≠ z → (x : K) ≠ a := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨1, .inl rfl, fun x _ ↦ x.ne_zero⟩
    · exact ⟨1, .inl rfl, fun _ h ↦ val_ne_one_of_ne_one h⟩
    exact ⟨y, .inr rfl, fun _ h ↦ mt Units.ext h⟩
  obtain ⟨z, hz, hx⟩ := hz
  have hm := point_diagonal (s := 0) z z (v := v) (ε := 1) (by simpa [torusL2_neg] using hv)
  refine ⟨z, v z / Real.sqrt N, hz, by simpa using hm, torusL2_le_of_abs_le ?_⟩
  intro x
  by_cases h : x = z
  · simpa [h, prepCol] using (by positivity : (0 : ℝ) ≤ 4 / Real.sqrt N)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, prepCol, Matrix.one_apply,
    ite_eq_right h, mul_zero, zero_sub, abs_neg]
  exact (he x (hx x h)).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    sqrt_card_units_le)

end Boundary

section Marked

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {ψ : AddChar K E}
  {n r : ℕ} {y z : Kˣ} {g : List DetLetter} {v f : Kˣ → ℝ}

/-- Keep the current moving mark, including on the branches that return a point.
A surviving point supported on the original punctures can only be at one. -/
inductive MarkedState (ι : E →+* ℂ) (n : ℕ) (y : Kˣ) : (Kˣ → ℝ) → Prop
  | small : MarkedState ι n y 0
  | point {z : Kˣ} (hz : z = 1 ∨ z = y) : MarkedState ι n y (prepCol 1 z)
  | line {z : Kˣ} (hz : z = 1 ∨ z = y) : MarkedState ι n y (transKummerVec K z)
  | sheaf {r : ℕ} {F : WeilSheaf K 2 (puncturedAffineLine K (T y))}
      (p : MovingProfile ι F r) (w : Restartable F) (hr : r ≤ 2 * 3 ^ n) :
      MarkedState ι n y (movingTrace ι F)

theorem MarkedState.forget (hy : y ≠ 1) (h : MarkedState ι n y f) :
    RestartState ι n f := by
  cases h with
  | small => exact .small
  | point => exact .point _
  | line => exact .line _
  | sheaf p w hr => exact .sheaf hy p w hr

private lemma rank_bound {F : WeilSheaf K 2 (puncturedAffineLine K (T y))}
    (p : MovingProfile ι F r) (x : Kˣ) : |movingTrace ι F x| ≤ r := by
  rw [movingTrace, h_raw]
  split
  · rw [one_mul]
    refine (Complex.abs_re_le_norm _).trans ?_
    simpa [p.rank] using norm_map_traceFunction_le p.pure.hasWeightsAtMost 1
      (puncturedAffineLinePoint K (T y) x ‹_›)
  simp

/-- One conference step on the marked line. The rank-one alternative is resolved
by testing the two Fourier transforms themselves. -/
theorem marked_conference (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (hy : y ≠ 1) {F : WeilSheaf K 2 (puncturedAffineLine K (T y))}
    (p : MovingProfile ι F r) (w : Restartable F) (hr : r ≤ 2 * 3 ^ n) :
    ∃ (v : Kˣ → ℝ) (s : ℝ), MarkedState ι (n + 1) y v ∧ |s| ≤ 1 ∧
      torusL2 (s • v - U *ᵥ movingTrace ι F) ≤ 40 * 3 ^ n / Real.sqrt N := by
  have hs := card_marks (not_mem_punctures_of_ne_one (val_ne_one_of_ne_one hy))
  have m : ∅ ⊆ T y := Finset.empty_subset _
  have k : MovingProfile ι (maskTwistOnPunctured _ _ m F) r :=
    ⟨isGeometricallyIrreducible_maskTwistOnPunctured _ _ m p.geom,
      isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ m p.pure,
      fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ m F z).trans (p.rank z),
      ((Paired.regular w).masked m).2.trans p.euler⟩
  rcases partner_or_support hψ k (Paired.mask w _ m) hs with ⟨rfl, h⟩ |
      ⟨P, G, hl, t, hp, ho, hi, ht, pg, wg⟩
  · have hv : torusL2 (U *ᵥ movingTrace ι F) ≤ 1 := by
      refine (torusL2_mulVec_le (matOpNormLe_confTorusOp hq) _).trans ?_
      rw [one_mul]
      exact torusL2_le_of_abs_le fun x ↦ by simpa using rank_bound p x
    obtain ⟨a, s, ha, hb, he⟩ := one_mark (y := y) hv
      (punctual_bound hq hψ p w hs (by simp) h)
    refine ⟨_, s, .point ha, hb, he.trans ?_⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 3 by norm_num)]
  let d : MovingStep ι hψ {1, (y : K)} r t ((3 * r + 1) / 2) :=
    ⟨F, p, P, G, hl, hp, ho, hi, by omega, by omega, pg⟩
  refine ⟨_, 1, .sheaf pg wg (by rw [pow_succ]; omega), abs_one.le, ?_⟩
  rw [one_smul]
  have h := d.error hq
  rw [show ({1, (y : K)} : Finset K).card = 2 by
    simp [(val_ne_one_of_ne_one hy).symm]] at h
  exact h.trans (mc_cost hr (by omega))

omit [Fact (ringChar K ≠ 2)] in
private lemma point_mark (hq : Fintype.card K % 4 = 1) (hg : IsMaskPermWord g)
    {b : Kˣ} (ha : Act (gapPerm g) (some (y : K)) = some (b : K)) (hz : z = 1 ∨ z = y) :
    ∃ (a : Kˣ) (s : ℝ), (a = 1 ∨ a = b) ∧ |s| ≤ 1 ∧
      evalOpenPath K hq (g.map .det) *ᵥ prepCol 1 z = s • prepCol 1 a := by
  obtain ⟨a, s, hs, he⟩ := point_transport hq hg z
  by_cases h : s = 0
  · exact ⟨1, 0, .inl rfl, by simp, by simp [he, h]⟩
  have hn : evalOpenPath K hq (g.map .det) a z ≠ 0 := by
    intro hh
    rw [← prep_mul, Matrix.mul_one] at he
    have e := congrFun he a
    simp [prepCol, hh, h, Real.sqrt_ne_zero'.mpr (by positivity : 0 < N)] at e
  have hp := (permSupported_evalOpenPath hq g hg).1 z a hn
  refine ⟨a, s, ?_, hs, he⟩
  rcases hz with rfl | rfl
  · have hm := (isMark_pgl2Act_iff (gapPerm g) (some ((1 : Kˣ) : K))).mpr ⟨2, rfl⟩
    rw [hp] at hm
    exact .inl (by_contra fun h ↦ not_isMark_some
      (not_mem_punctures_of_ne_one (val_ne_one_of_ne_one h)) hm)
  exact .inr (Units.ext (Option.some.inj (hp.symm.trans ha)))

/-- A moving mark survives each gap, including a rank drop. No line blocks a step. -/
theorem MarkedState.step (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (hy : y ≠ 1) (hg : IsMaskPermWord g) (h : MarkedState ι n y v) :
    ∃ (b : Kˣ) (w : Kˣ → ℝ) (s : ℝ), b ≠ 1 ∧
      Act (gapPerm g) (some (y : K)) = some (b : K) ∧
      MarkedState ι (n + 1) b w ∧ |s| ≤ 1 ∧
      torusL2 (s • w - U *ᵥ (evalOpenPath K hq (g.map .det) *ᵥ v)) ≤
        40 * 3 ^ n / Real.sqrt N := by
  have ha := not_mem_punctures_of_ne_one (val_ne_one_of_ne_one hy)
  obtain ⟨b, hb, he⟩ := exists_pgl2Act_some (gapPerm g) ha
  have hb' : torusUnit hb ≠ 1 := fun e ↦ ne_one_of_not_mem_punctures hb (congrArg Units.val e)
  have hc : 7 / Real.sqrt N ≤ 40 * 3 ^ n / Real.sqrt N := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 3 by norm_num)]
  cases h with
  | small =>
    refine ⟨_, _, 0, hb', he, .small, by simp, ?_⟩
    simpa [torusL2, torusL2Sq] using (by positivity : (0 : ℝ) ≤ 40 * 3 ^ n / Real.sqrt N)
  | point hz =>
    obtain ⟨a, s, hr, hs, ht⟩ := point_mark (b := torusUnit hb) hq hg he hz
    refine ⟨_, _, s, hb', he, .line hr, hs, ?_⟩
    rw [ht, mulVec_smul, ← prep_mul, Matrix.mul_one]
    exact (cost_scale hs (torusL2_transKummerVec_sub_le hq a)).trans
      (inv_card_bound.trans ((by gcongr; norm_num : 1 / Real.sqrt N ≤ 7 / Real.sqrt N).trans hc))
  | @line z hz =>
    obtain ⟨a, d, c, eq⟩ : ∃ a d c, transKummerVec K z = quadraticVec y a d c := by
      rcases hz with rfl | rfl
      · exact ⟨false, true, false, by
          ext x
          simp [quadraticVec, transKummerVec, maskVal, Basic.quadraticChar_sub_comm hq 1 (x : K)]⟩
      exact ⟨false, false, true, by ext; simp [quadraticVec, maskVal]⟩
    obtain ⟨z, s, f, hz, hm, hs, hv, ht⟩ := quadratic_restart ι hq hg hy a d c
    rw [eq]
    refine ⟨z, f, s, hz, hm, ?_, hs.le, ht.trans hc⟩
    cases hv with
    | small => exact .small
    | point h => exact .point h
    | higher p w => exact .sheaf p w (le_mul_of_one_le_right (by decide) (one_le_pow₀ (by decide)))
  | sheaf p w hr =>
    obtain ⟨t, H, ht, hm, hp, hw, eq⟩ := gap_data hq ha p w hg
    have h : torusUnit ht ≠ 1 := fun e ↦ ne_one_of_not_mem_punctures ht (congrArg Units.val e)
    obtain ⟨f, s, hf, hs, hk⟩ := marked_conference hq hψ h hp hw hr
    refine ⟨_, f, s, h, hm, hf, hs, ?_⟩
    rw [← eq]
    exact hk

/-- A restart approximation that retains the output mark. -/
def MarkedApprox (ι : E →+* ℂ) (n : ℕ) (y : Kˣ) (v : Kˣ → ℝ) : Prop :=
  ∃ (f : Kˣ → ℝ) (s : ℝ), MarkedState ι n y f ∧ |s| ≤ 1 ∧
    torusL2 (s • f - v) ≤ restartCost K n

theorem MarkedApprox.forget (hy : y ≠ 1) (h : MarkedApprox ι n y v) :
    RestartApprox ι n v := by
  obtain ⟨f, s, p, hs, he⟩ := h
  exact ⟨f, s, p.forget hy, hs, he⟩

variable {gs : List (List DetLetter)}

/-- Arbitrarily many gaps from any marked input. The same cost works through
all rank drops, whether or not the line was identified as quadratic. -/
theorem MarkedApprox.chain (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (hy : y ≠ 1) (hg : ∀ g ∈ gs, IsMaskPermWord g) (h : MarkedApprox ι n y v) :
    ∃ b : Kˣ, b ≠ 1 ∧ Act (restartPerm gs) (some (y : K)) = some (b : K) ∧
      MarkedApprox ι (n + gs.length) b (evalOpenPath K hq (chainPath gs) *ᵥ v) := by
  induction gs with
  | nil =>
    refine ⟨y, hy, ?_, ?_⟩
    · simp [restartPerm, pgl2Act_permPGL_one]
    simpa [chainPath, evalOpenPath] using h
  | cons g gs ih =>
    obtain ⟨z, hz, eq, f, s, p, hs, he⟩ :=
      ih fun a ha ↦ hg a (List.mem_cons_of_mem _ ha)
    obtain ⟨b, w, c, hb, hc, hw, hd, hk⟩ := p.step hq hψ hz (hg g List.mem_cons_self)
    rw [List.length_cons, ← Nat.add_assoc, evalOpenPath_chainPath_cons]
    refine ⟨b, hb, ?_, w, s * c, hw, ?_, ?_⟩
    · dsimp only at eq ⊢
      rw [show restartPerm (g :: gs) = gapPerm g * restartPerm gs by simp [restartPerm],
        pgl2Act_permPGL_mul, eq]
      exact hc
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans hs
    rw [mul_smul, ← next_cost]
    exact step_cost hq g hs he hk

/-- The signed initial kernel of the restart estimate now always reaches the end. -/
theorem multi_restart_complete (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (hψ : ψ ≠ 1) (hy : y ≠ 1) (hg : ∀ g ∈ gs, IsMaskPermWord g) :
    ∃ b : Kˣ, b ≠ 1 ∧ Act (restartPerm gs) (some (y : K)) = some (b : K) ∧
      MarkedApprox ι gs.length b (evalOpenPath K hq (chainPath gs) *ᵥ
        prepCol (U * maskMat K true false * U) y) := by
  have h : MarkedApprox ι 0 y (prepCol (U * maskMat K true false * U) y) := by
    refine ⟨_, 1, .sheaf (marked_profile ι y hy) (paired_seed ι y) (by simp), abs_one.le, ?_⟩
    rw [one_smul]
    refine (markedColumn_error ι hq y).trans (le_trans ?_ base_cost)
    have h := inv_card_bound (K := K)
    simp only [div_eq_mul_inv] at h ⊢
    linarith [inv_nonneg.mpr (Real.sqrt_nonneg N)]
  simpa only [zero_add] using h.chain hq hψ hy hg

/-- Start instead at a point. This removes the restriction on the last two steps. -/
theorem marked_column (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (hψ : ψ ≠ 1) (hy : y ≠ 1) (hg : ∀ g ∈ gs, IsMaskPermWord g) :
    ∃ b : Kˣ, b ≠ 1 ∧ Act (restartPerm gs) (some (y : K)) = some (b : K) ∧
      MarkedApprox ι gs.length b (prepCol (evalOpenPath K hq (chainPath gs)) y) := by
  have h : MarkedApprox ι 0 y (prepCol 1 y) := by
    refine ⟨_, 1, .point (.inr rfl), abs_one.le, ?_⟩
    simpa [torusL2, torusL2Sq] using (by unfold restartCost; positivity : 0 ≤ restartCost K 0)
  simpa only [zero_add, ← prep_mul, Matrix.mul_one] using h.chain hq hψ hy hg

/-- The full Mellin block and arbitrary further letters act on the approximation
with their operator norms. The same scalar works simultaneously at all outputs. -/
theorem MarkedApprox.mellin (hq : Fintype.card K % 4 = 1) (h : MarkedApprox ι n y v)
    (a b : ℕ) (w : OpenPath) :
    ∃ (f : Kˣ → ℝ) (s : ℝ), MarkedState ι n y f ∧ |s| ≤ 1 ∧
      torusL2 (evalOpenPath K hq w *ᵥ (mellinOp K hq a b *ᵥ (s • f)) -
        evalOpenPath K hq w *ᵥ (mellinOp K hq a b *ᵥ v)) ≤
        openPathNormBound (w ++ [.mellin a b]) * restartCost K n := by
  obtain ⟨f, s, p, hs, he⟩ := h
  refine ⟨f, s, p, hs, ?_⟩
  have ht := torusL2_evalOpenPath_sub_le hq (w ++ [.mellin a b]) (s • f) v
  rw [evalOpenPath_append, evalOpenPath, evalOpenPath, Matrix.mul_one,
    ← mulVec_mulVec, ← mulVec_mulVec] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left he (openPathNormBound_nonneg _))

omit [Fact (ringChar K ≠ 2)] in
private lemma entry_near (hq : Fintype.card K % 4 = 1) {A : Matrix Kˣ Kˣ ℝ} {s : ℝ}
    (he : torusL2 (s • f - prepCol A y) ≤ restartCost K n)
    (hs : |s| ≤ 1) (x : Kˣ) (hf : |f x| ≤ 2 * 3 ^ n) :
    |A x y| ≤ 33 * 3 ^ n / Real.sqrt q := by
  have hd := point_diagonal (s := 0) x x (v := s • f - prepCol A y) (ε := restartCost K n)
    (by rwa [zero_smul, zero_sub, torusL2_neg])
  have hp : Real.sqrt N ≠ 0 := by positivity
  simp only [ite_true, zero_sub, abs_neg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, prepCol,
    sub_div, mul_div_cancel_left₀ _ hp] at hd
  have hz : |s * f x / Real.sqrt N| ≤ 2 * 3 ^ n / Real.sqrt N := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) hs).trans hf) (by positivity)
  have hh := mul_le_mul_of_nonneg_left (two_div_sqrt_card_units_le hq)
    (by positivity : 0 ≤ 11 * (3 : ℝ) ^ n)
  unfold restartCost at hd
  simp only [div_eq_mul_inv] at hd hz hh ⊢
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hd, abs_le.mp hz])

/-- Outside the puncture and the moving point, all entries are small. -/
theorem MarkedApprox.entry (hq : Fintype.card K % 4 = 1) {A : Matrix Kˣ Kˣ ℝ}
    (p : MarkedApprox ι n z (prepCol A y)) {x : Kˣ} (hx : x ≠ 1) (hz : x ≠ z) :
    |A x y| ≤ 33 * 3 ^ n / Real.sqrt q := by
  obtain ⟨f, s, h, hs, he⟩ := p
  refine entry_near hq he hs x ?_
  cases h with
  | small => simp only [Pi.zero_apply, abs_zero]; positivity
  | @point a ha =>
    have hn : x ≠ a := fun e ↦ ha.elim (fun h ↦ hx (e.trans h)) (fun h ↦ hz (e.trans h))
    simp only [prepCol, Matrix.one_apply, ite_eq_right hn, mul_zero, abs_zero]
    positivity
  | line =>
    exact (abs_quadraticChar_le_one _).trans (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ (by norm_num)))
  | sheaf p _ hr => exact (rank_bound p x).trans (by exact_mod_cast hr)

/-- A terminal sheaf gives the entry estimate even at a fixed point. -/
theorem sheaf_entry (hq : Fintype.card K % 4 = 1) {A : Matrix Kˣ Kˣ ℝ}
    {F : WeilSheaf K 2 (puncturedAffineLine K (T z))}
    (p : MovingProfile ι F r) (hr : r ≤ 2 * 3 ^ n) {s : ℝ} (hs : |s| ≤ 1)
    (he : torusL2 (s • movingTrace ι F - prepCol A y) ≤ restartCost K n) (x : Kˣ) :
    |A x y| ≤ 33 * 3 ^ n / Real.sqrt q :=
  entry_near hq he hs x ((rank_bound p x).trans (by exact_mod_cast hr))

end Marked

section Trace

variable {π : Equiv.Perm (Fin 3)} {w : OpenPath} {gs : List (List DetLetter)}
  {n : ℕ} {A : Matrix Kˣ Kˣ ℝ}

/-- These are geometric fixed points. They need not be actual large entries. -/
def fixedColumns (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (π : Equiv.Perm (Fin 3)) : Finset Kˣ :=
  Finset.univ.filter fun x : Kˣ ↦
    Spectral.pgl2Act (Quartet.permPGL π) (some (x : K)) = some (x : K)

theorem fixedColumns_card (hp : π ≠ 1) : (fixedColumns K π).card ≤ 2 := by
  have h := sum_permTorusMat_diag_le (K := K) π hp
  simp_rw [permTorusMat_apply] at h
  rw [Finset.sum_boole] at h
  exact_mod_cast h

theorem fixedColumns_identity : fixedColumns K 1 = Finset.univ := by
  ext
  simp [fixedColumns, pgl2Act_permPGL_one]

/-- The identity is the unique product with more than two fixed columns. -/
theorem fixedColumns_iff (hq : Fintype.card K % 4 = 1) :
    2 < (fixedColumns K π).card ↔ π = 1 := by
  refine ⟨fun h ↦ by_contra fun hn ↦ h.not_ge (fixedColumns_card hn), ?_⟩
  rintro rfl
  rw [fixedColumns_identity, Finset.card_univ, Fintype.card_units]
  have := Fintype.one_lt_card (α := K)
  omega

/-- One additional column pays for the puncture. -/
theorem marked_fraction (hp : π ≠ 1) :
    ((insert (1 : Kˣ) (fixedColumns K π)).card : ℝ) / N ≤ 3 / N := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (Finset.card_insert_le 1 (fixedColumns K π)).trans
    (Nat.add_le_add_right (fixedColumns_card hp) 1)

private lemma trace_from_entries (hq : Fintype.card K % 4 = 1)
    (hw : IsOrdinaryGap w) (hn : Quartet.matOpNormLe A 1)
    (bad : Finset Kˣ) (hbad : bad.card ≤ 3)
    (h : ∀ y ∉ bad, ∀ x : Kˣ, evalOpenPath K hq w y x ≠ 0 →
      |A x y| ≤ 33 * 3 ^ n / Real.sqrt q) :
    |(evalOpenPath K hq w * A).trace / N| ≤
      36 * 3 ^ n * openPathNormBound w / Real.sqrt q := by
  let C := 33 * 3 ^ n / Real.sqrt q
  let B := openPathNormBound w
  have hb : 0 ≤ B := openPathNormBound_nonneg _
  have hc : 0 ≤ C := by unfold C; positivity
  have hm := Quartet.matOpNormLe_mul (matOpNormLe_evalOpenPath_uncond hq w) hn
  rw [mul_one] at hm
  rw [abs_div, Nat.abs_cast, Matrix.trace]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  calc
    _ ≤ (∑ y : Kˣ, ((if y ∈ bad then B else 0) + B * C)) / N := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity)
      intro y _
      rw [diag_apply]
      split
      · exact (abs_diag_le_of_matOpNormLe hm y).trans (le_add_of_nonneg_right (by positivity))
      next hy =>
        rw [zero_add, Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (AppendixAOrdinary.row hq _ hw y) hc)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [abs_mul]
        by_cases hx : evalOpenPath K hq w y x = 0
        · simp [hx]
        exact mul_le_mul_of_nonneg_left (h y hy x hx) (abs_nonneg _)
    _ = bad.card * B / N + B * C := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
        add_div, mul_div_cancel_left₀ _ (by positivity : N ≠ 0)]
    _ ≤ 3 * 3 ^ n * B / Real.sqrt q + B * C := by
      have hk : (bad.card : ℝ) ≤ 3 * (3 : ℝ) ^ n :=
        (show (bad.card : ℝ) ≤ 3 by exact_mod_cast hbad).trans
          (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))
      exact add_le_add_left (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hk hb) (by positivity) (sqrt_card_le_card_units hq)) _
    _ = _ := by unfold B C; ring

private lemma trace_marked [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
    (hq : Fintype.card K % 4 = 1) (hw : IsOrdinaryGap w)
    (hn : Quartet.matOpNormLe A 1) (hp : netPerm w * π ≠ 1)
    (h : ∀ y : Kˣ, y ≠ 1 → ∃ z : Kˣ, z ≠ 1 ∧
      Act π (some (y : K)) = some (z : K) ∧ MarkedApprox ι n z (prepCol A y)) :
    |(evalOpenPath K hq w * A).trace / N| ≤
      36 * 3 ^ n * openPathNormBound w / Real.sqrt q := by
  refine trace_from_entries hq hw hn (insert 1 (fixedColumns K (netPerm w * π)))
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (fixedColumns_card hp) 1)) ?_
  intro y hy x hx
  have hy' : y ≠ 1 := fun e ↦ hy (Finset.mem_insert.mpr (.inl e))
  obtain ⟨z, _, he, hz⟩ := h y hy'
  have hs := AppendixAOrdinary.support hq w hw y x hx
  apply hz.entry hq
  · rintro rfl
    have hm := (isMark_pgl2Act_iff (netPerm w) (some ((1 : Kˣ) : K))).mpr ⟨2, rfl⟩
    rw [hs] at hm
    exact not_isMark_some (not_mem_punctures_of_ne_one (val_ne_one_of_ne_one hy')) hm
  rintro rfl
  apply hy
  refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
  dsimp only at he ⊢
  rw [pgl2Act_permPGL_mul, he, hs]

/-- All signed chains with nonidentity action, in the original normalization. -/
theorem multi_restart_trace_nonidentity (hq : Fintype.card K % 4 = 1)
    (hg : ∀ g ∈ gs, IsMaskPermWord g) (hp : restartPerm gs ≠ 1) :
    |(U * (evalOpenPath K hq (chainPath gs) * (U * maskMat K true false * U))).trace / N| ≤
      108 * 3 ^ gs.length / Real.sqrt q := by
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  have hn := Quartet.matOpNormLe_mul (matOpNormLe_confTorusOp hq) (signed_norm hq gs)
  rw [one_mul] at hn
  have h := trace_marked (w := []) (π := restartPerm gs) (n := gs.length + 1)
    ι hq (by simp [IsOrdinaryGap]) hn (by simpa [netPerm] using hp)
  have h' := h fun y hy ↦ by
    obtain ⟨z, hz, he, hs⟩ := multi_restart_complete ι hq hψ hy hg
    obtain ⟨b, hb, hm, ha⟩ := hs.chain (gs := [[]]) hq hψ hz (by simp [IsMaskPermWord])
    simp only [restartPerm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      gapPerm, one_mul, pgl2Act_permPGL_one, Option.some.injEq] at hm
    refine ⟨b, hb, he.trans (congrArg some hm), ?_⟩
    rw [prep_mul, prep_mul]
    simpa only [chainPath, List.map_nil, List.nil_append, evalOpenPath, evalOpenLetter,
      evalDetLetter, Matrix.mul_one, List.length_cons, List.length_nil] using ha
  rw [evalOpenPath, Matrix.one_mul, pow_succ] at h'
  refine h'.trans_eq ?_
  simp only [openPathNormBound, List.map_nil, List.prod_nil]
  ring

/-- One arbitrary ordinary block and any number of conference steps. Masks
and permutations may occur anywhere inside each of the gaps. -/
theorem abs_trace_marked_gap (hq : Fintype.card K % 4 = 1)
    (hw : IsOrdinaryGap w) (hg : ∀ g ∈ gs, IsMaskPermWord g)
    (hp : netPerm w * restartPerm gs ≠ 1) :
    |openPathNormTrace K hq (w ++ chainPath gs)| ≤
      36 * 3 ^ gs.length * openPathNormBound w / Real.sqrt q := by
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  have hn := matOpNormLe_evalOpenPath_uncond hq (chainPath gs)
  rw [normBound_chainPath] at hn
  rw [openPathNormTrace, evalOpenPath_append]
  exact trace_marked ι hq hw hn hp fun _ hy ↦ marked_column ι hq hψ hy hg

/-- A terminal sheaf suffices with no restriction on the net permutation.
The condition concerns only the end, with no rank tests on proper suffixes. -/
theorem trace_sheaf_end [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
    (hq : Fintype.card K % 4 = 1) (hw : IsOrdinaryGap w)
    (hn : Quartet.matOpNormLe A 1)
    (h : ∀ y : Kˣ, y ≠ 1 → ∃ (z : Kˣ) (r : ℕ) (s : ℝ)
      (F : WeilSheaf K 2 (puncturedAffineLine K (T z))),
      MovingProfile ι F r ∧ r ≤ 2 * 3 ^ n ∧ |s| ≤ 1 ∧
      torusL2 (s • movingTrace ι F - prepCol A y) ≤ restartCost K n) :
    |(evalOpenPath K hq w * A).trace / N| ≤
      36 * 3 ^ n * openPathNormBound w / Real.sqrt q := by
  refine trace_from_entries hq hw hn {1} (by simp) ?_
  intro y hy x _
  obtain ⟨_, _, _, _, p, hr, hs, he⟩ := h y (by simpa using hy)
  exact sheaf_entry hq p hr hs he x

/-- For the original signed test, rank at least two is needed only at the
last pairing. Earlier drops and the net permutation are unrestricted. -/
theorem multi_restart_trace_high [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
    (hq : Fintype.card K % 4 = 1)
    (h : ∀ y : Kˣ, y ≠ 1 → ∃ (z : Kˣ) (r : ℕ) (s : ℝ)
      (F : WeilSheaf K 2 (puncturedAffineLine K (T z))), z ≠ 1 ∧
      MovingProfile ι F r ∧ MovingExpansion F ∧ 2 ≤ r ∧ r ≤ 2 * 3 ^ gs.length ∧ |s| ≤ 1 ∧
      torusL2 (s • movingTrace ι F - evalOpenPath K hq (chainPath gs) *ᵥ
        prepCol (U * maskMat K true false * U) y) ≤ restartCost K gs.length) :
    |(U * (evalOpenPath K hq (chainPath gs) * (U * maskMat K true false * U))).trace / N| ≤
      61 * 3 ^ gs.length / Real.sqrt q := by
  have ht := abs_product_trace_le (matOpNormLe_confTorusOp hq) (signed_norm hq gs)
    {1} (C := 2 * restartCost K gs.length) (by unfold restartCost; positivity)
  refine (ht ?_).trans ?_
  · intro y hy
    obtain ⟨z, r, s, F, hz, p, u, hr, hd, hs, he⟩ := h y (by simpa using hy)
    rw [prep_mul, two_mul]
    have hw : torusL2 (prepCol Uᵀ y) ≤ 1 := by
      rw [confTorusOp_transpose hq]
      exact torusL2_prepCol_le (matOpNormLe_confTorusOp hq) y
    apply pair_near hw hs he
    rw [confTorusOp_transpose hq, show prepCol U y =
      Real.sqrt (N / q) • transKummerVec K y from funext (prepCol_confTorusOp hq y),
      npair_comm, pair_scale, npair_comm (movingTrace ι F), abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) scale_le).trans
      ((restart_high_pair hq hz p u hr hd y).trans (final_cost hq))
  rw [Finset.card_singleton, Nat.cast_one, one_mul, one_mul]
  have h₁ := div_le_div₀ (by positivity : (0 : ℝ) ≤ 3 ^ gs.length)
    (one_le_pow₀ (n := gs.length) (by norm_num : (1 : ℝ) ≤ 3))
    (by positivity) (sqrt_card_le_card_units hq)
  have h₂ := mul_le_mul_of_nonneg_left (two_div_sqrt_card_units_le hq)
    (by positivity : 0 ≤ 20 * (3 : ℝ) ^ gs.length)
  unfold restartCost
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith

end Trace

section OldException

private lemma nearer_sign (v w : Kˣ → ℝ) (hv : torusL2 v ≤ 1) (hw : torusL2 w ≤ 1) :
    ∃ c : ℝ, |c| = 1 ∧ torusL2Sq (c • w - v) ≤ 2 := by
  have sq (f : Kˣ → ℝ) (hf : torusL2 f ≤ 1) : torusL2Sq f ≤ 1 := by
    rw [torusL2, Real.sqrt_le_iff] at hf
    simpa using hf.2
  have he : torusL2Sq (w - v) + torusL2Sq (-w - v) = 2 * (torusL2Sq w + torusL2Sq v) := by
    simp only [torusL2Sq, Pi.sub_apply, Pi.neg_apply, ← mul_add, ← Finset.sum_add_distrib]
    rw [mul_left_comm]
    apply congrArg (N⁻¹ * ·)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  by_cases h : torusL2Sq (w - v) ≤ 2
  · exact ⟨1, abs_one, by simpa using h⟩
  exact ⟨-1, by simp, by rw [neg_smul, one_smul]; linarith [sq v hv, sq w hw]⟩

/-- The old collision test can fire everywhere. The allowed error then covers
the nearer of the two signed point columns for every contraction. -/
theorem pointCollision_of_cost (hq : Fintype.card K % 4 = 1) {n : ℕ}
    (hlo : 2 ≤ (2 * restartCost K n) ^ 2) (hhi : restartCost K n < 1)
    {v : Kˣ → ℝ} (hv : torusL2 v ≤ 1) (x : Kˣ) : PointCollision x n v := by
  have hu : torusL2 (U *ᵥ v) ≤ 1 :=
    (torusL2_mulVec_le (matOpNormLe_confTorusOp hq) v).trans (by simpa using hv)
  obtain ⟨c, hc, he⟩ := nearer_sign _ _ hu (torusL2_prepCol_le Quartet.matOpNormLe_one x)
  exact ⟨c, hhi.trans_eq hc.symm, hc.le,
    Real.sqrt_le_iff.mpr ⟨by unfold restartCost; positivity, he.trans hlo⟩⟩

/-- In this range the old point test accepts every column for every chain.
The bound comes from choosing the closer of the two unit signs. -/
theorem restartException_full (ι : E →+* ℂ) [Fact (ringChar K ≠ 2)]
    (hq : Fintype.card K % 4 = 1) (gs : List (List DetLetter))
    (h₁ : (25 * (3 : ℝ) ^ gs.length) ^ 2 ≤ q)
    (h₂ : q ≤ (27 * (3 : ℝ) ^ gs.length) ^ 2) :
    {y : Kˣ | RestartException ι hq gs y} = Set.univ := by
  have e := card_units_real hq
  have ht : 1 ≤ ((3 : ℝ) ^ gs.length) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hl : 2 ≤ (2 * restartCost K gs.length) ^ 2 := by
    rw [restartCost, ← mul_div_assoc, div_pow, Real.sq_sqrt (by positivity),
      le_div_iff₀ (by positivity : 0 < N), e]
    nlinarith
  have hu : restartCost K gs.length < 1 := by
    rw [restartCost, div_lt_iff₀ (by positivity), one_mul]
    have := Real.sq_sqrt (by positivity : 0 ≤ N)
    nlinarith [Real.sqrt_nonneg N]
  refine Set.eq_univ_of_forall fun y ↦ Or.inr (Or.inr ?_)
  apply pointCollision_of_cost hq hl hu
  rw [← prep_mul]
  exact torusL2_prepCol_le (signed_norm hq gs) y

-- Increasing the extension parameter by two and the length by three
-- multiplies the ratio by 25/27. This hits the interval [25,27].
private lemma choose_depth (m : ℕ) :
    ∃ n k : ℕ, m < n ∧ m < k ∧ 25 * (3 : ℝ) ^ n ≤ 5 ^ k ∧
      (5 : ℝ) ^ k ≤ 27 * 3 ^ n := by
  have h : 1 ≤ (5 : ℝ) ^ (m + 3) / (25 * 3 ^ (m + 1)) := by
    rw [le_div_iff₀ (by positivity), pow_add (5 : ℝ) m, pow_succ (3 : ℝ) m]
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 5) m,
      show (0 : ℝ) ≤ 5 ^ m by positivity]
  obtain ⟨j, h₁, h₂⟩ := exists_nat_pow_near h (by norm_num : 1 < (27 : ℝ) / 25)
  refine ⟨m + 1 + 3 * j, m + 3 + 2 * j, by omega, by omega, ?_⟩
  rw [pow_succ ((27 : ℝ) / 25), div_pow] at h₂
  rw [div_pow] at h₁
  field_simp at h₁ h₂
  rw [pow_add (3 : ℝ) (m + 1), pow_add (5 : ℝ) (m + 3), pow_mul, pow_mul]
  norm_num
  constructor <;> linarith

/-- Nonidentity with every old exception present at arbitrarily large depths
and field sizes, even within the characteristic range of Appendix C. -/
theorem nonidentity_full_example (m : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Fact (ringChar K ≠ 2)) (hq : Fintype.card K % 4 = 1)
      (gs : List (List DetLetter)), m < gs.length ∧ ringChar K = 5 ∧
      m < Fintype.card K ∧ (∀ g ∈ gs, IsMaskPermWord g) ∧ restartPerm gs ≠ 1 ∧
      ∀ ι : E →+* ℂ, {y : Kˣ | RestartException ι hq gs y} = Set.univ := by
  classical
  obtain ⟨n, k, hn, hk, h₁, h₂⟩ := choose_depth m
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let K := GaloisField 5 (2 * k)
  let : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = 5 ^ (2 * k) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 _ (by omega)]
  have hq : Fintype.card K % 4 = 1 := by rw [hc, Nat.pow_mod]; norm_num
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  let gs : List (List DetLetter) := [.perm permRr] :: List.replicate (n - 1) []
  have hl : gs.length = n := by simp only [gs, List.length_cons, List.length_replicate]; omega
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hq, gs, hl.symm ▸ hn,
    ringChar.eq K 5, ?_, ?_, ?_, ?_⟩
  · rw [hc]
    exact lt_trans (by omega : m < 2 * k) (Nat.lt_pow_self (by decide : 1 < 5))
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · simp [IsMaskPermWord]
    obtain rfl := (List.mem_replicate.mp h).2
    simp [IsMaskPermWord]
  · simp only [gs, restartPerm, List.map_cons, List.map_replicate, gapPerm,
      List.prod_cons, List.prod_replicate, one_pow, mul_one]
    exact fun h ↦ (by decide : permRr 2 ≠ 2) (congrArg (fun π : Equiv.Perm (Fin 3) ↦ π 2) h)
  intro ι
  apply restartException_full ι hq gs <;>
    rw [hl, hc, Nat.cast_pow, Nat.cast_ofNat, mul_comm 2, pow_mul] <;> gcongr

end OldException

section Dilation

open Row5OddInversionCovarianceClosure

variable {v w : OpenPath}
local notation "B" => openPathNormBound

/-- Cancel the two parities of a block of Mellin, conference, inversion and first-mask
letters. The inverse correction goes on the other side of the trace. -/
def correction (v : OpenPath) : List DetLetter :=
  [.perm (if parity invBit v then permRj else 1), .mask (parity charBit v) false]

private lemma correction_inv (hq : Fintype.card K % 4 = 1) (v : OpenPath) :
    evalOpenPath K hq ((correction v).map .det) *
      evalOpenPath K hq ((correction v).reverse.map .det) = 1 := by
  have hd (b : Bool) : maskMat K b false * maskMat K b false = 1 := by
    cases b
    · rw [Paley.FreeProb.Row5RuleAndCenterClosing.maskMat_false_false, Matrix.one_mul]
    exact maskMat_d0_mul_self
  have hj : permTorusMat K permRj * permTorusMat K permRj = 1 := by
    have e (x y : Kˣ) := permRj_mul_apply (1 : Matrix Kˣ Kˣ ℝ) x y
    rw [Matrix.mul_one] at e
    ext x y
    rw [permRj_mul_apply, e, inv_inv]
  simp only [correction, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter,
    evalDetLetter, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (maskMat K _ false),
    hd, Matrix.one_mul]
  split
  · exact hj
  rw [permTorusMat_one_eq, Matrix.one_mul]

private lemma correction_cov (hq : Fintype.card K % 4 = 1) (v : OpenPath) :
    Cov (parity invBit v) (parity charBit v)
      (evalOpenPath K hq ((correction v).reverse.map .det)) := by
  have h : ∀ s ∈ (correction v).reverse.map OpenLetter.det, IsOddInvDilationLetter s := by
    simp [correction, IsOddInvDilationLetter]
    cases parity invBit v <;> simp
  have hc := cov_path hq h
  unfold correction at hc ⊢
  generalize parity invBit v = i, parity charBit v = b at hc ⊢
  cases i <;> cases b <;> exact hc

/-- The entire corrected block is one convolution, with no error or loss of norm. -/
theorem corrected_convolution (hq : Fintype.card K % 4 = 1)
    (hv : ∀ l ∈ v, IsOddInvDilationLetter l) :
    ∃ f : Kˣ → ℝ, Quartet.matOpNormLe (convMat f) (B v) ∧
      evalOpenPath K hq v = evalOpenPath K hq ((correction v).map .det) * convMat f := by
  let A := evalOpenPath K hq ((correction v).reverse.map .det) * evalOpenPath K hq v
  have hc : Cov false false A := by
    simpa only [Bool.xor_self] using (correction_cov hq v).mul (cov_path hq hv)
  let f := fun t ↦ A 1 t
  have he : A = convMat f := by
    ext x y
    simpa [convMat_apply, f, Row5OddInversionCovarianceClosure.scale,
      Row5OddInversionCovarianceClosure.twist, mul_left_comm] using hc 1 (y * x⁻¹) x
  refine ⟨f, ?_, ?_⟩
  · rw [← he]
    have hn := matOpNormLe_evalOpenPath_uncond hq ((correction v).reverse.map .det)
    rw [openPathNormBound_map_det] at hn
    simpa only [one_mul] using
      Quartet.matOpNormLe_mul hn (matOpNormLe_evalOpenPath_uncond hq v)
  rw [← he]
  unfold A
  rw [← Matrix.mul_assoc, correction_inv hq, Matrix.one_mul]

/-- Terminal tests for the other block after the two parity corrections. -/
def ConvolutionGap (w : OpenPath) : Prop :=
  MixedGap w ∨ (∃ c, OneUMixedGap c w) ∨ (IsOrdinaryGap w ∧ netPerm w ≠ 1)

theorem abs_trace_convolution_gap (hq : Fintype.card K % 4 = 1)
    (hv : ∀ l ∈ v, IsOddInvDilationLetter l)
    (hw : ConvolutionGap (w ++ (correction v).map .det)) :
    |openPathNormTrace K hq (v ++ w)| ≤ 6 * B (v ++ w) / Real.sqrt q := by
  obtain ⟨f, hn, he⟩ := corrected_convolution hq hv
  rw [openPathNormTrace, evalOpenPath_append, he, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, ← evalOpenPath_append, bound_append]
  have e : B (w ++ (correction v).map .det) = B w := by
    rw [bound_append, openPathNormBound_map_det, mul_one]
  rw [← e]
  have aux (a : OpenPath) : 3 * (B v * B a) / Real.sqrt q ≤ 6 * (B v * B a) / Real.sqrt q := by
    have := openPathNormBound_nonneg v
    have := openPathNormBound_nonneg a
    gcongr
    norm_num
  rcases hw with h | ⟨_, h⟩ | ⟨h, hp⟩
  · obtain ⟨hg, ht⟩ := mixedGap_bound hq h
    exact (AppendixAOrdinary.mixed hq hg ht hn).trans (aux _)
  · exact AppendixAOrdinary.conv_bound hq h hn
  have ht := (abs_openPathNormTrace_ordinary_maskPerm_netPerm_ne_one_le hq h hp).trans
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (openPathNormBound_nonneg _))
      (by positivity) (sqrt_card_le_card_units hq))
  exact (AppendixAOrdinary.mixed hq h ht hn).trans (aux _)

/-- Any number of unpaired conference and Mellin letters, in any order with
first masks and inversions. The ordinary side permits all masks and permutations. -/
theorem abs_trace_mixed_dilation (hq : Fintype.card K % 4 = 1)
    (hv : ∀ l ∈ v, IsOddInvDilationLetter l) (hw : MixedGap w) :
    |openPathNormTrace K hq (v ++ w)| ≤ 6 * B (v ++ w) / Real.sqrt q :=
  abs_trace_convolution_gap hq hv
    (.inl (extendMixed hw (by simp [correction, IsMaskPermWord])))

end Dilation

section Closure

local notation "u" => OpenLetter.det DetLetter.confStep
local notation "B" => openPathNormBound
local notation "len" => wordComplexity

variable {w : OpenPath} {gs : List (List DetLetter)}

private lemma chain_length (gs : List (List DetLetter)) :
    gs.length ≤ len (chainPath gs) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.length_cons, chainPath, wordComplexity_cons, OpenLetter.complexity,
      wordComplexity_append]
    omega

omit [DecidableEq K] in
private lemma chain_cost (w : OpenPath) (gs : List (List DetLetter)) :
    36 * 3 ^ gs.length * B w / Real.sqrt q ≤
      36 * 3 ^ len (w ++ chainPath gs) / Real.sqrt q := by
  rw [wordComplexity_append, add_comm, pow_add, ← mul_assoc]
  have hb := openPathNormBound_le_two_pow_complexity w
  have hl := chain_length gs
  gcongr
  · exact openPathNormBound_nonneg _
  · norm_num
  · exact hb.trans (by gcongr; norm_num)

theorem abs_trace_marked_gap_exp (hq : Fintype.card K % 4 = 1)
    (hw : IsOrdinaryGap w) (hg : ∀ g ∈ gs, IsMaskPermWord g)
    (hp : netPerm w * restartPerm gs ≠ 1) :
    |openPathNormTrace K hq (w ++ chainPath gs)| ≤
      36 * 3 ^ len (w ++ chainPath gs) / Real.sqrt q := by
  exact (abs_trace_marked_gap hq hw hg hp).trans (chain_cost _ _)

/-- A certificate at the last step, allowing even identity action.
No rank or Fourier condition is imposed on the intermediate states. -/
def SheafEnd (gs : List (List DetLetter)) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] [Fact (ringChar k ≠ 2)]
    (hq : Fintype.card k % 4 = 1),
    ∃ ι : E →+* ℂ, ∀ y : kˣ, y ≠ 1 → ∃ (z : kˣ) (r : ℕ) (s : ℝ)
      (F : WeilSheaf k 2 (puncturedAffineLine k {0, 1, (z : k)})),
      MovingProfile ι F r ∧ r ≤ 2 * 3 ^ gs.length ∧ |s| ≤ 1 ∧
      torusL2 (s • movingTrace ι F - prepCol (evalOpenPath k hq (chainPath gs)) y) ≤
        restartCost k gs.length

theorem SheafEnd.trace (hq : Fintype.card K % 4 = 1) (hw : IsOrdinaryGap w)
    (h : SheafEnd gs) :
    |openPathNormTrace K hq (w ++ chainPath gs)| ≤
      36 * 3 ^ len (w ++ chainPath gs) / Real.sqrt q := by
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι, hp⟩ := h K hq
  have hn := matOpNormLe_evalOpenPath_uncond hq (chainPath gs)
  rw [normBound_chainPath] at hn
  rw [openPathNormTrace, evalOpenPath_append]
  exact (trace_sheaf_end ι hq hw hn hp).trans (chain_cost _ _)

-- Absorb the polynomial costs of the existing reductions without enlarging the base.
private lemma absorb_cost (k : ℕ) :
    ((k : ℝ) ^ 2 + 1) * 2 ^ k ≤ 10 * 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 5
    · interval_cases k <;> norm_num
    rw [Nat.cast_succ, pow_succ (2 : ℝ), pow_succ (3 : ℝ)]
    have h : (((k : ℝ) + 1) ^ 2 + 1) * 2 ≤ ((k : ℝ) ^ 2 + 1) * 3 := by
      have : 5 ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_not_gt hk
      nlinarith
    linarith [mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 2 ^ k by positivity)]

private lemma poly_cost (w : OpenPath) :
    ((len w : ℝ) ^ 2 + 1) * B w ≤ 10 * 3 ^ len w :=
  (mul_le_mul_of_nonneg_left (openPathNormBound_le_two_pow_complexity w)
    (by positivity)).trans (absorb_cost _)

/-- The cost limit per gap covers every concatenation of the six transported
permutations and exact sliding gaps. Rotations are allowed at every stage. -/
inductive RestartClosed : OpenPath → Prop
  | marked {a : OpenPath} {gs : List (List DetLetter)}
      (ha : IsOrdinaryGap a) (hg : ∀ g ∈ gs, IsMaskPermWord g)
      (hp : netPerm a * restartPerm gs ≠ 1) : RestartClosed (a ++ chainPath gs)
  | sheaf {a : OpenPath} {gs : List (List DetLetter)}
      (ha : IsOrdinaryGap a) (h : SheafEnd gs) : RestartClosed (a ++ chainPath gs)
  | shorten {w v : OpenPath} (s : MixedReduction w v) (hl : len v < len w)
      (h : RestartClosed v) : RestartClosed w
  | convolution {v w : OpenPath}
      (hv : ∀ l ∈ v, Row5OddInversionCovarianceClosure.IsOddInvDilationLetter l)
      (hw : ConvolutionGap (w ++ (correction v).map .det)) : RestartClosed (v ++ w)
  | mixed {w : OpenPath} (h : ClosedMixedPath w) : RestartClosed w
  | ordinary {w : OpenPath} (h : IsClosedOrdinaryPath w) : RestartClosed w
  | reflected {w : OpenPath} (h : ReflectedWord w) : RestartClosed w
  | axis {w : OpenPath} (h : FirstAxis w) : RestartClosed w
  | rotate {a b : OpenPath} (h : RestartClosed (b ++ a)) : RestartClosed (a ++ b)
  | drop {n : ℕ} {g h : OpenPath} (a b : OpenPath)
      (s : TransportedGap n g h) (hn : n ≤ 40 * len g)
      (hw : RestartClosed (a ++ h ++ b)) : RestartClosed (a ++ [u] ++ g ++ [u] ++ b)

private lemma terminal_cost (hq : Fintype.card K % 4 = 1)
    (h : |openPathNormTrace K hq w| ≤
      (374 * (len w : ℝ) ^ 2 + 6) * B w / Real.sqrt q) :
    |openPathNormTrace K hq w| ≤ 10000 * 3 ^ len w / Real.sqrt q := by
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hc : 374 * (len w : ℝ) ^ 2 + 6 ≤ 400 * ((len w : ℝ) ^ 2 + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (len w)]
  refine (mul_le_mul_of_nonneg_right hc (openPathNormBound_nonneg _)).trans ?_
  linarith [poly_cost w, show (0 : ℝ) ≤ 3 ^ len w by positivity]

private lemma removal_cost (hq : Fintype.card K % 4 = 1)
    {n : ℕ} {a b g h : OpenPath} (s : TransportedGap n g h) (hn : n ≤ 40 * len g)
    (ih : |openPathNormTrace K hq (a ++ h ++ b)| ≤
      10000 * 3 ^ len (a ++ h ++ b) / Real.sqrt q) :
    let x := a ++ [u] ++ g ++ [u] ++ b
    |openPathNormTrace K hq x| ≤ 10000 * 3 ^ len x / Real.sqrt q := by
  intro x
  let y := a ++ h ++ b
  have he : len x = len y + 2 := by
    simp only [x, y, wordComplexity_append, wordComplexity_cons, wordComplexity_nil,
      OpenLetter.complexity, s.cost.2]
    omega
  have hl : 0 ≤ B x := openPathNormBound_nonneg x
  have hd := (s.remove hq a b).trans (div_le_div_of_nonneg_left
    (mul_nonneg (by positivity) hl) (by positivity) (sqrt_card_le_card_units hq))
  have ht := abs_add_le (openPathNormTrace K hq x - openPathNormTrace K hq y)
    (openPathNormTrace K hq y)
  rw [sub_add_cancel] at ht
  refine ht.trans ((add_le_add hd ih).trans ?_)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hn' : (n : ℝ) ≤ 40 * (len x : ℝ) := by
    exact_mod_cast hn.trans (Nat.mul_le_mul_left _ (by
      simp only [x, wordComplexity_append]; omega))
  have hc : (n : ℝ) + 2 ≤ 100 * ((len x : ℝ) ^ 2 + 1) := by
    nlinarith [sq_nonneg ((len x : ℝ) - 1)]
  have hk : (n + 2 : ℝ) * B x ≤ 1000 * 3 ^ len x := by
    refine (mul_le_mul_of_nonneg_right hc hl).trans ?_
    linarith [poly_cost x]
  change (n + 2 : ℝ) * B x + 10000 * 3 ^ len y ≤ 10000 * 3 ^ len x
  rw [he, pow_add] at hk ⊢
  linarith [show (0 : ℝ) ≤ 3 ^ len y by positivity]

private lemma shorten_cost (hq : Fintype.card K % 4 = 1) {v : OpenPath}
    (s : MixedReduction w v) (hl : len v < len w)
    (ih : |openPathNormTrace K hq v| ≤ 10000 * 3 ^ len v / Real.sqrt q) :
    |openPathNormTrace K hq w| ≤ 10000 * 3 ^ len w / Real.sqrt q := by
  have hb := openPathNormBound_nonneg w
  have ht := abs_add_le (openPathNormTrace K hq w - openPathNormTrace K hq v)
    (openPathNormTrace K hq v)
  rw [sub_add_cancel] at ht
  have hd := s.abs_trace_sub_le hq
  rw [← card_units_real hq] at hd
  have he := hd.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (sqrt_card_le_card_units hq))
  refine ht.trans ((add_le_add he ih).trans ?_)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hr : (3 : ℝ) ^ (len v + 1) ≤ 3 ^ len w := by
    exact pow_le_pow_right₀ (by norm_num) hl
  rw [pow_succ] at hr
  linarith [poly_cost w, show (0 : ℝ) ≤ 3 ^ len v by positivity]

/-- No exceptional-column term, including all intermediate pair removals. -/
theorem RestartClosed.trace (hq : Fintype.card K % 4 = 1) (h : RestartClosed w) :
    |openPathNormTrace K hq w| ≤ 10000 * 3 ^ len w / Real.sqrt q := by
  induction h with
  | marked ha hg hp =>
    refine (abs_trace_marked_gap_exp hq ha hg hp).trans ?_
    gcongr
    norm_num
  | sheaf ha h =>
    refine (h.trace hq ha).trans ?_
    gcongr
    norm_num
  | shorten s hl _ ih => exact shorten_cost hq s hl ih
  | @convolution v w hv hw =>
    apply terminal_cost
    refine (abs_trace_convolution_gap hq hv hw).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (openPathNormBound_nonneg _)
    nlinarith [sq_nonneg (len (v ++ w) : ℝ)]
  | mixed h => exact terminal_cost hq (abs_openPathNormTrace_closedMixed_le hq h)
  | @ordinary w h =>
    apply terminal_cost
    refine (abs_openPathNormTrace_closedOrdinary_le hq h).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (openPathNormBound_nonneg w)
    nlinarith [sq_nonneg (len w : ℝ)]
  | @reflected w h =>
    apply terminal_cost
    have hb := openPathNormBound_nonneg w
    refine (abs_reflected_le hq h).trans ?_
    have he := mul_le_mul_of_nonneg_left (two_div_sqrt_card_units_le hq) hb
    rw [← mul_div_assoc, ← mul_div_assoc] at he
    refine le_trans (div_le_div_of_nonneg_right (by linarith : B w ≤ B w * 2)
      (by positivity)) (he.trans ?_)
    rw [mul_comm (B w)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (len w : ℝ)]) hb) (by positivity)
  | axis h =>
    rcases h with rfl | rfl
    · rw [openPathNormTrace_mellin_one_zero hq, abs_zero]; positivity
    rw [openPathNormTrace_mellin_zero_one hq, abs_zero]; positivity
  | rotate _ ih =>
    rw [openPathNormTrace_append_comm, wordComplexity_append_comm]
    exact ih
  | drop _ _ s hn _ ih => exact removal_cost hq s hn ih

theorem RestartClosed.dilation {v : OpenPath}
    (hv : ∀ l ∈ v, Row5OddInversionCovarianceClosure.IsOddInvDilationLetter l)
    (hw : MixedGap w) : RestartClosed (v ++ w) :=
  .convolution hv (.inl (extendMixed hw (by simp [correction, IsMaskPermWord])))

theorem openWordCancellationOn_restartClosed : OpenWordCancellationOn RestartClosed :=
  ⟨10000, 3, by norm_num, by norm_num, fun _ h _ _ _ _ hq _ ↦ h.trace hq⟩

/-- Restrict any residual, including the mixed paths, to the unclosed words. -/
theorem restart_reduction (P : OpenPath → Prop) :
    OpenWordCancellationOn P ↔ OpenWordCancellationOn (fun w ↦ P w ∧ ¬ RestartClosed w) := by
  refine ⟨fun h ↦ h.mono fun _ hw ↦ hw.1, fun h ↦ ?_⟩
  exact (openWordCancellationOn_or openWordCancellationOn_restartClosed h).mono
    fun w hw ↦ (em (RestartClosed w)).imp_right fun hn ↦ ⟨hw, hn⟩

/-- Only admissible paths outside the closure still need to be estimated. -/
theorem restart_residual_iff :
    Paley.FreeProb.Rows6To23.OpenWordCancellationStmt ↔
      OpenWordCancellationOn (fun w ↦ AdmissibleOpenPath w ∧ ¬ RestartClosed w) :=
  openWordCancellationStmt_iff.trans (restart_reduction _)

end Closure

section Nest

local notation "u" => OpenLetter.det DetLetter.confStep

/-- Nest conference pairs around a positive Mellin letter. Each layer may
use a different word of permutations with their transported masks. -/
inductive MellinNest : OpenPath → Prop
  | core {a b : ℕ} (h : 0 < a + b) : MellinNest [.mellin a b]
  | wrap {n : ℕ} {g : List DetLetter} {w : OpenPath} (hg : IsMaskPermWord g)
      (s : TransportedGap n (g.map .det) (g.map .det))
      (hn : n ≤ 40 * wordComplexity (g.map .det)) (h : MellinNest w) :
      MellinNest ([u] ++ g.map .det ++ w ++ [u])

variable {w : OpenPath}

theorem MellinNest.wrap_perm (h : MellinNest w) (π : Equiv.Perm (Fin 3)) :
    ∃ a b, MellinNest ([u, .det (.mask a b), .det (.perm π)] ++ w ++ [u]) := by
  obtain ⟨a, b, n, hn, hs⟩ := transported_mask π
  exact ⟨a, b, .wrap (g := [.mask a b, .perm π]) (by simp [IsMaskPermWord])
    hs (hn.trans (by change 40 ≤ 40 * 2; decide)) h⟩

private lemma MellinNest.spelling (h : MellinNest w) :
    ∃ (g k : List DetLetter) (a b : ℕ), 0 < a + b ∧
      w = g.map .det ++ [.mellin a b] ++ k.map .det := by
  induction h with
  | core h => exact ⟨[], [], _, _, h, rfl⟩
  | @wrap n g w _ _ _ _ ih =>
    obtain ⟨i, j, a, b, ha, rfl⟩ := ih
    exact ⟨.confStep :: (g ++ i), j ++ [.confStep], a, b, ha, by simp [List.append_assoc]⟩

/-- Remove the innermost pair first. At each step the Mellin indices swap.
The remaining mask and permutation word can be slid through the next pair. -/
theorem MellinNest.peel (h : MellinNest w) :
    ∃ (g : List DetLetter) (n a b : ℕ), IsMaskPermWord g ∧
      TransportedGap n (g.map .det) (g.map .det) ∧ n ≤ 40 * wordComplexity (g.map .det) ∧
      ∀ x y : OpenPath, RestartClosed (x ++ g.map .det ++ [.mellin a b] ++ y) →
        RestartClosed (x ++ w ++ y) := by
  induction h with
  | @core a b _ =>
    exact ⟨[], 0, a, b, by simp [IsMaskPermWord], .exactGap .nil, by simp,
      fun _ _ h ↦ by simpa using h⟩
  | @wrap n g w hg hs hn _ ih =>
    obtain ⟨k, m, a, b, hk, ht, hm, he⟩ := ih
    have hp : TransportedGap (n + m) ((g ++ k).map .det) ((g ++ k).map .det) := by
      rw [List.map_append]
      exact hs.append ht
    have hl : n + m ≤ 40 * wordComplexity ((g ++ k).map .det) := by
      rw [List.map_append, wordComplexity_append]; omega
    refine ⟨g ++ k, n + m, b, a, fun z hz ↦ (List.mem_append.mp hz).elim (hg z) (hk z),
      hp, hl, ?_⟩
    intro x y hxy
    have s := hp.append (TransportedGap.exactGap (SlidingGap.mellin a b .nil))
    have hs' : n + m + 0 ≤ 40 * wordComplexity ((g ++ k).map .det ++ [.mellin a b]) := by
      rw [wordComplexity_append]; omega
    have hd := RestartClosed.drop x y s hs' (by simpa only [List.append_assoc] using hxy)
    have hv := he (x ++ [u] ++ g.map .det) ([u] ++ y) (by
      simpa only [List.map_append, List.append_assoc] using hd)
    simpa only [List.append_assoc] using hv

open Row5OddInversionCovarianceClosure

/-- Two arbitrary positive Mellin blocks and one ordinary letter. The first
gap may contain unpaired conference steps, inversions and first masks.
The other side allows arbitrarily many nested pairs with transported permutations. -/
theorem MellinNest.mixed_gap (h : MellinNest w) {a b d : ℕ} (hab : 0 < a + b) (hd : 2 ≤ d)
    {l : List DetLetter} (hl : ∀ i ∈ l, IsOddInvDilationLetter (.det i)) :
    AdmissibleOpenPath ([.mellin a b] ++ l.map .det ++ [.ordinary d] ++ w) ∧
      RestartClosed ([.mellin a b] ++ l.map .det ++ [.ordinary d] ++ w) := by
  constructor
  · obtain ⟨g, k, c, e, hc, rfl⟩ := h.spelling
    rw [← List.append_assoc]
    apply admissibleOpenPath_append_det_right
    refine ⟨⟨.mellin a b, by simp, rfl⟩, ?_⟩
    simp [AdmissibleFrom, admissibleFrom_append_det, hd, hab, hc]
  obtain ⟨g, _, c, e, hg, _, _, he⟩ := h.peel
  let v := [OpenLetter.mellin a b] ++ l.map .det
  rw [← List.append_nil (v ++ [OpenLetter.ordinary d] ++ w)]
  apply he
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hm : MixedGap ([.ordinary (s + 1)] ++ g.map .det) :=
    .single (g := []) (by omega) (by simp [IsMaskPermWord]) hg
  have hv : ∀ i ∈ [.mellin c e] ++ v, IsOddInvDilationLetter i := by
    simpa [v, IsOddInvDilationLetter] using hl
  rw [List.append_nil]
  apply RestartClosed.rotate
  simpa only [List.append_assoc] using RestartClosed.dilation hv hm

theorem MellinNest.mixed (h : MellinNest w) {a b d : ℕ} (hab : 0 < a + b) (hd : 2 ≤ d) :
    AdmissibleOpenPath ([.mellin a b, .ordinary d] ++ w) ∧
      RestartClosed ([.mellin a b, .ordinary d] ++ w) :=
  h.mixed_gap hab hd (l := []) (by simp)

end Nest

section Spelling

private lemma net_det (k : List DetLetter) : netPerm (k.map .det) = gapPerm k := by
  induction k with
  | nil => rfl
  | cons b k ih =>
    cases b <;> simp_all only [netPerm, gapPerm, List.map_cons, List.prod_cons, one_mul]

theorem netPerm_chain (gs : List (List DetLetter)) :
    netPerm (chainPath gs) = restartPerm gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h := net_det g
    simp only [netPerm] at h ih
    simp only [chainPath, netPerm, List.map_cons, List.map_append, List.prod_cons,
      List.prod_append, one_mul, h, ih]
    simp [restartPerm]

/-- Split at every conference step. This also computes the closing permutation. -/
theorem split_restarts (l : List DetLetter) :
    ∃ (g : List DetLetter) (gs : List (List DetLetter)), IsMaskPermWord g ∧
      (∀ k ∈ gs, IsMaskPermWord k) ∧ l.map .det = g.map .det ++ chainPath gs ∧
      gapPerm l = netPerm (g.map .det) * restartPerm gs := by
  induction l with
  | nil => exact ⟨[], [], by simp [IsMaskPermWord], by simp, rfl, by simp [netPerm, gapPerm,
      restartPerm]⟩
  | cons a l ih =>
    obtain ⟨g, gs, h, hg, he, hp⟩ := ih
    cases a with
    | confStep =>
      refine ⟨[], g :: gs, by simp [IsMaskPermWord], ?_, by simp [chainPath, he], ?_⟩
      · exact List.forall_mem_cons.mpr ⟨h, hg⟩
      rw [gapPerm, hp, net_det, net_det]
      simp [restartPerm, gapPerm]
    | mask a b =>
      refine ⟨.mask a b :: g, gs, ?_, hg, by simp [he], ?_⟩
      · exact List.forall_mem_cons.mpr ⟨by simp, h⟩
      simp [gapPerm, hp, netPerm]
    | perm π =>
      refine ⟨.perm π :: g, gs, ?_, hg, by simp [he], ?_⟩
      · exact List.forall_mem_cons.mpr ⟨by simp, h⟩
      simp [gapPerm, hp, netPerm, mul_assoc]

/-- No restrictions on the number, ordering or labels of the deterministic steps. -/
theorem single_ordinary_restart (d : ℕ) (hd : 2 ≤ d) (l : List DetLetter)
    (hp : gapPerm l ≠ 1) :
    AdmissibleOpenPath ([.ordinary d] ++ l.map .det) ∧
      RestartClosed ([.ordinary d] ++ l.map .det) := by
  refine ⟨admissibleOpenPath_append_det_right
    ⟨⟨.ordinary d, by simp, rfl⟩, by simp [AdmissibleFrom, hd]⟩ _, ?_⟩
  obtain ⟨g, gs, h, hg, he, ht⟩ := split_restarts l
  rw [he, ← List.append_assoc]
  refine .marked ?_ hg ?_
  · exact gap_append (by simp [IsOrdinaryGap]) (gap_det h)
  rw [ht] at hp
  simpa [netPerm] using hp

end Spelling

section Return

/-- Spelling of the signed kernel, including the final diagonal test. -/
def signedPath (gs : List (List DetLetter)) : OpenPath :=
  [.det .confStep] ++ chainPath gs ++
    [.det .confStep, .det (.mask true false), .det .confStep]

theorem signedPath_spelling (gs : List (List DetLetter)) :
    ∃ l : List DetLetter, signedPath gs = l.map .det ∧ gapPerm l = restartPerm gs := by
  have h : ∃ k : List DetLetter, chainPath gs = k.map .det := by
    induction gs with
    | nil => exact ⟨[], rfl⟩
    | cons g gs ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨.confStep :: (g ++ k), by simp [chainPath, hk]⟩
  obtain ⟨k, hk⟩ := h
  let l : List DetLetter := .confStep :: (k ++ [.confStep, .mask true false, .confStep])
  have e : signedPath gs = l.map .det := by simp [l, signedPath, hk]
  refine ⟨l, e, ?_⟩
  rw [← net_det, ← e, ← netPerm_chain]
  simp [signedPath, netPerm]

theorem signedPath_no_insertion (gs : List (List DetLetter)) :
    ¬ HasOpenInsertion (signedPath gs) := by
  obtain ⟨l, he, _⟩ := signedPath_spelling gs
  rw [he]
  rintro ⟨a, ha, h⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  contradiction

/-- Add a valid ordinary insertion to the signed test, retaining all gaps. -/
theorem signedPath_ordinary (gs : List (List DetLetter)) (hp : restartPerm gs ≠ 1)
    {d : ℕ} (hd : 2 ≤ d) :
    AdmissibleOpenPath ([.ordinary d] ++ signedPath gs) ∧
      RestartClosed ([.ordinary d] ++ signedPath gs) := by
  obtain ⟨l, he, hl⟩ := signedPath_spelling gs
  rw [he]
  exact single_ordinary_restart d hd l (hl ▸ hp)

/-- The three-gap return, with both end factors included. -/
def returnDet : List DetLetter :=
  [.confStep, .confStep, .confStep, .mask true false, .confStep, .confStep,
    .mask true false, .confStep]

theorem closing_return_excluded :
    let gs : List (List DetLetter) := [[], [.mask true false], []]
    signedPath gs = returnDet.map .det ∧ restartPerm gs = 1 ∧
      ¬ AdmissibleOpenPath (signedPath gs) := by
  intro gs
  exact ⟨rfl, by simp [gs, restartPerm, gapPerm], fun h ↦ signedPath_no_insertion gs h.1⟩

theorem return_collapse : CollapseSteps 5 returnDet [] := by
  let d := DetLetter.mask true false
  let u := DetLetter.confStep
  exact .step' [] [u, d, u, u, d, u] (.base .conf) rfl rfl <|
    .step' [u, d] [d, u] (.base .conf) rfl rfl <|
    .step' [u] [u] (.base (.mask true false true false)) rfl rfl <|
    .step' [u] [u] .maskOne rfl rfl <|
    .step' [] [] (.base .conf) rfl rfl <| .refl' rfl

/-- Inserting the return anywhere costs at most fifteen puncture errors. -/
theorem return_context (hq : Fintype.card K % 4 = 1) (a b : OpenPath) :
    |openPathNormTrace K hq (a ++ returnDet.map .det ++ b) - openPathNormTrace K hq (a ++ b)| ≤
      15 * openPathNormBound a * openPathNormBound b / N := by
  have h := abs_openPathNormTrace_sub_le_of_collapseSteps hq return_collapse a b
  rw [← card_units_real hq] at h
  norm_num at h
  simpa only [List.append_assoc] using h

theorem return_trace (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq (returnDet.map .det) - 1| ≤ 15 / N := by
  simpa [openPathNormBound, openPathNormTrace_nil] using return_context hq [] []

/-- Admissibility does allow the identity action. An axis insertion changes the
trace from within 15/N of one to within 30/N of zero. -/
theorem return_with_mellin (hq : Fintype.card K % 4 = 1) :
    let w := returnDet.map .det ++ [OpenLetter.mellin 1 0]
    AdmissibleOpenPath w ∧ netPerm w = 1 ∧ |openPathNormTrace K hq w| ≤ 30 / N := by
  intro w
  refine ⟨admissibleOpenPath_append_det_left _
    ⟨⟨.mellin 1 0, by simp, rfl⟩, by simp [AdmissibleFrom]⟩, by simp [w, netPerm, returnDet], ?_⟩
  have h := return_context hq [] [.mellin 1 0]
  rw [List.nil_append, List.nil_append, openPathNormTrace_mellin_one_zero hq, sub_zero] at h
  norm_num [openPathNormBound, openLetterNormBound] at h
  exact h

/-- The three-gap return may be inserted in any closed word. -/
theorem RestartClosed.insert_return {a b : OpenPath} (h : RestartClosed (a ++ b)) :
    RestartClosed (a ++ returnDet.map .det ++ b) := by
  refine .shorten (.of_ordinary (.append (.append (.refl _)
    (.shorter return_collapse (by simp))) (.refl _))) ?_ (by simpa using h)
  simp only [wordComplexity_append, wordComplexity_map_det, List.length_nil]
  have : returnDet.length = 8 := rfl
  omega

/-- At fixed depth three the old exceptional fraction tends to one.
This follows by comparing the old upper bound with the actual return trace. -/
theorem return_exception_fraction [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
    (hq : Fintype.card K % 4 = 1) :
    let gs : List (List DetLetter) := [[], [.mask true false], []]
    1 - 15 / N - 2430 / Real.sqrt q ≤
      (Nat.card {y : Kˣ | RestartException ι hq gs y} : ℝ) / N := by
  intro gs
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  have hu := multi_restart_trace (gs := gs) ι hq hψ (by simp [gs, IsMaskPermWord])
  have hl := closing_return hq
  dsimp only at hu hl
  rw [show (90 : ℝ) * 3 ^ gs.length = 2430 by norm_num [gs]] at hu
  refine sub_le_iff_le_add.mpr (le_trans ?_ hu)
  exact le_trans (by linarith [(abs_le.mp hl).1]) (le_abs_self _)

/-- Both insertions are present, the return is internal, and the total
permutation is the identity. The same reduction works for all allowed degrees. -/
theorem return_mixed {a b d : ℕ} (hab : 0 < a + b) (hd : 2 ≤ d) :
    let w := [OpenLetter.mellin a b] ++ returnDet.map .det ++ [.ordinary d]
    AdmissibleOpenPath w ∧ netPerm w = 1 ∧ RestartClosed w := by
  intro w
  refine ⟨⟨⟨.mellin a b, by simp [w], rfl⟩, ?_⟩, by simp [w, netPerm, returnDet], ?_⟩
  · simp [w, AdmissibleFrom, admissibleFrom_append_det, hd, hab]
  apply RestartClosed.insert_return
  apply RestartClosed.dilation
  · simp [Row5OddInversionCovarianceClosure.IsOddInvDilationLetter]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  exact MixedGap.single (g := []) (h := []) (by omega) (by simp [IsMaskPermWord])
    (by simp [IsMaskPermWord])

end Return

end Paley.Arithmetic.AppendixAColumnL2
