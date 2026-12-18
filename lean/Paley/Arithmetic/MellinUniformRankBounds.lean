/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinCubicUnconditional
import all Paley.Arithmetic.MellinMixedMiddle
import WeilConjectures.DeligneLaumon.AffineLine.PunctualPart
import WeilConjectures.DeligneLaumon.Reduction.RelativeAffineLine

/-!
# Negative ranks in Mellin convolution

Parseval over all extensions controls the top direct image of a single step.
Purity makes an infinite support in degree two incompatible with that estimate.
The argument applies to each cohomology sheaf in a raw word.

For the full word, the Euler calculation relates the negative rank to the total
Betti number. The geometric reduction uses perversity and lisseness off one.
For the Chebyshev combination, the Katz inequalities give a rank bound, while
a separate trace formula compares that rank with positive spectral multiplicity.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry CategoryTheory Limits WeilSheaf
open scoped ProEtale

namespace Paley.Arithmetic.MellinMultConv

open FiniteField QuadraticKummer MellinSheaf LegendreSymPower MellinModTwoEuler NecklaceSealing

attribute [local instance] extensionFintype extensionDecidableEq
attribute [local instance 1100] CategoryTheory.instOverClass

local notation "pt" k:max => Spec (CommRingCat.of k)
local notation "E" => PadicAlgCl 2

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

local notation "q" => Fintype.card K
local notation "L" n:max => galoisExtension K n
local notation "G" => gmScheme K
local notation "π₀" => G ↘ pt K

/-! ## The upper cohomology sheaf of a convolution -/

private theorem torus_smooth (k : Type) [Field k] :
    SmoothOfRelativeDimension 1 (gmScheme k ↘ pt k) :=
  AffineSpace.smoothOfRelativeDimension_one_of_isOpenImmersion (gmOpen k).ι

attribute [local instance] torus_smooth

section Parseval

variable [DecidableEq K]

omit [Fact (ringChar K ≠ 2)] in
private lemma parseval [Fintype (MulChar K ℂ)] (f : Kˣ → ℂ) :
    ∑ η, ‖mellinTransform f η‖ ^ 2 =
      Fintype.card (MulChar K ℂ) * ∑ x, ‖f x‖ ^ 2 := by
  let g (x : Kˣ) := star (f x⁻¹)
  have hg (η : MulChar K ℂ) : mellinTransform g η = star (mellinTransform f η) := by
    rw [mellinTransform, mellinTransform, star_sum]
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x ↦ ?_
    rw [Equiv.inv_apply, star_mul, ← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply',
      Units.val_inv_eq_inv_val, inv_inv, mul_comm]
  have h := sum_mellinTransform (conv f g)
  simp_rw [mellinTransform_conv, hg, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h
  apply Complex.ofReal_injective
  simpa only [conv, g, one_mul, inv_inv, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
    using h

omit [Fact (ringChar K ≠ 2)] in
private lemma convolution_energy (f g : Kˣ → ℂ) (hf : ∀ η, ‖mellinTransform f η‖ ≤ 2) :
    ∑ x, ‖conv f g x‖ ^ 2 ≤ 4 * ∑ x, ‖g x‖ ^ 2 := by
  let := Fintype.ofFinite (MulChar K ℂ)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr
    (Fintype.card_pos (α := MulChar K ℂ)))
  rw [← parseval, mul_left_comm, ← parseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun η _ ↦ ?_
  rw [mellinTransform_conv, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) (hf η) 2).trans_eq (by norm_num)) (sq_nonneg _)

end Parseval

section Energy

omit [Fintype K]
variable [Finite K]

private theorem gm_dense (k : Type) [Field k] : IsDominant (gmOpen k).ι :=
  ⟨(gmOpen k).ι.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩

attribute [local instance] gm_dense

private lemma energy_bound (F : WeilSheaf K 2 G) {w : ℝ} (hw : F.HasWeightsAtMost ι w) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      F.traceEnergy ι n ≤ C * (Nat.card K : ℝ) ^ (n * (w + 1)) := by
  classical
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  obtain ⟨U, hd, hl⟩ := exists_dense_isLisse_upperStar F
  have : IsAffine G := (LisseOnDenseOpen.mk (gmOpen K).toScheme (gmOpen K).ι
    (adicConstant K 2 G) (isLisse_adicConstant K 2 G)).isAffine
  obtain ⟨N, hN⟩ := hl.exists_forall_finrank_stalk_le
  let s := (finite_setOf_notMem_of_dense (k₀ := K) U.isOpen hd).toFinset
  let r (x : (G).finitePoints) := Module.finrank E (F.stalk x).carrier
  let B := N + s.sup r + 1
  refine ⟨((1 : ℕ) : ℝ) * (B : ℝ) ^ 2, by unfold B; positivity,
    traceEnergy_le_of_hasWeightsAtMost ι F hw B ?_ 1 ?_⟩
  · intro x
    change r x ≤ B
    by_cases hx : x.val ∈ Set.range U.ι.base
    · obtain ⟨y, hy⟩ := hx
      have hy' : y ∈ U.toScheme.finitePoints :=
        Scheme.Hom.mem_finitePoints_of_isOpenImmersion U.ι (hy ▸ x.property)
      have h := hN ⟨y, hy'⟩
      rw [finrank_stalk_upperStar] at h
      change r (U.ι.mapFinitePoints ⟨y, hy'⟩) ≤ N at h
      rw [show U.ι.mapFinitePoints ⟨y, hy'⟩ = x from Subtype.ext hy] at h
      exact h.trans ((Nat.le_add_right _ _).trans (Nat.le_succ _))
    rw [Scheme.Opens.range_ι] at hx
    have hm : x ∈ s := Set.Finite.mem_toFinset _ |>.mpr hx
    exact (Finset.le_sup (f := r) hm).trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))
  intro n hn
  rw [Scheme.Hom.pointCount, Nat.card_congr (gmPointsEquiv K (L n)), one_mul,
    ← nat_card_galoisExtension K n hn]
  exact Nat.card_le_card_of_injective Units.val Units.val_injective

private lemma energy_eq (F : WeilSheaf K 2 G) (n : ℕ) :
    F.traceEnergy ι n = ∑ x : (L n)ˣ, ‖ι (F.traceFunction n (gmPoint K n x))‖ ^ 2 := by
  rw [WeilSheaf.traceEnergy, ← finsum_comp_equiv (gmPointsEquiv K (L n)).symm,
    finsum_eq_sum_of_fintype]
  rfl

private lemma finite_of_energy (F : WeilSheaf K 2 G) {w C : ℝ}
    (hw : F.IsPunctuallyPureOfWeight ι w) (hc : 0 < C)
    (h : ∀ n : ℕ, 1 ≤ n → F.traceEnergy ι n ≤ C * (Nat.card K : ℝ) ^ (n * w)) :
    F.support.Finite := by
  classical
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  obtain ⟨U, hd, hl⟩ := exists_dense_isLisse_upperStar F
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  let D : LisseOnDenseOpen K 2 := ⟨U, U.ι ≫ (gmOpen K).ι, _, hl⟩
  have : IsAffine U.toScheme := D.isAffine
  have : SmoothOfRelativeDimension 1 (U.toScheme ↘ pt K) := D.smoothOfRelativeDimension
  have : GeometricallyConnected (U.toScheme ↘ pt K) := D.geometricallyConnected
  refine support_finite_of_isZero_upperStar_of_dense U.ι U.ι.denseRange F ?_
  by_contra hn
  suffices w ≤ w - 1 by linarith
  refine le_sub_one_of_traceEnergy_le ι _ hn hl (hw.upperStar U.ι) hc fun n hn ↦ ?_
  refine le_trans ?_ (h n hn)
  have := (U.toScheme ↘ pt K).finite_fieldPoints (L n)
  have := (π₀).finite_fieldPoints (L n)
  let := Fintype.ofFinite ((U.toScheme ↘ pt K).fieldPoints (L n))
  let := Fintype.ofFinite ((π₀).fieldPoints (L n))
  rw [WeilSheaf.traceEnergy, WeilSheaf.traceEnergy, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  simp_rw [WeilSheaf.traceFunction_upperStar]
  let f (y : (π₀).fieldPoints (L n)) := ‖ι (F.traceFunction n y)‖ ^ 2
  refine le_trans (b := ∑ x ∈ Finset.univ.image (U.ι.mapFieldPoints (L n)), f x)
    ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _))
  rw [Finset.sum_image U.ι.mapFieldPoints_injective.injOn]

end Energy

section Top

open Pretriangulated

omit [Fintype K]
variable [Finite K]

private lemma top_line (F : WeilSheaf K 2 (affineLine K)) {w : ℝ}
    (hw : F.IsPunctuallyPureOfWeight ι w) :
    (F.compactlySupportedCohomology 2).IsPureOfWeightOver K ι (w + 2) := by
  obtain ⟨U, hd, hl⟩ := exists_dense_isLisse_upperStar F
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  let D : LisseOnDenseOpen K 2 := ⟨U, U.ι, _, hl⟩
  have : IsAffine U.toScheme := D.isAffine
  have : SmoothOfRelativeDimension 1 (U.toScheme ↘ pt K) := D.smoothOfRelativeDimension
  have : GeometricallyConnected (U.toScheme ↘ pt K) := D.geometricallyConnected
  obtain ⟨_, ⟨s, hs⟩, h⟩ := AffineSpace.exists_basicOpen_forall_exists_mem_and_finite U hd.nonempty
  have hfin : ((U : Set (affineLine K))ᶜ).Finite :=
    (h s hs).2.subset fun _ hx ↦ ⟨hx, Subsingleton.elim _ _⟩
  obtain ⟨Z, _, i, _, _, hi, _⟩ := U.exists_isClosedImmersion_isFinite_compl (k₀ := K) hfin
  obtain ⟨f, g, t, ht⟩ := WeilComplex.exists_distTriang_derivedLowerShriek_structure_openClosed
    U.ι i (by rwa [Scheme.Opens.range_ι]) (toComplex.obj F)
  intro a ha
  have he := WeilComplex.exact_cohomologyMap (Triangle.mk f g t) 2 ht
  rcases FrobeniusModule.hasEigenvalue_of_exact _ _ (WeilComplex.cohomologyMap_frobenius f 2)
      (WeilComplex.cohomologyMap_frobenius g 2) he ha with hu | hz
  · let e := WeilComplex.cohomologyEquivOfIso
      ((WeilComplex.derivedLowerShriek K 2 (U.toScheme ↘ pt K)).mapIso
        ((toComplexCompUpperStarIso U.ι).app F)) 2
    exact (hw.upperStar U.ι).isPureOfWeightOver_compactlySupportedCohomology_two hl a
      (e.hasEigenvalue hu)
  let e := WeilComplex.cohomologyEquivOfIso
    ((WeilComplex.derivedLowerShriek K 2 (Z ↘ pt K)).mapIso
      ((toComplexCompUpperStarIso i).app F)) 2
  have := subsingleton_compactlySupportedCohomology_of_isFinite ((upperStar i).obj F)
    (show (2 : ℤ) ≠ 0 by decide)
  have hz' : (((upperStar i).obj F).compactlySupportedCohomology 2).frobeniusEnd.HasEigenvalue a :=
    e.hasEigenvalue hz
  obtain ⟨v, hv⟩ := hz'.exists_hasEigenvector
  exact (hv.2 (Subsingleton.elim _ _)).elim

private lemma top_affine {X : Scheme} [X.Over (pt K)] [IsAffine X]
    [LocallyOfFiniteType (X ↘ pt K)] (hd : ringKrullDim Γ(X, ⊤) ≤ 1)
    (F : WeilSheaf K 2 X) {w : ℝ} (hw : F.IsPunctuallyPureOfWeight ι w) :
    (F.compactlySupportedCohomology 2).IsPureOfWeightOver K ι (w + 2) := by
  obtain ⟨f, _, hf⟩ := AffineSpace.exists_isFinite_of_ringKrullDim_le_one (k := K) X hd
  have : f.IsOver (pt K) := ⟨hf⟩
  obtain ⟨e⟩ := nonempty_equiv_compactlySupportedCohomology_higherLowerShriek_zero f F 2
  exact FrobeniusModule.IsPureOfWeight.of_equiv e
    (top_line ι _ (hw.higherLowerShriek_zero_of_quasiFinite f))

variable {X : Scheme} [X.Over (pt K)] (f : X ⟶ gmScheme K) [f.IsOver (pt K)]
  [SmoothOfRelativeDimension 1 f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]

private lemma top_relative (hf : ∀ y, IsAffine (f.fiber y))
    (F : WeilSheaf K 2 X) {w : ℝ} (hw : F.IsPunctuallyPureOfWeight ι w) :
    ((higherLowerShriek K 2 f 2).obj F).IsPunctuallyPureOfWeight ι (w + 2) := by
  intro y a ha
  obtain ⟨X', _, g, _, _, _, _, _, _, hd, he⟩ :=
    exists_fiber_charpolyRev_higherLowerShriek (k₀ := K) (l := 2) f hf y
  obtain ⟨b, hb, rfl⟩ := LinearMap.exists_hasEigenvalue_pow_eq_of_charpolyRev_eq_expand
    _ _ (Scheme.Hom.degreeOver_ne_zero (π₀) y.property) (he F 2).symm ha
      (FrobeniusModule.ne_zero_of_hasEigenvalue ha)
  rw [Scheme.Hom.residueCard, map_pow, norm_pow, top_affine ι hd _ (hw.upperStar g) b hb,
    Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg _)]

private lemma above_relative (hf : ∀ y, IsAffine (f.fiber y)) (F : WeilSheaf K 2 X)
    (i : ℕ) (hi : 2 < i) : IsZero ((higherLowerShriek K 2 f i).obj F) := by
  by_contra h
  obtain ⟨y, hy⟩ := exists_nontrivial_stalk_of_not_isZero _ h
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue
    (((higherLowerShriek K 2 f i).obj F).stalk y).frobeniusEnd
  obtain ⟨X', _, g, _, _, _, _, _, _, hd, he⟩ :=
    exists_fiber_charpolyRev_higherLowerShriek (k₀ := K) (l := 2) f hf y
  obtain ⟨b, hb, -⟩ := LinearMap.exists_hasEigenvalue_pow_eq_of_charpolyRev_eq_expand
    _ _ (Scheme.Hom.degreeOver_ne_zero (π₀) y.property) (he F i).symm ha
      (FrobeniusModule.ne_zero_of_hasEigenvalue ha)
  have := subsingleton_compactlySupportedCohomology_of_isAffine_of_two_lt hd
    ((upperStar g).obj F) (show (2 : ℤ) < i by omega)
  obtain ⟨v, hv⟩ := hb.exists_hasEigenvector
  exact hv.2 (Subsingleton.elim _ _)

end Top

section Upper

open WeilComplex

omit [Fintype K]
variable [Finite K]

private lemma finite_top (D : WeilComplex K 2 G) {w : ℝ}
    (hz : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((homologySheaf i).obj D))
    (h₀ : ((homologySheaf 0).obj D).HasWeightsAtMost ι w)
    (h₁ : ((homologySheaf 1).obj D).HasWeightsAtMost ι w)
    (h₂ : ((homologySheaf 2).obj D).IsPunctuallyPureOfWeight ι (w + 1))
    (F : WeilSheaf K 2 G) (hw : F.HasWeightsAtMost ι w)
    (he : ∀ n : ℕ, n ≠ 0 →
      ∑ x : (L n)ˣ, ‖ι (D.traceFunction n (gmPoint K n x))‖ ^ 2 ≤ 4 * F.traceEnergy ι n) :
    ((homologySheaf 2).obj D).support.Finite := by
  obtain ⟨a, ha, ha'⟩ := energy_bound ι _ h₀
  obtain ⟨b, hb, hb'⟩ := energy_bound ι _ h₁
  obtain ⟨c, hc, hc'⟩ := energy_bound ι _ hw
  refine finite_of_energy ι _ h₂ (C := 4 * (4 * c + a + b)) (by positivity) fun n hn ↦ ?_
  rw [energy_eq]
  let f (i : ℤ) (x : (L n)ˣ) := ι (((homologySheaf i).obj D).traceFunction n (gmPoint K n x))
  let g (x : (L n)ˣ) := ι (D.traceFunction n (gmPoint K n x))
  have hh (x : (L n)ˣ) : f 2 x = g x - f 0 x + f 1 x := by
    have hs (i : ℤ) (hi : i ∉ ({0, 1, 2} : Finset ℤ)) := hz i (by simp at hi; omega)
    unfold f g
    rw [D.traceFunction_eq_sum _ hs]
    norm_num [show (2 : ℤ).negOnePow = 1 by decide]
  have bound (x : (L n)ˣ) :
      ‖f 2 x‖ ^ 2 ≤ 4 * (‖g x‖ ^ 2 + ‖f 0 x‖ ^ 2 + ‖f 1 x‖ ^ 2) := by
    rw [hh]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (add_le_add_left (norm_sub_le _ _) _)) 2).trans ?_
    nlinarith only [sq_nonneg (‖g x‖ - ‖f 0 x‖), sq_nonneg (‖g x‖ - ‖f 1 x‖),
      sq_nonneg (‖f 1 x‖ - ‖f 0 x‖), sq_nonneg (‖g x‖ + ‖f 0 x‖ + ‖f 1 x‖)]
  refine (Finset.sum_le_sum (fun x _ ↦ bound x)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, mul_assoc 4,
    add_mul, add_mul, mul_assoc 4 c]
  have h0 := ha' n hn
  have h1 := hb' n hn
  rw [energy_eq] at h0 h1
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add ((he n (by omega)).trans
    (mul_le_mul_of_nonneg_left (hc' n hn) (by norm_num))) h0) h1) (by norm_num)

variable (A : Kernel K 2) [IsAffine A.X] [SmoothOfRelativeDimension 1 (A.X ↘ pt K)]

omit [SmoothOfRelativeDimension 1 (A.X ↘ pt K)] in
private lemma affine_mul (y : G) : IsAffine ((mulAlong K A.inc).fiber y) := by
  have : IsAffineHom (mulAlong K A.inc) :=
    MorphismProperty.of_isPullback (isPullback_mulAlong A.inc)
      (inferInstance : IsAffineHom (A.X ↘ pt K))
  let t := (gmScheme K).fromSpecResidueField y
  have : IsAffineHom (pullback.snd (mulAlong K A.inc) t) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (mulAlong K A.inc) t) this
  exact @isAffine_of_isAffineHom _ _ (pullback.snd (mulAlong K A.inc) t) this inferInstance

private lemma single_tensor {X : Scheme} [X.Over (pt K)] [LocallyOfFiniteType (X ↘ pt K)]
    (s : X ⟶ G) [s.IsOver (pt K)] (D : WeilSheaf K 2 X) (hd : D.IsLisse)
    (F : WeilSheaf K 2 G) :
    Nonempty ((tensorLisse D hd).obj ((WeilComplex.upperStar s).obj (toComplex.obj F)) ≅
      toComplex.obj (D.tensorObj ((WeilSheaf.upperStar s).obj F) hd)) :=
  ⟨(tensorLisse D hd).mapIso (WeilSheaf.upperStarToComplexIso s F) ≪≫
    tensorLisseObjToComplexIso D hd ((WeilSheaf.upperStar s).obj F)⟩

private lemma single_pull {T X : Scheme} [T.Over (pt K)] [X.Over (pt K)]
    [LocallyOfFiniteType (T ↘ pt K)] (f : T ⟶ X) (s : T ⟶ G)
    [f.IsOver (pt K)] [s.IsOver (pt K)] (D : WeilSheaf K 2 X) (hd : D.IsLisse)
    (F : WeilSheaf K 2 G) :
    Nonempty (tensorPullbacks f s D hd (toComplex.obj F) ≅ toComplex.obj
      (((WeilSheaf.upperStar f).obj D).tensorObj ((WeilSheaf.upperStar s).obj F)
        (hd.upperStar f))) := by
  rw [tensorPullbacks]
  exact single_tensor s _ (hd.upperStar f) F

omit [IsAffine A.X] in
private lemma smooth_mul : SmoothOfRelativeDimension 1 (mulAlong K A.inc) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
    (isPullback_mulAlong A.inc) inferInstance

attribute [local instance] smooth_mul

private lemma pull_range {T X : Scheme} [T.Over (pt K)] [X.Over (pt K)]
    [LocallyOfFiniteType (T ↘ pt K)] (f : T ⟶ X) (s p : T ⟶ G)
    [f.IsOver (pt K)] [s.IsOver (pt K)] [p.IsOver (pt K)]
    [SmoothOfRelativeDimension 1 p] [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (hf : ∀ y, IsAffine (p.fiber y)) (D : WeilSheaf K 2 X) (hd : D.IsLisse)
    (F : WeilSheaf K 2 G) (i : ℤ) (hi : i < 0 ∨ 2 < i) :
    IsZero ((homologySheaf i).obj ((derivedLowerShriek K 2 p).obj
      (tensorPullbacks f s D hd (toComplex.obj F)))) := by
  obtain ⟨e⟩ := single_pull f s D hd F
  refine IsZero.of_iso ?_ ((homologySheaf i).mapIso ((derivedLowerShriek K 2 p).mapIso e))
  rcases hi with hi | hi
  · exact isZero_homologySheaf_derivedLowerShriek_of_neg _ hi
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by omega⟩
  exact above_relative _ hf _ n (by omega)

private lemma pull_top {T X : Scheme} [T.Over (pt K)] [X.Over (pt K)]
    [LocallyOfFiniteType (T ↘ pt K)] (f : T ⟶ X) (s p : T ⟶ G)
    [f.IsOver (pt K)] [s.IsOver (pt K)] [p.IsOver (pt K)]
    [SmoothOfRelativeDimension 1 p] [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (hf : ∀ y, IsAffine (p.fiber y)) (D : WeilSheaf K 2 X) (hd : D.IsLisse)
    (ha : D.IsPunctuallyPureOfWeight ι (-1))
    (F : WeilSheaf K 2 G) {w : ℝ} (hw : F.IsPunctuallyPureOfWeight ι w) :
    ((homologySheaf 2).obj ((derivedLowerShriek K 2 p).obj
      (tensorPullbacks f s D hd (toComplex.obj F)))).IsPunctuallyPureOfWeight ι (w + 1) := by
  obtain ⟨e⟩ := single_pull f s D hd F
  have hp := top_relative ι _ hf _ (IsPunctuallyPureOfWeight.tensorObj
    (hd.upperStar f) (ha.upperStar f) (hw.upperStar s))
  rw [show -1 + w + 2 = w + 1 by ring] at hp
  intro y a hy
  obtain ⟨u⟩ := nonempty_equiv_stalk_of_iso ((homologySheaf 2).mapIso
    ((derivedLowerShriek K 2 p).mapIso e)) y
  exact hp y a (u.hasEigenvalue hy)

/-- A bounded Mellin multiplier forces the top direct image to have finite support. -/
theorem finite_support_top_multConv_of_pure (ha : A.sheaf.IsPunctuallyPureOfWeight ι (-1))
    (hm : ∀ (n : ℕ), n ≠ 0 → ∀ η,
      ‖mellinTransform (fun x ↦ ι (A.extend.traceFunction n (gmPoint K n x))) η‖ ≤ 2)
    (F : WeilSheaf K 2 G) {w : ℝ} (hw : F.IsPunctuallyPureOfWeight ι w) :
    ((homologySheaf 2).obj (multConv A (toComplex.obj F))).support.Finite := by
  have h := hasWeightsAtMost_multConv A _ ha.isMixedOfWeightsAtMost
    ((isMixedOfWeightsAtMost_toComplex_iff _).mpr hw.isMixedOfWeightsAtMost)
  refine finite_top ι (multConv A (toComplex.obj F)) ?_ ?_ ?_ ?_ F hw.hasWeightsAtMost ?_
  · rw [multConv, boxTensor]
    exact pull_range (fst K A.X) (snd K A.X) _ (affine_mul A) _ A.lisse F
  · exact (h 0).hasWeightsAtMost.mono (by norm_num)
  · exact (h 1).hasWeightsAtMost.mono (by norm_num)
  · rw [multConv, boxTensor]
    exact pull_top ι (fst K A.X) (snd K A.X) _ (affine_mul A) _ A.lisse ha F hw
  intro n hn
  rw [energy_eq]
  simp_rw [traceFunction_multConv _ _ hn, map_sum, map_mul, WeilComplex.traceFunction_toComplex]
  exact convolution_energy (fun x ↦ ι (A.extend.traceFunction n (gmPoint K n x)))
    (fun x ↦ ι (F.traceFunction n (gmPoint K n x))) (hm n hn)

end Upper

section Mixed

open WeilComplex

omit [Fintype K]
variable [Finite K]

private lemma nontrivial_exact {U V W : Type 1} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [Module E U] [Module E V] [Module E W] {f : U →ₗ[E] V} {g : V →ₗ[E] W}
    (he : LinearMap.range f = LinearMap.ker g) (hv : Nontrivial V) :
    Nontrivial U ∨ Nontrivial W := by
  by_contra! h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hm : v ∈ LinearMap.range f := by
    rw [he, LinearMap.mem_ker]
    exact h.2.elim _ _
  obtain ⟨w, rfl⟩ := hm
  exact hv (by rw [h.1.elim w 0, map_zero])

private def Punctual (F : WeilSheaf K 2 G) : Prop := F.support.Finite

private lemma support_exact {S : ShortComplex (WeilSheaf K 2 G)} (he : S.Exact)
    (h₁ : Punctual S.X₁) (h₃ : Punctual S.X₃) : Punctual S.X₂ := by
  unfold Punctual at *
  refine (h₁.union h₃).subset fun x hx ↦ ?_
  exact nontrivial_exact (range_stalkAtMap_eq_ker he _ _
    (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow π₀ x)) hx

private lemma mixed_top (Φ : WeilComplex K 2 G ⥤ WeilComplex K 2 G)
    [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hp : ∀ (F : WeilSheaf K 2 G) (w : ℝ), F.IsPunctuallyPureOfWeight ι w →
      Punctual ((homologySheaf 2).obj (Φ.obj (toComplex.obj F))))
    (F : WeilSheaf K 2 G) {W : Set ℝ} (hw : F.IsMixedOfWeightsIn ι W) :
    Punctual ((homologySheaf 2).obj (Φ.obj (toComplex.obj F))) := by
  induction hw with
  | of_isZero hz =>
    have h := (homologySheaf 2).map_isZero (Φ.map_isZero (toComplex.map_isZero hz))
    unfold Punctual
    exact Set.finite_empty.subset fun x hx ↦
      (not_nontrivial_iff_subsingleton.mpr (subsingleton_stalk_of_isZero h x) hx).elim
  | of_mono i _ hi ih =>
    obtain ⟨w, -, hw⟩ := hi
    have hs := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i)
      inferInstance inferInstance
    have h := support_exact (homologySheaf_exact₂ _ 2
      (Φ.map_distinguished _ (singleTriangle_distinguished hs)))
    simp only [singleTriangle] at h
    exact h ih (hp _ w hw)

private lemma mixed_top_comp {X : Scheme} [X.Over (pt K)] [LocallyOfFiniteType (X ↘ pt K)]
    (U : WeilComplex K 2 G ⥤ WeilComplex K 2 X) (T : WeilComplex K 2 X ⥤ WeilComplex K 2 X)
    (D : WeilComplex K 2 X ⥤ WeilComplex K 2 G)
    [U.CommShift ℤ] [U.IsTriangulated] [T.CommShift ℤ] [T.IsTriangulated]
    [D.CommShift ℤ] [D.IsTriangulated]
    (hp : ∀ (F : WeilSheaf K 2 G) (w : ℝ), F.IsPunctuallyPureOfWeight ι w →
      ((homologySheaf 2).obj (D.obj (T.obj (U.obj (toComplex.obj F))))).support.Finite)
    (F : WeilSheaf K 2 G) {W : Set ℝ} (hw : F.IsMixedOfWeightsIn ι W) :
    ((homologySheaf 2).obj (D.obj (T.obj (U.obj (toComplex.obj F))))).support.Finite := by
  exact mixed_top ι (U ⋙ T ⋙ D) hp F hw

private lemma mixed_top_pull {X : Scheme} [X.Over (pt K)] [LocallyOfFiniteType (X ↘ pt K)]
    (s p : X ⟶ G) [s.IsOver (pt K)] [p.IsOver (pt K)]
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p] (D : WeilSheaf K 2 X)
    (hd : D.IsLisse) (Φ : WeilComplex K 2 G → WeilComplex K 2 G)
    (e : Φ = fun B ↦ (derivedLowerShriek K 2 p).obj
      ((tensorLisse D hd).obj ((WeilComplex.upperStar s).obj B)))
    (hp : ∀ (F : WeilSheaf K 2 G) (w : ℝ), F.IsPunctuallyPureOfWeight ι w →
      ((homologySheaf 2).obj (Φ (toComplex.obj F))).support.Finite)
    (F : WeilSheaf K 2 G) {W : Set ℝ} (hw : F.IsMixedOfWeightsIn ι W) :
    ((homologySheaf 2).obj (Φ (toComplex.obj F))).support.Finite := by
  subst Φ
  exact mixed_top_comp ι (WeilComplex.upperStar s) (tensorLisse D hd)
    (derivedLowerShriek K 2 p) hp F hw

private lemma mixed_top_tensor {T X : Scheme} [T.Over (pt K)] [X.Over (pt K)]
    [LocallyOfFiniteType (T ↘ pt K)] (f : T ⟶ X) (s p : T ⟶ G)
    [f.IsOver (pt K)] [s.IsOver (pt K)] [p.IsOver (pt K)]
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (D : WeilSheaf K 2 X) (hd : D.IsLisse)
    (hp : ∀ (F : WeilSheaf K 2 G) (w : ℝ), F.IsPunctuallyPureOfWeight ι w →
      ((homologySheaf 2).obj ((derivedLowerShriek K 2 p).obj
        (tensorPullbacks f s D hd (toComplex.obj F)))).support.Finite)
    (F : WeilSheaf K 2 G) {W : Set ℝ} (hw : F.IsMixedOfWeightsIn ι W) :
    ((homologySheaf 2).obj ((derivedLowerShriek K 2 p).obj
      (tensorPullbacks f s D hd (toComplex.obj F)))).support.Finite :=
  mixed_top_pull ι s p _ (hd.upperStar f)
    (fun B ↦ (derivedLowerShriek K 2 p).obj (tensorPullbacks f s D hd B)) rfl hp F hw

/-- Finite support in degree two passes through a mixed filtration. -/
theorem finite_support_top_multConv (A : Kernel K 2) [IsAffine A.X]
    [SmoothOfRelativeDimension 1 (A.X ↘ pt K)]
    (ha : A.sheaf.IsPunctuallyPureOfWeight ι (-1))
    (hm : ∀ (n : ℕ), n ≠ 0 → ∀ η,
      ‖mellinTransform (fun x ↦ ι (A.extend.traceFunction n (gmPoint K n x))) η‖ ≤ 2)
    (F : WeilSheaf K 2 G) {W : Set ℝ} (hw : F.IsMixedOfWeightsIn ι W) :
    ((homologySheaf 2).obj (multConv A (toComplex.obj F))).support.Finite := by
  rw [multConv, boxTensor]
  refine mixed_top_tensor ι (fst K A.X) (snd K A.X) (mulAlong K A.inc) _ A.lisse ?_ F hw
  intro D w hd
  have ht := finite_support_top_multConv_of_pure ι A ha hm D hd
  rw [multConv, boxTensor] at ht
  exact ht

end Mixed

section Kernels

private def BoundedMultiplier (A : Kernel K 2) : Prop :=
  ∀ (i : ℕ), i ≠ 0 → ∀ η, ‖mellinTransform (fun x ↦ ι (extFn A.extend i x)) η‖ ≤ 2

private lemma BoundedMultiplier.twist {A : Kernel K 2} (h : BoundedMultiplier ι A) :
    BoundedMultiplier ι (quadTwist A) := by
  intro i hi η
  let χ := MulChar.ringHomComp (quadraticChar (L i)) (Int.castRingHom ℂ)
  convert h i hi (η * χ) using 2
  unfold mellinTransform
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [trace_extension_twist _ hi, map_mul, map_intCast, MulChar.mul_apply, mul_assoc]
  rfl

private lemma legendre_multiplier (hq : q % 4 = 1) :
    BoundedMultiplier ι (legendreKernel K 2 ι) := by
  intro i hi η
  have hq' := extension_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq'⟩
  have h : twistedMellin ι η = mellinSignedSum (L i) hq' η :=
    (mellinSignedSum_eq_traceFunction ι hq' η).symm
  have t := norm_mellinSignedSum_le_two hq' η
  rw [← h, ← mellinTransform_legendreKernel] at t
  have he : mellinTransform (fun x ↦ ι (extFn (legendreKernel K 2 ι).extend i x)) η =
      (-1) ^ (i + 1) * mellinTransform (trace ι (legendreKernel (L i) 2 ι).extend) η := by
    rw [mellinTransform, mellinTransform, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [ext_legendre ι hi, mul_left_comm]
  rwa [he, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

private lemma jacobi_multiplier (hq : q % 4 = 1) :
    BoundedMultiplier ι (jacobiKernel K 2 ι) := by
  intro i hi η
  have hq' := extension_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq'⟩
  have he : (fun x ↦ ι (extFn (jacobiKernel K 2 ι).extend i x)) =
      trace ι (jacobiKernel (L i) 2 ι).extend := by
    funext x
    have hsq : Real.sqrt ((q : ℝ) ^ i) = Real.sqrt q ^ i := by
      rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt q ^ i by positivity), ← pow_mul,
        mul_comm i, pow_mul, Real.sq_sqrt (by positivity)]
    rw [extFn, traceFunction_jacobiKernel K ι hi, map_mul, map_pow, map_halfTwist,
      map_intCast, trace_jacobiKernel, ext_card hi, Nat.cast_pow, hsq,
      Complex.ofReal_pow, inv_pow, div_eq_inv_mul]
    rfl
  rw [he, mellinTransform_jacobiKernel ι hq']
  exact (norm_jacobiPhase_le_one hq' η).trans (by norm_num)

open WeilComplex

private lemma support_twist_pair (A : Kernel K 2) [IsAffine A.X]
    [SmoothOfRelativeDimension 1 (A.X ↘ pt K)]
    (ha : A.sheaf.IsPunctuallyPureOfWeight ι (-1)) (hm : BoundedMultiplier ι A)
    (F : WeilSheaf K 2 G) {W : Set ℝ} (hw : F.IsMixedOfWeightsIn ι W)
    (B : Kernel K 2) (hB : B = A ∨ B = quadTwist A) :
    ((homologySheaf 2).obj (multConv B (toComplex.obj F))).support.Finite := by
  rcases hB with rfl | rfl
  · exact finite_support_top_multConv ι B ha hm F hw
  have : IsAffine (quadTwist A).X := inferInstanceAs (IsAffine A.X)
  have : SmoothOfRelativeDimension 1 ((quadTwist A).X ↘ pt K) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (A.X ↘ pt K))
  exact finite_support_top_multConv ι (quadTwist A)
    (KatzMC.isPunctuallyPureOfWeight_kummerTwist A.inc ha) (hm.twist ι) F hw

/-- For every individual cohomology sheaf in the raw word and each possible
next letter, the degree-two direct image is supported on finitely many points. -/
theorem finite_support_top_raw_step (hq : q % 4 = 1) (m n : ℕ) (j i : ℤ) (A : Kernel K 2)
    (hA : A = legendreKernel K 2 ι ∨ A = quadTwist (legendreKernel K 2 ι) ∨
      A = phaseKernel K ι j) :
    ((homologySheaf 2).obj (multConv A
      (toComplex.obj ((homologySheaf i).obj (rawProduct K ι m n j))))).support.Finite := by
  have hw := rawProduct_integral_weights_unconditional (K := K) ι m n j i
  rcases or_assoc.mpr hA with h | rfl
  · let B := legendreKernel K 2 ι
    have : IsAffine B.X := inferInstanceAs (IsAffine (LegendreSheaf.legendreBase K))
    have : SmoothOfRelativeDimension 1 (B.X ↘ pt K) :=
      inferInstanceAs (SmoothOfRelativeDimension 1 (LegendreSheaf.legendreBase K ↘ pt K))
    exact support_twist_pair ι B (isPure_legendreKernel ι) (legendre_multiplier ι hq) _ hw A h
  let B := jacobiKernel K 2 ι
  have : IsAffine B.X := inferInstanceAs (IsAffine (LegendreSheaf.legendreBase K))
  have : SmoothOfRelativeDimension 1 (B.X ↘ pt K) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (LegendreSheaf.legendreBase K ↘ pt K))
  exact support_twist_pair ι B (isPure_jacobiKernel ι) (jacobi_multiplier ι hq) _ hw
    (phaseKernel K ι j) (by unfold phaseKernel; split <;> simp [B])

end Kernels

/-! ## The total Betti number and the cubic trace estimate -/

local notation "dim₂" m:max n:max => ((m + 1 : ℝ) * (n + 1 : ℝ))

/-- Total cohomology dimension at the identity, with no signs and no contraction. -/
def rawBetti (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (m n : ℕ) (j : ℤ) : ℕ :=
  ∑ᶠ i : ℤ, Module.finrank E (stalkOne (rawProduct K ι m n j) i).carrier

/-- The exact cost of passing from Euler characteristic to total dimension.
This holds also for the empty word, whose sole stalk has negative sign. -/
theorem rawBetti_eq (m n : ℕ) (j : ℤ) :
    (rawBetti K ι m n j : ℤ) = 2 * rawNegativeRank K ι m n j +
      2 ^ (m + n) * (m + n + j.natAbs - 1 : ℤ) := by
  let C := rawProduct K ι m n j
  let d := m + n + j.natAbs
  let u := ((d + 1 : ℕ) : ℤ).negOnePow
  let r (i : ℤ) := Module.finrank E (stalkOne C i).carrier
  let b (i : ℤ) := if u * i.negOnePow = -1 then r i else 0
  have he : (u : ℤ) * stalkEuler C = 2 ^ (m + n) * (m + n + j.natAbs - 1 : ℤ) := by
    unfold C u d
    rw [Int.coe_negOnePow_natCast, pow_succ, stalkEuler_rawProduct]
    have hh : ((-1 : ℤ) ^ (m + n + j.natAbs)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination (2 ^ (m + n) * (m + n + j.natAbs - 1 : ℤ)) * hh
  rw [← he]
  obtain ⟨s, hs⟩ := C.exists_finset_isZero_homologySheaf
  have hz (i : ℤ) (hi : i ∉ s) : r i = 0 := by
    have : Subsingleton (stalkOne C i).carrier := subsingleton_stalk_of_isZero (hs i hi) _
    exact Module.finrank_zero_of_subsingleton
  change ((∑ᶠ i, r i : ℕ) : ℤ) = 2 * ((∑ᶠ i, b i : ℕ) : ℤ) +
    (u : ℤ) * ∑ᶠ i, (i.negOnePow : ℤ) * (r i : ℤ)
  rw [finsum_eq_sum_of_support_subset _ (s := s) (fun i hi ↦ by
    by_contra hn
    exact hi (hz i hn)), finsum_eq_sum_of_support_subset _ (s := s) (fun i hi ↦ by
      by_contra hn
      exact hi (by simp [b, hz i hn])), finsum_eq_sum_of_support_subset _ (s := s)
      (fun i hi ↦ by
        by_contra hn
        exact hi (by simp [hz i hn])), Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc (u : ℤ), ← Units.val_mul]
  rcases Int.units_eq_one_or (u * i.negOnePow) with h | h <;> simp [b, h]
  ring

/-- The total Betti estimate equivalent to the constant-in-phase rank bound. -/
theorem rawNegativeRank_le_iff_betti (m n : ℕ) (j : ℤ) :
    rawNegativeRank K ι m n j ≤ 2 ^ (m + n) ↔
      rawBetti K ι m n j ≤ 2 ^ (m + n) * (m + n + j.natAbs + 1) := by
  rw [← Nat.cast_le (α := ℤ), ← Nat.cast_le (α := ℤ) (m := rawBetti K ι m n j)]
  push_cast
  rw [rawBetti_eq, Int.natCast_natAbs]
  constructor <;> intro h <;> linarith

section Cubic

local notation "word" m:max n:max j:max => (m + n + Int.natAbs j : ℕ)
local notation "rk" m:max n:max j:max i:max =>
  Module.finrank E (FrobeniusModule.carrier (stalkOne (rawProduct K ι m n j) i))

/-- Only the middle degree needs an upper bound when two adjacent degrees survive. -/
theorem rawNegativeRank_le_of_two_degrees (m n : ℕ) (j : ℤ)
    (hz : ∀ i : ℤ, i ≠ (word m n j : ℤ) - 1 → i ≠ (word m n j : ℤ) →
      Subsingleton (stalkOne (rawProduct K ι m n j) i).carrier)
    (hr : rk m n j ((word m n j : ℤ) - 1) ≤ 2 ^ (m + n) * word m n j) :
    rawNegativeRank K ι m n j ≤ 2 ^ (m + n) := by
  let d : ℤ := word m n j
  let r (i : ℤ) := rk m n j i
  have hv (i : ℤ) (hi : i ≠ d - 1) (hi' : i ≠ d) : r i = 0 := by
    have := hz i hi hi'
    exact Module.finrank_zero_of_subsingleton
  have hb : rawBetti K ι m n j = r (d - 1) + r d := by
    change ∑ᶠ i, r i = _
    rw [finsum_eq_sum_of_support_subset _ (s := {d - 1, d}) ?_, Finset.sum_pair (by omega)]
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact or_iff_not_imp_left.mpr fun h ↦ Classical.byContradiction fun h' ↦ hi (hv i h h')
  have hn : rawNegativeRank K ι m n j = r d := by
    let u := ((word m n j + 1 : ℕ) : ℤ).negOnePow
    have hu : u = -d.negOnePow := by unfold u d; rw [Nat.cast_add_one, Int.negOnePow_succ]
    have h' : (d - 1).negOnePow = -d.negOnePow := by
      have t := Int.negOnePow_succ (d - 1)
      rw [sub_add_cancel] at t
      rw [t, neg_neg]
    change ∑ᶠ i : ℤ, (if u * i.negOnePow = -1 then r i else 0) = _
    rw [finsum_eq_sum_of_support_subset _ (s := {d - 1, d}) ?_, Finset.sum_pair (by omega)]
    · simp [hu, h', Int.units_mul_self]
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    by_contra! hf
    exact hi (by simp [hv i hf.1 hf.2])
  have t := rawBetti_eq (K := K) ι m n j
  rw [hb, hn, Nat.cast_add] at t
  change r (d - 1) ≤ 2 ^ (m + n) * word m n j at hr
  rw [hn, ← Nat.cast_le (α := ℤ)]
  have h := Nat.cast_le (α := ℤ) |>.mpr hr
  push_cast at h ⊢
  rw [Int.natCast_natAbs] at t
  linarith

/-- A cubic estimate in terms of total Betti number, valid for every phase. -/
theorem norm_marginal_cubic_le_betti (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hd : m + n = 3) (hn : n ≤ m) :
    ‖sumTrace ι (marginalTerms K ι m n j) 1‖ ≤
      (rawBetti K ι m n j + (4 - 2 * (n : ℝ)) * j.natAbs) / Real.sqrt q := by
  have t := congrArg (Int.cast : ℤ → ℝ) (rawBetti_eq (K := K) ι m n j)
  rw [hd] at t
  push_cast at t
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at t
  have hl := rawLoss_le_twice_negative_rank (K := K) ι m n j
    (fun i _ _ hx _ ↦ raw_integral_weights_unconditional ι m n j i
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
        ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hx)))
  refine (norm_cubic_le_of_no_unit ι m n j hq hd hn
    (marginalSpectrum_lt_one_of_cubic_unconditional ι hq m n hd j)).trans
      (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hd' : (m : ℝ) + n = 3 := by exact_mod_cast hd
  linarith

end Cubic

section Uniform

/-- The cubic rank input with constant one under the sharp total Betti estimate. -/
theorem cubic_rank_of_betti (m n : ℕ) (j : ℤ) (hd : m + n = 3)
    (hb : rawBetti K ι m n j ≤ 8 * (j.natAbs + 4)) :
    2 * (rawNegativeRank K ι m n j : ℝ) ≤ 1 * marginalCost m n j * dim₂ m n := by
  have h := (rawNegativeRank_le_iff_betti (K := K) ι m n j).mpr (by
    rw [hd]
    omega)
  rw [hd] at h
  have hh : (rawNegativeRank K ι m n j : ℝ) ≤ 8 := by exact_mod_cast h
  unfold marginalCost
  have hdim : 4 ≤ dim₂ m n := by
    have : (m : ℝ) + n = 3 := by exact_mod_cast hd
    nlinarith only [this, show 0 ≤ (m : ℝ) * n by positivity]
  have hcost : 4 ≤ 1 * (1 + |(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) := by
    have : (m : ℝ) + n = 3 := by exact_mod_cast hd
    nlinarith [abs_nonneg (j : ℝ)]
  exact le_trans (by linarith : 2 * (rawNegativeRank K ι m n j : ℝ) ≤ 4 * 4)
    (mul_le_mul hcost hdim (by norm_num) (by positivity))

/-- It suffices to estimate the two raw products in decreasing bidegree order. -/
theorem norm_marginal_cubic_le_of_betti (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hd : m + n = 3) (hb : rawBetti K ι (max m n) (min m n) j ≤ 8 * (j.natAbs + 4)) :
    ‖sumTrace ι (marginalTerms K ι m n j) 1‖ ≤ (32 + 12 * |(j : ℝ)|) / Real.sqrt q := by
  have t := norm_marginal_cubic_le_betti ι hq (max m n) (min m n) j
    (by omega) (by omega)
  rw [show sumTrace ι (marginalTerms K ι m n j) 1 =
      sumTrace ι (marginalTerms K ι (max m n) (min m n) j) 1 by
    rcases le_total n m with h | h
    · rw [max_eq_left h, min_eq_right h]
    rw [max_eq_right h, min_eq_left h, sumTrace_marginalTerms_comm ι hq m n]]
  refine t.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h : (rawBetti K ι (max m n) (min m n) j : ℝ) ≤ 8 * ((j.natAbs : ℝ) + 4) :=
    by exact_mod_cast hb
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  linarith [show 0 ≤ (min m n : ℕ) * (j.natAbs : ℝ) by positivity]

/-- The normalized cubic estimate for use in the mixed marginal argument. -/
def middleWithError_cubic_of_betti (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hd : m + n = 3) (hb : rawBetti K ι (max m n) (min m n) j ≤ 8 * (j.natAbs + 4)) :
    MiddleWithError K ι (3 * marginalCost m n j) m n j := by
  apply MiddleWithError.ofNormLe
  refine (norm_marginal_cubic_le_of_betti ι hq m n j hd hb).trans
    (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  unfold marginalCost
  have hh : (m = 0 ∧ n = 3) ∨ (m = 1 ∧ n = 2) ∨ (m = 2 ∧ n = 1) ∨ (m = 3 ∧ n = 0) :=
    by omega
  rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num <;> linarith [abs_nonneg (j : ℝ)]

end Uniform

/-! ## Geometric criteria for the negative rank -/

section Perverse

attribute [local instance] gm_dense torus_smooth

private lemma mono_unit_map {C D : Type*} [Category* C] [Category* D]
    {T : C ⥤ D} {U : D ⥤ C} (h : T ⊣ U) (X : C) : Mono (T.map (h.unit.app X)) := by
  have e : T.map (h.unit.app X) ≫ h.counit.app (T.obj X) = 𝟙 (T.obj X) :=
    h.left_triangle_components X
  have : Mono (𝟙 (T.obj X)) := ⟨fun g h w ↦ by simpa using w⟩
  exact mono_of_mono_fac e

omit [Fintype K] in
private lemma rank_at_open [Finite K] {U : Scheme} [U.Over (pt K)] [LocallyOfFiniteType (U ↘ pt K)]
    (s : U ⟶ G) [s.IsOver (pt K)] [IsOpenImmersion s] [IsDominant s] [QuasiCompact s]
    (F : WeilSheaf K 2 G)
    (hF : ∀ (H : WeilSheaf K 2 G) (i : H ⟶ F), Mono i → H.support.Finite → IsZero H)
    (hl : ((upperStar s).obj F).IsLisse) (a : U.finitePoints) (x : (G).finitePoints) :
    Module.finrank E (F.stalk x).carrier ≤
      Module.finrank E (F.stalk (s.mapFinitePoints a)).carrier := by
  let adj := upperStarLowerStarAdjunction (k₀ := K) (l := 2) s
  let t := adj.unit.app F
  have : Mono ((upperStar s).map t) := mono_unit_map adj F
  have : Mono t := Preadditive.mono_of_isZero_kernel _ (hF _ (kernel.ι t) inferInstance
    (support_finite_of_isZero_upperStar_of_dense s s.denseRange _
      ((isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (upperStar s) t))))
  let B := (upperStar s).obj F
  let D : LisseOnDenseOpen K 2 := ⟨U, s ≫ (gmOpen K).ι, B, hl⟩
  let y := (gmOpen K).ι.mapFinitePoints x
  obtain ⟨e⟩ := nonempty_equiv_stalk_directImage (gmOpen K).ι ((lowerStar s).obj B) x y rfl
  obtain ⟨f⟩ := nonempty_equiv_stalk_of_iso (lowerStarCompObjIso s (gmOpen K).ι B) y
  refine ((Nat.le_add_right _ _).trans_eq (TameEulerChar.rank_mono x t).symm).trans ?_
  refine le_trans ?_ ((NecklaceMC.finrank_stalk_directImage_le D a y).trans_eq
    (finrank_stalk_upperStar s F a))
  exact e.toLinearEquiv.finrank_eq.symm.le.trans f.toLinearEquiv.finrank_eq.le

open WeilComplex

local notation "d₀" m:max n:max j:max => ((m + n + Int.natAbs j : ℕ) : ℤ)
local notation "ptₓ" x:max => finitePointOfFieldPoint (gmBasePoint K x)

private lemma rank_off_one (m n : ℕ) (j : ℤ) {x : Kˣ} (hx : x ≠ 1)
    (hz : ∀ i : ℤ, i ≠ d₀ m n j - 1 →
      Subsingleton (((homologySheaf i).obj (rawProduct K ι m n j)).stalk (ptₓ x)).carrier) :
    Module.finrank E (((homologySheaf (d₀ m n j - 1)).obj
      (rawProduct K ι m n j)).stalk (ptₓ x)).carrier = 2 ^ (m + n) * (m + n + j.natAbs) := by
  have h := stalkEulerAt_rawProduct_of_ne_one ι m n j hx
  rw [stalkEulerAt, finsum_eq_single _ (d₀ m n j - 1)] at h
  · have hs : (d₀ m n j - 1).negOnePow = ((m + n + j.natAbs + 1 : ℕ) : ℤ).negOnePow := by
      rw [Nat.cast_add_one, Int.negOnePow_succ]
      have t := Int.negOnePow_succ (d₀ m n j - 1)
      rw [sub_add_cancel] at t
      rw [t, neg_neg]
    rw [hs, Int.coe_negOnePow_natCast, mul_assoc] at h
    exact_mod_cast mul_left_cancel₀ (by simp : (-1 : ℤ) ^ (m + n + j.natAbs + 1) ≠ 0) h
  intro i hi
  have := hz i hi
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- At a rational point of the lisse locus outside the top support, the Euler
formula computes the middle rank. Perversity then bounds the identity stalk. -/
theorem rawNegativeRank_le_of_perverse (m n : ℕ) (j : ℤ)
    (h₁ : (rawProduct K ι m n j).IsCurvePerverseGE (d₀ m n j))
    (h₂ : (rawProduct K ι m n j).IsCurvePerverseLE (d₀ m n j))
    {U : Scheme} [U.Over (pt K)] [LocallyOfFiniteType (U ↘ pt K)]
    (s : U ⟶ G) [s.IsOver (pt K)] [IsOpenImmersion s] [IsDominant s] [QuasiCompact s]
    (hl : ((WeilSheaf.upperStar s).obj ((homologySheaf (d₀ m n j - 1)).obj
      (rawProduct K ι m n j))).IsLisse) (a : U.finitePoints)
    {x : Kˣ} (hx : x ≠ 1) (ha : s.mapFinitePoints a = ptₓ x)
    (ht : ptₓ x ∉ ((homologySheaf (d₀ m n j)).obj (rawProduct K ι m n j)).support) :
    rawNegativeRank K ι m n j ≤ 2 ^ (m + n) := by
  have hz (i : ℤ) (hi : i ≠ d₀ m n j - 1) (hi' : i ≠ d₀ m n j) :
      IsZero ((homologySheaf i).obj (rawProduct K ι m n j)) := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact h₁.1 i h
    exact h₂.1 i (by omega)
  refine rawNegativeRank_le_of_two_degrees ι m n j
    (fun i hi hi' ↦ subsingleton_stalk_of_isZero (hz i hi hi') _) ?_
  have h := rank_at_open s _ h₁.2 hl a (ptₓ 1)
  rw [ha] at h
  refine h.trans_eq (rank_off_one ι m n j hx fun i hi ↦ ?_)
  by_cases hi' : i = d₀ m n j
  · subst i
    exact not_nontrivial_iff_subsingleton.mp ht
  exact subsingleton_stalk_of_isZero (hz i hi hi') _

end Perverse

section Parameter

open LegendreSheaf

attribute [local instance] torus_smooth parameter_open parameter_qc

private lemma zero_of_unit {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    {T : C ⥤ D} {U : D ⥤ C} [T.PreservesZeroMorphisms] (h : T ⊣ U) (X : C)
    (hx : h.unit.app X = 0) : IsZero (T.obj X) := by
  have := mono_unit_map h X
  exact IsZero.of_mono_eq_zero (T.map (h.unit.app X))
    ((congrArg T.map hx).trans (T.map_zero _ _))

omit [Fintype K] in
private lemma zero_on_open [Finite K] {U : Scheme} [U.Over (pt K)]
    (s : U ⟶ G) [s.IsOver (pt K)] [IsOpenImmersion s] [QuasiCompact s]
    (F : WeilSheaf K 2 G) (hf : F.support.Finite) (hl : ((upperStar s).obj F).IsLisse) :
    IsZero ((upperStar s).obj F) := by
  let adj := upperStarLowerStarAdjunction (k₀ := K) (l := 2) s
  have hu := eq_zero_of_support_finite_of_isLisse s hl hf (adj.unit.app F)
  exact zero_of_unit adj F hu

omit [Fintype K] in
private lemma outside_support [Finite K] {U : Scheme} [U.Over (pt K)]
    (s : U ⟶ G) [s.IsOver (pt K)] [IsOpenImmersion s] [QuasiCompact s]
    (F : WeilSheaf K 2 G) (hf : F.support.Finite) (hl : ((upperStar s).obj F).IsLisse)
    (a : U.finitePoints) : s.mapFinitePoints a ∉ F.support := by
  have hz := zero_on_open s F hf hl
  intro ht
  have hpos : 0 < Module.finrank E (F.stalk (s.mapFinitePoints a)).carrier :=
    Module.finrank_pos_iff.mpr ht
  have h := finrank_stalk_upperStar s F a
  have := subsingleton_stalk_of_isZero hz a
  exact (Nat.ne_of_gt (hpos.trans_eq h.symm)) Module.finrank_zero_of_subsingleton

/-- Geometric input for a word of length $d$. It is perverse after shifting
by $d$, and its two possible cohomology sheaves are lisse off the identity. -/
structure RawCurveConditions (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (m n : ℕ) (j : ℤ) : Prop where
  lower : (rawProduct K ι m n j).IsCurvePerverseGE (m + n + j.natAbs : ℕ)
  upper : (rawProduct K ι m n j).IsCurvePerverseLE (m + n + j.natAbs : ℕ)
  lisse : ∀ i : ℤ, i = ((m + n + j.natAbs : ℕ) : ℤ) - 1 ∨ i = (m + n + j.natAbs : ℕ) →
    ((upperStar (parameterMap K)).obj
      ((WeilComplex.homologySheaf i).obj (rawProduct K ι m n j))).IsLisse

/-- The point $-1$ tests the generic rank over every field of odd characteristic. -/
theorem rawNegativeRank_le_of_curve (m n : ℕ) (j : ℤ) (h : RawCurveConditions K ι m n j) :
    rawNegativeRank K ι m n j ≤ 2 ^ (m + n) := by
  have h₀ : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h₁ : (-1 : K) ≠ 1 := fun e ↦ Ring.two_ne_zero (Fact.out : ringChar K ≠ 2)
    (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact e)
  let a := finitePointOfFieldPoint (legendreBasePoint K (-1) h₀ h₁)
  have : IsDominant (parameterMap K) :=
    ⟨(parameterMap K).isOpenEmbedding.isOpen_range.dense ⟨_, a.val, rfl⟩⟩
  let x : Kˣ := Units.mk0 (-1) h₀
  have hx : x ≠ 1 := fun he ↦ h₁ (congrArg Units.val he)
  have ha : (parameterMap K).mapFinitePoints a = finitePointOfFieldPoint (gmBasePoint K x) :=
    congrArg finitePointOfFieldPoint (parameterMap_point K (-1) h₀ h₁)
  refine rawNegativeRank_le_of_perverse ι m n j h.lower h.upper (parameterMap K)
    (h.lisse _ (Or.inl rfl)) a hx ha ?_
  rw [← ha]
  exact outside_support (parameterMap K) _ h.upper.2 (h.lisse _ (Or.inr rfl)) a

/-- For all four cubic bidegrees the sharp total estimate costs eight per letter,
plus eight for the stalk at the identity. -/
theorem rawBetti_cubic_le_of_curve (m n : ℕ) (j : ℤ) (hd : m + n = 3)
    (h : RawCurveConditions K ι m n j) : rawBetti K ι m n j ≤ 8 * (j.natAbs + 4) := by
  have ht := (rawNegativeRank_le_iff_betti ι m n j).mp (rawNegativeRank_le_of_curve ι m n j h)
  rw [hd] at ht
  omega

/-- For fixed quartic degree the phase contributes no further negative rank
under the same geometric conditions. -/
theorem rawNegativeRank_quartic_le_of_curve (m n : ℕ) (j : ℤ) (hd : m + n = 4)
    (h : RawCurveConditions K ι m n j) : rawNegativeRank K ι m n j ≤ 16 := by
  simpa [hd] using rawNegativeRank_le_of_curve ι m n j h

/-- A cubic trace estimate uniform in the field under the curve conditions. -/
theorem norm_marginal_cubic_le_of_curve (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hd : m + n = 3) (h : RawCurveConditions K ι (max m n) (min m n) j) :
    ‖sumTrace ι (marginalTerms K ι m n j) 1‖ ≤ (32 + 12 * |(j : ℝ)|) / Real.sqrt q :=
  norm_marginal_cubic_le_of_betti ι hq m n j hd
    (rawBetti_cubic_le_of_curve ι _ _ _ (by omega) h)

end Parameter

/-! ## Katz rank inequalities and spectral multiplicities -/

/-
The integer formula used by the Euler calculation agrees exactly with
the polynomial obtained by summing the two rank recurrences.
-/
private lemma choose_three (a : ℕ) :
    ((a + 2).choose 3 : ℝ) = a * (a + 1 : ℝ) * (a + 2 : ℝ) / 6 := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_eq_factorial_mul_choose (a + 2) 3)
  rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.descFactorial_one,
    show Nat.factorial 3 = 6 by decide] at h
  push_cast at h
  linarith only [h]

/-- The integral rank formula in the normalization of the generator inequalities. -/
theorem rankBound_cast_eq (m n : ℕ) (j : ℤ) :
    (rankBound m n j : ℝ) = (m + 1 : ℝ) * (n + 1 : ℝ) *
      (|(j : ℝ)| + (m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) / 3) := by
  unfold rankBound
  push_cast
  rw [choose_three, choose_three, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  ring

/-- The rank of a simple object and of its product with each generator.
The two summands in each fusion rule are counted before taking the rank bound. -/
structure MellinFusionRanks where
  r : ℕ → ℕ → ℤ → ℝ
  left : ℕ → ℕ → ℤ → ℝ
  right : ℕ → ℤ → ℝ
  phase : ℤ → ℤ → ℝ
  unit : r 0 0 0 = 0
  phase_eq : ∀ j k, k = 1 ∨ k = -1 → phase j k = r 0 0 (j + k)
  left_zero : ∀ n j, left 0 n j = r 1 n j
  right_zero : ∀ j, right 0 j = r 0 1 j
  left_succ : ∀ m n j, left (m + 1) n j = r (m + 2) n j + r m n j
  right_succ : ∀ n j, right (n + 1) j = r 0 (n + 2) j + r 0 n j

/-- The generator inequalities with ranks and dimensions $(2,2),(2,2),(1,1)$.
Only products on the zero row are needed for the second generator. -/
structure MellinFusionRanks.Katz (R : MellinFusionRanks) : Prop where
  phase : ∀ j k, k = 1 ∨ k = -1 → R.phase j k ≤ 1 + R.r 0 0 j
  left : ∀ m n j, R.left m n j ≤ 2 * ((m + 1 : ℝ) * (n + 1 : ℝ)) + 2 * R.r m n j
  right : ∀ n j, R.right n j ≤ 2 * (n + 1 : ℝ) + 2 * R.r 0 n j

/-- Both phase directions start at the punctual unit. -/
theorem MellinFusionRanks.Katz.rank_phase {R : MellinFusionRanks} (h : R.Katz) (j : ℤ) :
    R.r 0 0 j ≤ |(j : ℝ)| := by
  induction j using Int.induction_on with
  | zero => simp [R.unit]
  | succ i ih =>
    have t := h.phase i 1 (Or.inl rfl)
    rw [R.phase_eq _ _ (Or.inl rfl)] at t
    push_cast at ih ⊢
    rw [abs_of_nonneg (by positivity)] at ih ⊢
    linarith
  | pred i ih =>
    have t := h.phase (-i) (-1) (Or.inr rfl)
    rw [R.phase_eq _ _ (Or.inr rfl), ← sub_eq_add_neg] at t
    push_cast at ih ⊢
    rw [abs_neg, abs_of_nonneg (by positivity)] at ih
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- Clebsch–Gordan summation of the Katz inequalities in both indices. -/
theorem MellinFusionRanks.Katz.rank_bound {R : MellinFusionRanks} (h : R.Katz)
    (m n : ℕ) (j : ℤ) : R.r m n j ≤ (rankBound m n j : ℝ) := by
  rw [rankBound_cast_eq]
  refine clebschGordan_rank_bound R.r h.rank_phase ?_ ?_ ?_ ?_ m n j
  · intro k
    have t := h.right 0 k
    rw [R.right_zero] at t
    norm_num at t
    linarith
  · intro a k
    have t := h.right (a + 1) k
    rw [R.right_succ] at t
    push_cast at t
    linarith
  · intro b k
    have t := h.left 0 b k
    rw [R.left_zero] at t
    norm_num at t
    linarith
  · intro a b k
    have t := h.left (a + 1) b k
    rw [R.left_succ] at t
    push_cast at t
    linarith

local notation "spec" => marginalSpectrum K ι

/-- A comparison with the positive part suffices. All negative multiplicities,
including any on the unit circle, are then bounded by the character dimension. -/
theorem negative_mass_le_of_positive_mass (m n : ℕ) (j : ℤ)
    (hp : ∑ z ∈ (spec m n j).support, max 0 (spec m n j z : ℝ) ≤ rankBound m n j) :
    ∑ z ∈ (spec m n j).support, max 0 (-(spec m n j z : ℝ)) ≤ dim₂ m n := by
  have h := congrArg (Int.cast : ℤ → ℝ) (marginalSpectrum_mass (K := K) ι m n j)
  push_cast at h
  let c := spec m n j
  have he : ∑ z ∈ c.support, max 0 (-(c z : ℝ)) =
      (∑ z ∈ c.support, max 0 (c z : ℝ)) - ∑ z ∈ c.support, (c z : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rcases le_total 0 (c z : ℝ) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_self]
    rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub]
  rw [he]
  unfold c
  linarith only [h, hp]

/-- Spectral comparison is a separate hypothesis from the middle-convolution
inequalities. It suffices to compare the positive multiplicities to generic rank. -/
theorem interior_negative_mass_le_of_katz {R : MellinFusionRanks} (h : R.Katz)
    (m n : ℕ) (j : ℤ)
    (hp : ∑ z ∈ (spec m n j).support, max 0 (spec m n j z : ℝ) ≤ R.r m n j) :
    2 * (∑ z ∈ (spec m n j).support with ‖z‖ < 1, max 0 (-(spec m n j z : ℝ))) ≤
      2 * marginalCost m n j * dim₂ m n := by
  refine le_trans (b := 2 * dim₂ m n) ?_ (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · refine mul_le_mul_of_nonneg_left (le_trans ?_ (negative_mass_le_of_positive_mass ι m n j
      (hp.trans (h.rank_bound m n j)))) (by norm_num)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ le_max_left _ _
  unfold marginalCost
  have : 0 ≤ (|(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) := by positivity
  linarith

section Realization

/-- A virtual trace formula over positive extension degrees. The positive summand
uses at most the generic rank. There is no bound on the size of the subtraction. -/
def MarginalTracePair (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (m n : ℕ) (j : ℤ) (r : ℝ) : Prop :=
  ∃ (a b : ℕ) (u : Fin a → ℂ) (v : Fin b → ℂ), (a : ℝ) ≤ r ∧
    ∀ i : ℕ, (-1 : ℂ) ^ (m + n + j.natAbs + 1) *
      ι (combinationPowerTrace (marginalTerms K ι m n j) (i + 1)) =
        ∑ x, u x ^ (i + 1) - ∑ y, v y ^ (i + 1)

private lemma test_polynomial {a b : ℕ} (u : Fin a → ℂ) (v : Fin b → ℂ) (c : ℂ →₀ ℤ)
    (h : ∀ i : ℕ, ∑ z ∈ c.support, (c z : ℂ) * z ^ (i + 1) =
      ∑ x, u x ^ (i + 1) - ∑ y, v y ^ (i + 1)) (p : Polynomial ℂ) :
    ∑ z ∈ c.support, (c z : ℂ) * (z * p.eval z) =
      ∑ x, u x * p.eval (u x) - ∑ y, v y * p.eval (v y) := by
  induction p using Polynomial.induction_on' with
  | add p t hp ht =>
    simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hp, ht]
    ring
  | monomial i d =>
    have e (z : ℂ) : z * ((Polynomial.monomial i d).eval z) = z ^ (i + 1) * d := by
      rw [Polynomial.eval_monomial, pow_succ]
      ring
    simp_rw [e, ← mul_assoc, ← Finset.sum_mul, h, sub_mul]

private lemma positive_le_card {a b : ℕ} (u : Fin a → ℂ) (v : Fin b → ℂ) (c : ℂ →₀ ℤ)
    (hz : ∀ z ∈ c.support, z ≠ 0)
    (h : ∀ i : ℕ, ∑ z ∈ c.support, (c z : ℂ) * z ^ (i + 1) =
      ∑ x, u x ^ (i + 1) - ∑ y, v y ^ (i + 1)) :
    ∑ z ∈ c.support, max 0 (c z : ℝ) ≤ (a : ℝ) := by
  classical
  let s := c.support ∪ Finset.univ.image u ∪ Finset.univ.image v
  let g (z : ℂ) : ℝ := if 0 < c z then 1 else 0
  let p := Lagrange.interpolate s id (fun z ↦ (g z : ℂ) / z)
  have ep (z : ℂ) (hs : z ∈ s) : z * p.eval z = (g z : ℂ) := by
    have e : p.eval z = (g z : ℂ) / z :=
      Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn hs
    rw [e]
    by_cases he : z = 0
    · have hc : c z = 0 := Finsupp.notMem_support_iff.mp fun t ↦ hz z t he
      rw [show g z = 0 by simp [g, hc], Complex.ofReal_zero, zero_div, mul_zero]
    exact mul_div_cancel₀ _ he
  have em (z : ℂ) : (c z : ℝ) * g z = max 0 (c z : ℝ) := by
    unfold g
    split
    · rename_i ht
      rw [mul_one, max_eq_right (by exact_mod_cast ht.le)]
    rename_i ht
    rw [mul_zero, max_eq_left (by exact_mod_cast not_lt.mp ht)]
  have e : ∑ z ∈ c.support, (c z : ℝ) * g z = ∑ x, g (u x) - ∑ y, g (v y) := by
    apply Complex.ofReal_injective
    push_cast
    rw [← show ∑ x, u x * p.eval (u x) = ∑ x, (g (u x) : ℂ) from
      Finset.sum_congr rfl fun x _ ↦ ep _ (by simp [s]),
      ← show ∑ y, v y * p.eval (v y) = ∑ y, (g (v y) : ℂ) from
        Finset.sum_congr rfl fun y _ ↦ ep _ (by simp [s]), ← test_polynomial u v c h p]
    exact Finset.sum_congr rfl fun z hz ↦ by rw [ep z (by simp [s, hz])]
  simp_rw [em] at e
  rw [e]
  refine (sub_le_self _ (Finset.sum_nonneg fun y _ ↦ ?_)).trans
    ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ ?_).trans_eq (by simp))
  all_goals unfold g; split <;> norm_num

/-- Recover the multiplicity estimate using positive powers alone, even when
the two lists of Frobenius eigenvalues overlap. -/
theorem MarginalTracePair.positive_mass (hq : q % 4 = 1) {m n : ℕ} {j : ℤ} {r : ℝ}
    (ht : MarginalTracePair K ι m n j r) :
    ∑ z ∈ (spec m n j).support, max 0 (spec m n j z : ℝ) ≤ r := by
  obtain ⟨a, b, u, v, hr, h⟩ := ht
  refine (positive_le_card u v _ (fun z hz ↦
    (marginalSpectrum_support ι hq m n j hz).1) ?_).trans hr
  intro i
  rw [← marginalSpectrum_powers, h]

end Realization

/-- The higher-degree rank input with an explicit geometric trace hypothesis.
The Katz inequalities alone concern generic rank. -/
theorem interior_negative_mass_le_of_tracePair (hq : q % 4 = 1)
    {R : MellinFusionRanks} (h : R.Katz) (m n : ℕ) (j : ℤ)
    (ht : MarginalTracePair K ι m n j (R.r m n j)) :
    2 * (∑ z ∈ (spec m n j).support with ‖z‖ < 1, max 0 (-(spec m n j z : ℝ))) ≤
      2 * marginalCost m n j * dim₂ m n :=
  interior_negative_mass_le_of_katz ι h m n j (ht.positive_mass ι hq)

/-- The cubic total Betti estimate and the higher-degree trace formula together
suffice for the rank half of the high-degree marginal estimate. -/
theorem remainingMixedHigh_of_even_sign_betti_and_katz (hq : q % 4 = 1)
    (ha : ∀ m n : ℕ, n ≤ m → 4 ≤ m + n →
      24 * (1 + (3 + 1)) * marginalCost m n 0 < Real.sqrt q →
      ∀ r : ℕ, 2 ≤ r → r ≤ max 8 (m + n + 1) →
        ∀ z ∈ (spec (2 * r) 0 0).support, ‖z‖ < 1)
    (hs : 24 * (1 + (3 + 1)) * 12 < Real.sqrt q → 0 ≤ spec 2 2 0 1)
    (hb : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → m + n = 3 → (n ≠ 0 ∨ j ≠ 0) →
      24 * (1 + (3 + 1)) * marginalCost m n j < Real.sqrt q →
        rawBetti K ι m n j ≤ 8 * (j.natAbs + 4))
    {R : MellinFusionRanks} (h : R.Katz)
    (ht : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 4 ≤ m + n →
      24 * (1 + (3 + 1)) * marginalCost m n j < Real.sqrt q →
        MarginalTracePair K ι m n j (R.r m n j)) :
    RemainingMixedHigh K ι 4 := by
  rw [show (4 : ℝ) = 3 + 1 by norm_num]
  refine remainingMixedHigh_of_even_sign_and_negRank ι hq zero_le_one ha hs ?_ ?_
  · intro m n j hn hj hd hh hq'
    exact cubic_rank_of_betti ι m n j hd (hb m n j hn hj hd hh hq')
  intro m n j hn hj hd hq'
  refine (interior_negative_mass_le_of_tracePair ι hq h m n j (ht m n j hn hj hd hq')).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (by unfold marginalCost; positivity)) (by positivity)

end Paley.Arithmetic.MellinMultConv
