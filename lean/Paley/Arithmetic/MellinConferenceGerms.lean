/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceCharts
public import Paley.Arithmetic.MellinParityAndKatzMonodromy
import all Paley.Arithmetic.MellinConferenceCharts
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import Mathlib.Tactic

/-!
Arithmetic simple germs on the affine line

Identify pure simple sheaves by their traces outside a bounded exceptional set.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

open Filter Topology MellinSheaf
attribute [local instance 1100] CategoryTheory.instOverClass

variable {ι : E →+* ℂ}

def Mean (f : ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f i) atTop (𝓝 x)

theorem Mean.of_diff {f g : ℕ → ℝ} {x : ℝ} (hf : Mean f x)
    (h : Tendsto (fun n ↦ g n - f n) atTop (𝓝 0)) : Mean g x := by
  have := HasMean.add (f := fun n ↦ g n - f n) (x := 0) (g := f) (y := x) h.cesaro hf
  simpa only [Mean, HasMean, sub_add_cancel, zero_add] using this

section Pair

variable {X : Scheme.{0}} [X.Over (Spec (CommRingCat.of K))] [IsAffine X]
  [LocallyOfFiniteType (X ↘ (Spec (CommRingCat.of K)))]
  [SmoothOfRelativeDimension 1 (X ↘ (Spec (CommRingCat.of K)))]
  [GeometricallyConnected (X ↘ (Spec (CommRingCat.of K)))]
  [IrreducibleSpace (X ↘ (Spec (CommRingCat.of K))).geometricFiber]
local notation "F" n:max => Scheme.Hom.fieldPoints (X ↘ pt) (L n)
local notation "Q" => Nat.card K

private lemma simple_pair {A B : WeilSheaf K 2 X}
    (ha : A.IsIrreducibleLisse) (hb : B.IsIrreducibleLisse)
    (wa : A.IsPunctuallyPureOfWeight ι 0) (wb : B.IsPunctuallyPureOfWeight ι 0) :
    ∃ c : ℤ, Mean (corr (MellinMultConv.values ι A) (MellinMultConv.values ι B)) c ∧
      (c ≠ 0 ↔ Nonempty (A ≅ B)) := by
  obtain ⟨c, hc, hl, -, hi⟩ := pair_freq ι ha hb wa wb
  have ht : Mean (fun i ↦ (powerEval i c).re) (c 1 : ℝ) := by
    simpa only [Mean, one_pow, div_one] using
      coefficient_mean c (z := 1) (by simp) (by simpa using hl)
  have hm : Mean (corr (MellinMultConv.values ι A) (MellinMultConv.values ι B)) (c 1 : ℝ) := by
    apply ht.of_diff
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have := (X ↘ pt).finite_fieldPoints (L i)
    let := Fintype.ofFinite (F i)
    rw [hc i hi.ne', corr, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      ← Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re,
      sub_self]
  refine ⟨c 1, hm, hi, fun ⟨e⟩ ↦ ?_⟩
  obtain ⟨a, h, he⟩ := pair_mean ι ha hb wa wb
  have hn := he.mpr (funext fun i ↦ funext fun y ↦ congrArg ι (traceFunction_eq_of_iso e i y))
  have e' : (c 1 : ℝ) = a := tendsto_nhds_unique hm h
  exact_mod_cast e'.symm ▸ hn

end Pair

section Common

variable (D : LisseOnDenseOpen K 2) {U : (affineLine K).Opens}
  (h : (U : Set (affineLine K)) ⊆ Set.range D.j)

def inc (h : (U : Set Y) ⊆ Set.range D.j) : U.toScheme ⟶ D.U :=
  IsOpenImmersion.lift D.j U.ι (by rwa [Scheme.Opens.range_ι])

theorem inc_eq : inc D h ≫ D.j = U.ι := IsOpenImmersion.lift_fac _ _ _

instance : IsOpenImmersion (inc D h) := by unfold inc; infer_instance

instance : (inc D h).IsOver pt :=
  ⟨by rw [← comp_over D.j pt, ← Category.assoc, inc_eq, comp_over]⟩

private theorem inc_qc : QuasiCompact (inc D h) := by
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType (Y ↘ pt)
  have : QuasiCompact (inc D h ≫ D.j) := by rw [inc_eq]; infer_instance
  exact QuasiCompact.of_comp _ D.j

def onOpen (h : (U : Set Y) ⊆ Set.range D.j) : WeilSheaf K 2 U.toScheme :=
  (upperStar (inc D h)).obj D.sheaf

theorem onOpen_values (n : ℕ) (x : (U.toScheme ↘ pt).fieldPoints (L n)) :
    (onOpen D h).traceFunction n x =
      values D n (AffineSpace.fieldPointsEquiv K (L n) (U.ι.mapFieldPoints _ x)) := by
  rw [onOpen, traceFunction_upperStar, values, affineLineTraceFunction, Equiv.symm_apply_apply]
  have eq : U.ι.mapFieldPoints (L n) x =
      D.j.mapFieldPoints _ ((inc D h).mapFieldPoints _ x) :=
    Subtype.ext (by simp only [Scheme.Hom.mapFieldPoints_coe, Category.assoc, inc_eq])
  rw [eq]
  exact (traceFunction_directImage_mapFieldPoints D.j D.sheaf n _).symm

end Common

section Negligible

omit [Fact (ringChar K ≠ 2)]

local notation "Q" => (Nat.card K : ℝ)

/-- A bounded number of exceptional coordinates on the entire tower. -/
def Sparse {R : Type*} [Zero R] (f : ∀ n, L n → R) : Prop :=
  ∃ d : ℕ, ∀ᶠ n in atTop, ∃ S : Finset (L n), S.card ≤ d ∧ ∀ t ∉ S, f n t = 0

theorem sparse_mean {f : ∀ n, L n → ℝ} (hs : Sparse (K := K) f) {C : ℝ}
    (h : ∀ n x, ‖f n x‖ ≤ C) :
    Tendsto (fun n ↦ (∑ t, f n t) / Q ^ n) atTop (𝓝 0) := by
  obtain ⟨d, hd⟩ := hs
  have hq : 1 < Q := by exact_mod_cast Finite.one_lt_card
  have hc := (norm_nonneg _).trans (h 0 0)
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (d : ℝ) * C)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt hq))
  filter_upwards [hd] with n hn
  obtain ⟨S, hs, hS⟩ := hn
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ Q ^ n),
    ← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx ↦ hS x hx)]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  refine (Finset.sum_le_sum (fun x _ ↦ h n x)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr

def coord (U : (Y).Opens) (n : ℕ) (x : (U.toScheme ↘ pt).fieldPoints (L n)) : L n :=
  AffineSpace.fieldPointsEquiv K (L n) (U.ι.mapFieldPoints _ x)

omit [Finite K] in
theorem coord_inj (U : (Y).Opens) (n : ℕ) : Function.Injective (coord U n) :=
  (AffineSpace.fieldPointsEquiv K (L n)).injective.comp U.ι.mapFieldPoints_injective

theorem off_open (U : (Y).Opens) (hd : Dense (U : Set Y)) :
    ∃ d : ℕ, ∀ n, ∃ S : Finset (L n), S.card ≤ d ∧ ∀ x, x ∉ S ↔ x ∈ Set.range (coord U n) := by
  classical
  have : SmoothOfRelativeDimension 1 (Y ↘ pt) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{1} pt
  let B := (finite_setOf_notMem_of_dense (k₀ := K) U.isOpen hd).toFinset
  let r (n : ℕ) (x : L n) := finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv K (L n)).symm x)
  refine ⟨∑ z ∈ B, (Y ↘ pt).degreeOver z.val, fun n ↦ ?_⟩
  let S := Finset.univ.filter fun x : L n ↦ r n x ∈ B
  refine ⟨S, ?_, fun x ↦ ?_⟩
  · rw [Finset.card_eq_sum_card_fiberwise (s := S) (f := r n)
      (t := B) fun y hy ↦ (Finset.mem_filter.mp hy).2]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    refine le_trans ?_ ((Y ↘ pt).card_fieldPoints_base_eq_le (L n) z.property)
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun p ↦
      ⟨(AffineSpace.fieldPointsEquiv K (L n)).symm p.val,
        congrArg Subtype.val (Finset.mem_filter.mp p.property).2⟩) fun p p' h ↦ ?_
    exact Subtype.ext ((AffineSpace.fieldPointsEquiv K (L n)).symm.injective
      (congrArg Subtype.val h))
  have he : x ∈ Set.range (coord U n) ↔
      (AffineSpace.fieldPointsEquiv K (L n)).symm x ∈ Set.range (U.ι.mapFieldPoints (L n)) := by
    simp only [Set.mem_range, coord, Equiv.eq_symm_apply]
  rw [he, Scheme.Hom.mem_range_mapFieldPoints_iff_of_isOpenImmersion, Scheme.Opens.range_ι]
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, B, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, not_not]
  rfl

end Negligible

local notation "Q" => (Nat.card K : ℝ)

omit [Fact (ringChar K ≠ 2)] in
theorem mean_open (U : (Y).Opens) (hd : Dense (U : Set Y)) (f : ∀ n, L n → ℝ)
    {C a : ℝ} (hc : ∀ n x, ‖f n x‖ ≤ C)
    (hm : Mean (fun n ↦ (∑ᶠ x, f n (coord U n x)) / Q ^ n) a) :
    Mean (fun n ↦ (∑ x, f n x) / Q ^ n) a := by
  classical
  let g (n : ℕ) := (Set.range (coord U n)).indicator (f n)
  have hsum (n : ℕ) : (∑ᶠ x, f n (coord U n x)) = ∑ x, g n x := by
    have := (U.toScheme ↘ pt).finite_fieldPoints (L n)
    let := Fintype.ofFinite ((U.toScheme ↘ pt).fieldPoints (L n))
    have he : Set.range (coord U n) = ↑(Finset.univ.image (coord U n)) := by simp
    unfold g
    rw [he, Finset.sum_indicator_subset _ (Finset.subset_univ _),
      Finset.sum_image (coord_inj U n).injOn, finsum_eq_sum_of_fintype]
  apply hm.of_diff
  simp_rw [hsum, ← sub_div, ← Finset.sum_sub_distrib]
  refine sparse_mean (K := K) ?_ (C := C) ?_
  · obtain ⟨d, h⟩ := off_open U hd
    refine ⟨d, Eventually.of_forall fun n ↦ ?_⟩
    obtain ⟨S, hs, hS⟩ := h n
    exact ⟨S, hs, fun x hx ↦ sub_eq_zero.mpr (Set.indicator_of_mem ((hS x).mp hx) _).symm⟩
  intro n x
  by_cases hx : x ∈ Set.range (coord U n)
  · rw [show g n x = f n x from Set.indicator_of_mem hx _, sub_self, norm_zero]
    exact (norm_nonneg _).trans (hc n x)
  rw [show g n x = 0 from Set.indicator_of_notMem hx _, sub_zero]
  exact hc n x

theorem uniform_values {D : W} (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    ∃ C : ℝ, ∀ n x, ‖ι (values D n x)‖ ≤ C := by
  obtain ⟨z, hz⟩ := (D.U ↘ pt).exists_mem_finitePoints
  exact ⟨_, NecklaceTwistedOrigin.uniform D hw ⟨z, hz⟩⟩

def pairing (ι : E →+* ℂ) (D P : W) (n : ℕ) (x : L n) : ℝ :=
  (ι (values D n x) * (starRingEnd ℂ) (ι (values P n x))).re

def gram (ι : E →+* ℂ) (D P : W) (n : ℕ) : ℝ := (∑ x, pairing ι D P n x) / Q ^ n

theorem uniform_pairing {D P : W} (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hp : P.sheaf.IsPunctuallyPureOfWeight ι 0) :
    ∃ C : ℝ, ∀ n x, ‖pairing ι D P n x‖ ≤ C := by
  obtain ⟨a, ha⟩ := uniform_values hd
  obtain ⟨b, hb⟩ := uniform_values hp
  refine ⟨a * b, fun n x ↦ ?_⟩
  rw [pairing, Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (ha n x) (hb n x) (norm_nonneg _) ((norm_nonneg _).trans (ha n x))

private lemma gram_open {D P : W} (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hp : P.sheaf.IsPunctuallyPureOfWeight ι 0)
    (U : (Y).Opens) (hu : Dense (U : Set Y))
    (h : (U : Set Y) ⊆ Set.range D.j) (h' : (U : Set Y) ⊆ Set.range P.j)
    {a : ℝ} (hm : Mean (corr (MellinMultConv.values ι (onOpen D h))
      (MellinMultConv.values ι (onOpen P h'))) a) :
    Mean (gram ι D P) a := by
  obtain ⟨C, hc⟩ := uniform_pairing hd hp
  refine mean_open U hu _ hc ?_
  unfold corr MellinMultConv.values at hm
  simpa only [onOpen_values, pairing, coord] using hm

/-- Isomorphism on the common open recovers the canonical sheaves, including at infinity. -/
theorem recover_both {D P : W} {U : (Y).Opens}
    {h : (U : Set Y) ⊆ Set.range D.j} {h' : (U : Set Y) ⊆ Set.range P.j}
    [IsDominant (inc D h)] [IsDominant (inc P h')]
    (e : onOpen D h ≅ onOpen P h') :
    Nonempty (D.directImage ≅ P.directImage) ∧ Nonempty (completion D ≅ completion P) := by
  have := inc_qc D h
  have := inc_qc P h'
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType (Y ↘ pt)
  constructor
  · obtain ⟨d⟩ := NecklaceLocalFourier.recover U.ι D.j (inc D h) (inc D h).denseRange
      (inc_eq D h) D.lisse e
    obtain ⟨p⟩ := NecklaceLocalFourier.recover U.ι P.j (inc P h') (inc P h').denseRange
      (inc_eq P h') P.lisse (Iso.refl _)
    exact ⟨d ≪≫ p.symm⟩
  obtain ⟨d⟩ := NecklaceLocalFourier.recover (U.ι ≫ chart K) (D.j ≫ chart K)
    (inc D h) (inc D h).denseRange (by rw [← Category.assoc, inc_eq]) D.lisse e
  obtain ⟨p⟩ := NecklaceLocalFourier.recover (U.ι ≫ chart K) (P.j ≫ chart K)
    (inc P h') (inc P h').denseRange (by rw [← Category.assoc, inc_eq]) P.lisse (Iso.refl _)
  exact ⟨d ≪≫ p.symm⟩

private lemma common_gram {D P : W}
    (sd : D.sheaf.IsIrreducibleLisse) (sp : P.sheaf.IsIrreducibleLisse)
    (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0) (hp : P.sheaf.IsPunctuallyPureOfWeight ι 0)
    (U : (Y).Opens) (hdU : Dense (U : Set Y))
    (h : (U : Set Y) ⊆ Set.range D.j) (h' : (U : Set Y) ⊆ Set.range P.j) :
    ∃ c : ℤ, Mean (gram ι D P) c ∧
      (c ≠ 0 → Nonempty (D.directImage ≅ P.directImage) ∧
        Nonempty (completion D ≅ completion P)) ∧ (D = P → c ≠ 0) := by
  have : Nonempty U.toScheme := hdU.nonempty.to_subtype
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType (Y ↘ pt)
  have : IsDominant (inc D h) :=
    ⟨(inc D h).isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant (inc P h') :=
    ⟨(inc P h').isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  let V : W := ⟨U, U.ι, _, isLisse_adicConstant K 2 _⟩
  have : IsAffine U.toScheme := V.isAffine
  have : SmoothOfRelativeDimension 1 (U.toScheme ↘ pt) := V.smoothOfRelativeDimension
  have : GeometricallyConnected (U.toScheme ↘ pt) := V.geometricallyConnected
  have : IrreducibleSpace (U.toScheme ↘ pt).geometricFiber := V.irreducibleSpace_geometricFiber
  obtain ⟨c, hm, hi⟩ := simple_pair (A := onOpen D h) (B := onOpen P h')
    (sd.upperStar_of_isDominant (inc D h)) (sp.upperStar_of_isDominant (inc P h'))
    (hd.upperStar (inc D h)) (hp.upperStar (inc P h'))
  refine ⟨c, gram_open hd hp U hdU h h' hm, fun hc ↦ ?_, fun e ↦ hi.mpr ?_⟩
  · exact recover_both (hi.mp hc).some
  exact ⟨eqToIso (by subst P; rfl)⟩

theorem gram_pair {D P : W}
    (sd : D.sheaf.IsIrreducibleLisse) (sp : P.sheaf.IsIrreducibleLisse)
    (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0) (hp : P.sheaf.IsPunctuallyPureOfWeight ι 0) :
    ∃ c : ℤ, Mean (gram ι D P) c ∧
      (c ≠ 0 → Nonempty (D.directImage ≅ P.directImage) ∧
        Nonempty (completion D ≅ completion P)) ∧ (D = P → c ≠ 0) :=
  common_gram sd sp hd hp (D.j.opensRange ⊓ P.j.opensRange)
    (D.j.denseRange.inter_of_isOpen_left P.j.denseRange D.j.isOpenMap.isOpen_range)
    Set.inter_subset_left Set.inter_subset_right

/-- The exceptional sets may vary with the extension. -/
theorem iso_of_sparse {D P : W}
    (sd : D.sheaf.IsIrreducibleLisse) (sp : P.sheaf.IsIrreducibleLisse)
    (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0) (hp : P.sheaf.IsPunctuallyPureOfWeight ι 0)
    (he : Sparse (K := K) fun n x ↦ values D n x - values P n x) :
    Nonempty (D.directImage ≅ P.directImage) ∧ Nonempty (completion D ≅ completion P) := by
  obtain ⟨c, hc, hi, -⟩ := gram_pair sd sp hd hp
  obtain ⟨d, hd', -, hn⟩ := gram_pair sd sd hd hd
  suffices h : Mean (gram ι D P) d by
    have hcd : (c : ℝ) = d := tendsto_nhds_unique hc h
    exact hi ((show c = d by exact_mod_cast hcd).symm ▸ hn rfl)
  apply hd'.of_diff
  obtain ⟨a, ha⟩ := uniform_pairing hd hp
  obtain ⟨b, hb⟩ := uniform_pairing hd hd
  simp_rw [gram, ← sub_div, ← Finset.sum_sub_distrib]
  refine sparse_mean (K := K) ?_ (C := a + b) fun n x ↦
    (norm_sub_le _ _).trans (add_le_add (ha n x) (hb n x))
  obtain ⟨d, hd⟩ := he
  refine ⟨d, ?_⟩
  filter_upwards [hd] with n h
  obtain ⟨S, hs, hS⟩ := h
  refine ⟨S, hs, fun x hx ↦ ?_⟩
  rw [pairing, pairing, sub_eq_zero.mp (hS x hx), sub_self]

theorem values_of_sparse {D P : W}
    (sd : D.sheaf.IsIrreducibleLisse) (sp : P.sheaf.IsIrreducibleLisse)
    (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0) (hp : P.sheaf.IsPunctuallyPureOfWeight ι 0)
    (he : Sparse (K := K) fun n x ↦ values D n x - values P n x) :
    values D = values P ∧ ∀ n, tr (atInfinity D) n = tr (atInfinity P) n := by
  obtain ⟨⟨e⟩, ⟨e'⟩⟩ := iso_of_sparse sd sp hd hp he
  constructor
  · exact funext fun n ↦ funext fun x ↦ traceFunction_eq_of_iso e _ _
  intro n
  rw [← at_zero_aux, ← at_zero_aux, traceFunction_eq_of_iso e']

theorem gram_self {D : W} (sd : D.sheaf.IsIrreducibleLisse)
    (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    ∃ c : ℕ, 0 < c ∧ Mean (gram ι D D) c := by
  obtain ⟨c, hc, -, hn⟩ := gram_pair sd sd hd hd
  have hnn : (0 : ℝ) ≤ (c : ℝ) := by
    refine ge_of_tendsto hc (Eventually.of_forall fun N ↦ ?_)
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro n _
    refine div_nonneg (Finset.sum_nonneg fun x _ ↦ ?_) (by positivity)
    rw [pairing, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact sq_nonneg _
  have hpos : 0 < c := lt_of_le_of_ne (by exact_mod_cast hnn) (hn rfl).symm
  refine ⟨c.toNat, by omega, ?_⟩
  rwa [← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]

theorem gram_distinct {D P : W}
    (sd : D.sheaf.IsIrreducibleLisse) (sp : P.sheaf.IsIrreducibleLisse)
    (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0) (hp : P.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hne : values D ≠ values P) : Mean (gram ι D P) 0 := by
  obtain ⟨c, hc, hi, -⟩ := gram_pair sd sp hd hp
  have hz : c = 0 := by
    by_contra h
    obtain ⟨e⟩ := (hi h).1
    exact hne (funext fun n ↦ funext fun x ↦ traceFunction_eq_of_iso e _ _)
  rwa [hz, Int.cast_zero] at hc

end

end Paley.Arithmetic.MellinByConference.Curve
