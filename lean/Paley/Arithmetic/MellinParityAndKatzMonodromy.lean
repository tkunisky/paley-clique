/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinEvenAxisAndCrossSign
public import Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinEvenAxisAndCrossSign
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinCubicGoodTwistExclusion
import all Paley.Arithmetic.MellinCubicCharThreeAndIntegralWeights
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.GeneralKummerAndMellinSheaf
import all Paley.Arithmetic.MellinDegreeFourAndOpen
import all Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.LegendreIrreducibility
import WeilConjectures.WeilSheaf.DualIrreducible
import WeilConjectures.WeilSheaf.TateTwistCohomology
import WeilConjectures.WeilSheaf.LisseFiltration
import WeilConjectures.WeilSheaf.TraceFunctionVanishing
import WeilConjectures.ZetaLinearAlgebra.FrobeniusModule.WeightGap

/-!
# Mellin fourth moments over square and nonsquare fields

Write `x` and `y` for the signed Mellin sums at a character and its quadratic twist.
We compare the spectral coefficients at one for the fourth axis and the cross term.
The comparison removes the cross condition from the all-degree parity criterion.

If the mean of `(x² - y²)²` tends to zero along the extension tower, Parseval
and integral weights bound its unnormalized sum independently of the extension.
The key step is a gap for the energy of a difference of Weil traces.
Nonnegative weights must cancel at every closed point.
In weight minus one, orthogonality of simple lisse traces forces cancellation
on a dense open, leaving only finitely many points.
Lower weights already give the required bound.

We then work on extensions whose degrees are multiples of four.
For each character the two Frobenius roots have moduli that are inverse powers
of the square root of the field size.
A congruence modulo eight excludes opposite nonzero sums of the unit roots
when the two squared sums agree.
A uniformly bounded total discrepancy would therefore force the mean of
`(x - y)²` to tend to zero, whereas the second moments give two.

We also separate the geometric kernel from its quadratic twist and show that
no nontrivial dilation preserves its extension by zero.
These statements do not identify the convolution monodromy group.
The remaining parity problem includes the possibility of fourth moment three.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry CategoryTheory Limits WeilSheaf
open scoped ProEtale

namespace Paley.Arithmetic.MellinMultConv

open Filter Topology FiniteField MellinSheaf MellinModTwoEuler NecklaceSealing
open QuadraticKummer LegendreSymPower

attribute [local instance] extensionFintype extensionDecidableEq
attribute [local instance 1100] CategoryTheory.instOverClass

local notation "E" => PadicAlgCl 2
local notation "pt" k:max => Spec (CommRingCat.of k)

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

local notation "q" => Fintype.card K
local notation "L" n:max => galoisExtension K n
local notation "G" => gmScheme K

section Orthogonality

omit [Fintype K]
variable [Finite K]

open ProEtale MonoidalCategory Functor.LaxMonoidal

variable {X : Scheme.{0}} [X.Over (pt K)]
local notation "π₀" => X ↘ pt K
local notation "W" => WeilSheaf K 2 X
local notation "P" => ProEtaleWeilSheaf K 2 X

omit [Fact (ringChar K ≠ 2)] in
private lemma transpose_weil (A B D : P)
    (i : D ⟶ ProEtaleWeilSheaf.ihom K 2 X A B) (hi : i ≠ 0) :
    ∃ f : A ⟶ ProEtaleWeilSheaf.ihom K 2 X D B, f ≠ 0 := by
  let T := Mod.transpose i.hom.f
  let R := ((π₀).geometricGaloisFrobenius.asIso.inv)_*[WeilCoefficients.{0} 2]
  have hφ : D.str.inv.hom ≫ D.str.hom.hom = 𝟙 _ := congrArg Mod.Hom.hom D.str.inv_hom_id
  have hE := ProEtaleWeilSheaf.ihom_evaluation_str D B
  have he := congrArg ((R.obj _ ◁ D.str.inv.hom) ≫ ·) hE
  erw [tensorHom_def', Category.assoc] at he
  erw [← MonoidalCategory.whiskerLeft_comp_assoc, hφ] at he
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at he
  have ht := Functor.LaxBraided.whiskerRight_evaluation_comm_of_transpose R
    (Mod.uncurryHom_transpose i.hom.f) (congrArg Mod.Hom.hom i.hom.h)
    hφ (ProEtaleWeilSheaf.ihom_evaluation_str A B) he
  refine ⟨ObjectProperty.homMk ⟨T, Mod.uncurryHom_injective ht⟩, fun h ↦ hi ?_⟩
  have hz : T = 0 := congrArg (fun f ↦ f.hom.f) h
  exact ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
    ((Mod.transpose_eq_zero_iff _).mp hz))

variable [LocallyOfFiniteType (X ↘ pt K)] [QuasiCompact (X ↘ pt K)]

private lemma fixed_hom (A B : W) (hA : A.IsLisse)
    (h : ((A.dual hA).tensorObj B hA.dual).globalSections.frobeniusEnd.HasEigenvalue 1) :
    ∃ f : A ⟶ B, f ≠ 0 := by
  let T := (A.dual hA).tensorObj B hA.dual
  obtain ⟨a, ha⟩ := h.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at ha
  let C := adicConstant K 2 X
  have hc : C.constantTwist 1 ≅ C :=
    ObjectProperty.isoMk _ (ProEtaleWeilSheaf.constantTwistOneObjIso C.obj)
  obtain ⟨e⟩ := nonempty_iso_dual_dual A hA
  let u : T.obj ≅ ProEtaleWeilSheaf.ihom K 2 X A.obj B.obj :=
    ProEtaleWeilSheaf.ihomMapIsoLeft ((ObjectProperty.ι _).mapIso e) _
  let g := homOfGlobalSection T 1 a ha.1
  have hg : g ≠ 0 := homOfGlobalSection_ne_zero T 1 a ha.1 ha.2
  have h' : (hc.inv ≫ g).hom ≫ u.hom ≠ 0 := by
    intro hz
    have hz := (cancel_mono u.hom).mp (hz.trans zero_comp.symm)
    exact hg (by
      rw [← cancel_epi hc.inv, comp_zero]
      exact ObjectProperty.hom_ext _ hz)
  obtain ⟨f, hf⟩ := transpose_weil A.obj B.obj C.obj _ h'
  let v := ProEtaleWeilSheaf.ihomAdicConstantIso B.obj
  refine ⟨ObjectProperty.homMk (f ≫ v.hom), fun hz ↦ hf ?_⟩
  have hh : f ≫ v.hom = 0 := congrArg (fun j ↦ j.hom) hz
  exact (cancel_mono v.hom).mp (hh.trans zero_comp.symm)

variable [IrreducibleSpace (X ↘ pt K).geometricFiber]

omit [QuasiCompact (X ↘ pt K)] in
private lemma schur_iso {A B : W} (ha : A.IsIrreducibleLisse) (hb : B.IsIrreducibleLisse)
    (f : A ⟶ B) (hf : f ≠ 0) : Nonempty (A ≅ B) := by
  have hm : Mono f := by
    rcases ha.2.2 _ (kernel.ι f) inferInstance (ha.1.kernel hb.1 f) with h | h
    · exact Preadditive.mono_of_kernel_zero (h.eq_of_src _ _)
    exact absurd (by rw [← cancel_epi (kernel.ι f), kernel.condition, comp_zero]) hf
  have : IsIso f := (hb.2.2 _ f hm ha.1).resolve_left ha.2.1
  exact ⟨asIso f⟩

variable [IsAffine X] [SmoothOfRelativeDimension 1 (X ↘ pt K)]

omit [IrreducibleSpace (X ↘ pt K).geometricFiber] in
private lemma top_fixed {F : W} (hF : F.IsLisse)
    (h : ((F.dual hF).compactlySupportedCohomology 2).frobeniusEnd.HasEigenvalue
      (Nat.card K : E)) : F.globalSections.frobeniusEnd.HasEigenvalue 1 := by
  obtain ⟨p, hp, he⟩ :=
    exists_isPerfPair_compactlySupportedCohomology_dual_mul 1 _ hF.dual 2 0 (by decide)
  obtain ⟨e⟩ := nonempty_iso_dual_dual F hF
  have hx := FrobeniusModule.hasEigenvalue_div_of_dual
    (D := ((F.dual hF).dual hF.dual).cohomology 0)
    p.flip.toPerfPair (Nat.card K : E) (fun a b ↦ by simpa using he b a) h
  have hz := hx.1
  rw [div_self hz] at hx
  exact (cohomologyZeroEquiv F).hasEigenvalue
    ((cohomologyEquivOfIso e.symm 0).hasEigenvalue hx.2)

end Orthogonality

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma trace_freq (V : FrobeniusModule.{1} E) (b : ℂ) :
    ∃ c : ℂ →₀ ℤ, (∀ n, powerEval n c =
      ι (LinearMap.trace E _ (V.frobeniusEnd ^ n)) / b ^ n) ∧
      ∀ z ∈ c.support, ∃ a, V.frobeniusEnd.HasEigenvalue a ∧ ι a / b = z := by
  suffices ∀ s : Multiset E, ∃ c : ℂ →₀ ℤ,
      (∀ n : ℕ, powerEval n c = ι ((s.map (· ^ n)).sum) / b ^ n) ∧
      ∀ z ∈ c.support, ∃ a ∈ s, ι a / b = z by
    obtain ⟨c, hc, hs⟩ := this V.frobeniusEnd.charpoly.roots
    refine ⟨c, fun n ↦ by rw [hc, LinearMap.trace_pow_eq_sum_pow_roots_charpoly], ?_⟩
    intro z hz
    obtain ⟨a, ha, he⟩ := hs z hz
    exact ⟨a, (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      (Polynomial.isRoot_of_mem_roots ha), he⟩
  intro s
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨c, hc, hs⟩ := ih
    refine ⟨Finsupp.single (ι a / b) 1 + c, fun n ↦ ?_, fun z hz ↦ ?_⟩
    · rw [map_add, hc]
      have h : powerEval n (Finsupp.single (ι a / b) 1) = (ι a / b) ^ n := by
        change (Finsupp.single (ι a / b) (1 : ℤ)).sum (fun w d ↦ (d : ℂ) * w ^ n) = _
        rw [Finsupp.sum_single_index (by simp), Int.cast_one, one_mul]
      simp [h, div_pow, add_div]
    rcases Finset.mem_union.mp (Finsupp.support_add hz) with h | h
    · exact ⟨a, Multiset.mem_cons_self _ _, (Finset.mem_singleton.mp
        (Finsupp.support_single_subset h)).symm⟩
    obtain ⟨x, hx, rfl⟩ := hs z h
    exact ⟨x, Multiset.mem_cons_of_mem hx, rfl⟩

section Curve

omit [Fintype K]
variable [Finite K] {X : Scheme.{0}} [X.Over (pt K)] [IsAffine X]
  [LocallyOfFiniteType (X ↘ pt K)] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
  [GeometricallyConnected (X ↘ pt K)]

local notation "π₀" => X ↘ pt K
local notation "W" => WeilSheaf K 2 X
local notation "Q" => Nat.card K
local notation "Y" n:max => Scheme.Hom.fieldPoints (X ↘ pt K) (galoisExtension K n)

private lemma curve_trace (F : W) (hl : F.IsLisse) {n : ℕ} (hn : n ≠ 0) :
    ∑ᶠ y, F.traceFunction n y =
      LinearMap.trace E _ ((F.compactlySupportedCohomology 2).frobeniusEnd ^ n) -
      LinearMap.trace E _ ((F.compactlySupportedCohomology 1).frobeniusEnd ^ n) := by
  have h := WeilComplex.sum_trace_compactlySupportedCohomology_eq_sum_traceFunction
    (WeilSheaf.toComplex.obj F) hn
  change (∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace E _
    ((F.compactlySupportedCohomology i).frobeniusEnd ^ n)) = _ at h
  simp_rw [WeilComplex.traceFunction_toComplex] at h
  rw [← h, finsum_eq_sum_of_support_subset _ (s := {1, 2})]
  · simp [sub_eq_neg_add]
  intro i hi
  by_contra h
  have := F.subsingleton_compactlySupportedCohomology_of_notMem hl h
  exact hi (by simp only [LinearMap.trace_eq_zero_of_subsingleton, smul_zero])

private lemma curve_freq {F : W} (hl : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι 0) :
    ∃ c : ℂ →₀ ℤ, (∀ n : ℕ, n ≠ 0 →
      powerEval n c = ι (∑ᶠ y, F.traceFunction n y) / (Q : ℂ) ^ n) ∧
      (∀ z ∈ c.support, ‖z‖ ≤ 1) ∧
      ∀ z ∈ c.support, 1 < Real.sqrt Q * ‖z‖ →
        ∃ a, (F.compactlySupportedCohomology 2).frobeniusEnd.HasEigenvalue a ∧
          ι a / (Q : ℂ) = z := by
  obtain ⟨c, hc, sc⟩ := trace_freq ι (F.compactlySupportedCohomology 2) Q
  obtain ⟨d, hd, sd⟩ := trace_freq ι (F.compactlySupportedCohomology 1) Q
  have hpos : 0 < Q := Nat.card_pos
  have h₁ := ((WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr hw.isMixedOfWeightsAtMost
    ).hasWeightsAtMostOver_compactlySupportedCohomology 1
  have h₂ := isPureOfWeightOver_compactlySupportedCohomology_two ι F hl hw
  have hq : 1 < (Q : ℝ) := by exact_mod_cast Finite.one_lt_card
  have hs : 1 < Real.sqrt Q := (Real.lt_sqrt (by norm_num)).mpr (by rwa [one_pow])
  have h (z : ℂ) (hz : z ∈ d.support) : Real.sqrt Q * ‖z‖ ≤ 1 := by
    obtain ⟨a, ha, rfl⟩ := sd z hz
    have ht : ‖ι a‖ ≤ Real.sqrt Q := by simpa [Real.sqrt_eq_rpow] using h₁ a ha
    rw [norm_div, Complex.norm_natCast, ← mul_div_assoc, div_le_one (by positivity)]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (Real.mul_self_sqrt
      (by positivity))
  refine ⟨c - d, fun n hn ↦ ?_, fun z hz ↦ ?_, fun z hz hu ↦ ?_⟩
  · rw [map_sub, hc, hd, curve_trace F hl hn, map_sub, sub_div]
  · rcases Finset.mem_union.mp (Finsupp.support_sub hz) with hz | hz
    · obtain ⟨a, ha, rfl⟩ := sc z hz
      rw [norm_div, h₂ a ha, Complex.norm_natCast]
      norm_num [Nat.card_pos.ne']
    exact le_trans (le_mul_of_one_le_left (norm_nonneg _) hs.le) (h z hz)
  exact sc z ((Finset.mem_union.mp (Finsupp.support_sub hz)).resolve_right
    fun hh ↦ hu.not_ge (h z hh))

private abbrev Values (K : Type) [Field K] [Finite K] (X : Scheme.{0}) [X.Over (pt K)] :=
  ∀ n : ℕ, Scheme.Hom.fieldPoints (X ↘ pt K) (galoisExtension K n) → ℂ

private def values (A : W) : Values K X := fun n y ↦ ι (A.traceFunction n y)

private def corr (u v : Values K X) (n : ℕ) : ℝ :=
  (∑ᶠ y, (u n y * (starRingEnd ℂ) (v n y)).re) / (Q : ℝ) ^ n

omit [Fact (ringChar K ≠ 2)] [IsAffine X] [LocallyOfFiniteType (X ↘ pt K)]
  [SmoothOfRelativeDimension 1 (X ↘ pt K)] [GeometricallyConnected (X ↘ pt K)] in
private lemma corr_self (u : Values K X) (n : ℕ) :
    corr u u n = (∑ᶠ y, ‖u n y‖ ^ 2) / (Q : ℝ) ^ n := by
  simp only [corr, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

variable [IrreducibleSpace (X ↘ pt K).geometricFiber]

private lemma pair_freq {A B : W} (ha : A.IsIrreducibleLisse) (hb : B.IsIrreducibleLisse)
    (wa : A.IsPunctuallyPureOfWeight ι 0) (wb : B.IsPunctuallyPureOfWeight ι 0) :
    ∃ c : ℂ →₀ ℤ,
      (∀ n : ℕ, n ≠ 0 → powerEval n c =
        (∑ᶠ y, values ι A n y * (starRingEnd ℂ) (values ι B n y)) / (Q : ℂ) ^ n) ∧
      (∀ z ∈ c.support, ‖z‖ ≤ 1) ∧
      (∀ z ∈ c.support, 1 < Real.sqrt Q * ‖z‖ → ‖z‖ = 1) ∧
      (c 1 ≠ 0 → Nonempty (A ≅ B)) := by
  let T := (A.dual ha.1).tensorObj B (show A.IsLisse from ha.1).dual
  have hl : T.IsLisse := (show A.IsLisse from ha.1).dual.tensorObj hb.1
  have hw : T.IsPunctuallyPureOfWeight ι 0 := by
    simpa only [neg_zero, zero_add] using IsPunctuallyPureOfWeight.tensorObj
      (show A.IsLisse from ha.1).dual (wa.dual ha.1) wb
  have hd : (T.dual hl).IsPunctuallyPureOfWeight ι 0 := by simpa using hw.dual hl
  have hpos : 0 < Q := Nat.card_pos
  obtain ⟨c, hc, hle, hs⟩ := curve_freq ι hl.dual hd
  refine ⟨c, fun n hn ↦ ?_, hle, fun z hz hu ↦ ?_, fun h ↦ ?_⟩
  · have := (π₀).finite_fieldPoints (L n)
    let := Fintype.ofFinite (Y n)
    rw [hc n hn, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    rw [map_traceFunction_dual hl hw]
    simp only [T, traceFunction_tensorObj, map_mul, map_traceFunction_dual ha.1 wa,
      starRingEnd_self_apply, values, mul_comm]
  · obtain ⟨a, he, rfl⟩ := hs z hz hu
    have ht := isPureOfWeightOver_compactlySupportedCohomology_two ι _ hl.dual hd a he
    rw [norm_div, ht, Complex.norm_natCast]
    norm_num [Nat.card_pos.ne']
  have hq : 1 < (Q : ℝ) := by exact_mod_cast Finite.one_lt_card
  obtain ⟨a, he, hu⟩ := hs 1 (Finsupp.mem_support_iff.mpr h)
    (by rw [norm_one, mul_one]; exact (Real.lt_sqrt (by norm_num)).mpr (by rwa [one_pow]))
  have heq : a = Q := ι.injective (by
    rw [map_natCast]
    exact (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hpos.ne' : (Q : ℂ) ≠ 0)).mp hu)
  subst a
  obtain ⟨f, hf⟩ := fixed_hom A B ha.1 (top_fixed hl he)
  exact schur_iso ha hb f hf

private lemma pair_mean {A B : W} (ha : A.IsIrreducibleLisse) (hb : B.IsIrreducibleLisse)
    (wa : A.IsPunctuallyPureOfWeight ι 0) (wb : B.IsPunctuallyPureOfWeight ι 0) :
    ∃ a : ℝ, HasMean (corr (values ι A) (values ι B)) a ∧
      (a ≠ 0 ↔ values ι A = values ι B) := by
  have hpos : 0 < Q := Nat.card_pos
  obtain ⟨c, hc, hl, hu, he⟩ := pair_freq ι ha hb wa wb
  have ht : HasMean (fun i ↦ (powerEval i c).re) (c 1 : ℝ) := by
    simpa only [HasMean, one_pow, div_one] using
      coefficient_mean c (z := 1) (by simp) (by simpa using hl)
  have hm : HasMean (corr (values ι A) (values ι B)) (c 1 : ℝ) := by
    have hd : Tendsto (fun i ↦ corr (values ι A) (values ι B) i - (powerEval i c).re)
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with i hi
      have := (π₀).finite_fieldPoints (L i)
      let := Fintype.ofFinite (Y i)
      rw [hc i hi.ne', corr, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
        ← Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re,
        sub_self]
    simpa only [sub_add_cancel, zero_add] using HasMean.add hd.cesaro ht
  refine ⟨_, hm, fun h ↦ ?_, fun h hn ↦ ?_⟩
  · obtain ⟨e⟩ := he (by exact_mod_cast h)
    exact funext fun i ↦ funext fun y ↦ congrArg ι (traceFunction_eq_of_iso e i y)
  have hf (i : ℕ) (hi : i ≠ 0) :
      powerEval i c = ((A.traceEnergy ι i : ℂ) / (Q : ℂ) ^ i) := by
    have := (π₀).finite_fieldPoints (L i)
    let := Fintype.ofFinite (Y i)
    rw [hc i hi, ← h, traceEnergy, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    simp only [values, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
  have hs (z : ℂ) (hz : z ∈ c.support) : ‖z‖ ≤ 1 / Real.sqrt Q := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    by_contra! hh
    have hz' := hu z hz hh
    have hp := positive_leading c (fun i ↦ A.traceEnergy ι i / (Q : ℝ) ^ i) (by
      filter_upwards [eventually_gt_atTop 0] with i hi
      exact ⟨by simp [hf i hi.ne'], div_nonneg (traceEnergy_nonneg _ _ _) (by positivity)⟩)
      (show 0 < ‖z‖ by rw [hz']; norm_num) (by rwa [hz'])
    rw [hz', Complex.ofReal_one, hn, abs_nonpos_iff] at hp
    exact Finsupp.mem_support_iff.mp hz (by exact_mod_cast hp)
  let C := ∑ z ∈ c.support, ‖(c z : ℂ)‖
  suffices (0 : ℝ) ≤ 1 / 2 - 1 by norm_num at this
  refine le_sub_one_of_traceEnergy_le ι A ha.2.1 ha.1 wa (C := C + 1)
    (by unfold C; positivity) fun n hn ↦ ?_
  have hn' := hf n (by omega)
  have hb : ‖powerEval n c‖ ≤ C * (1 / Real.sqrt Q) ^ n := by
    refine (norm_sum_le c.support (fun z ↦ (c z : ℂ) * z ^ n)).trans ?_
    unfold C
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    rw [norm_mul, norm_pow]
    gcongr
    exact hs z hz
  rw [hn', norm_div, Complex.norm_of_nonneg (traceEnergy_nonneg _ _ _), norm_pow,
    Complex.norm_natCast, div_le_iff₀ (by positivity), mul_assoc, ← mul_pow,
    one_div, inv_mul_eq_div, Real.div_sqrt] at hb
  rw [mul_comm (n : ℝ), Real.rpow_mul_natCast (by positivity), ← Real.sqrt_eq_rpow]
  exact hb.trans (by gcongr; linarith)

private def simples (K : Type) [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
    (X : Scheme.{0}) [X.Over (pt K)] : Set (Values K X) :=
  {f | ∃ A : WeilSheaf K 2 X, A.IsIrreducibleLisse ∧ A.IsPunctuallyPureOfWeight ι 0 ∧
    values ι A = f}

omit [IsAffine X] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
  [GeometricallyConnected (X ↘ pt K)] [IrreducibleSpace (X ↘ pt K).geometricFiber] in
private lemma values_add {A B : W} (i : A ⟶ B) [Mono i] :
    values ι B = values ι A + values ι (cokernel i) := by
  funext n y
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i)
    inferInstance inferInstance
  simp only [values, Pi.add_apply, traceFunction_eq_trace, ← map_add]
  exact congrArg ι (LegendreIrred.trace_exact hs _ _).symm

omit [IsAffine X] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
  [GeometricallyConnected (X ↘ pt K)] [IrreducibleSpace (X ↘ pt K).geometricFiber] in
private lemma values_mem [QuasiCompact (X ↘ pt K)] {A : W} (hl : A.IsLisse)
    (hw : A.IsPunctuallyPureOfWeight ι 0) :
    values ι A ∈ Submodule.span ℝ (simples ι K X) := by
  obtain ⟨n, H, φ, h₀, ⟨e⟩, hm, -, hi⟩ := hl.exists_filtration_isIrreducibleLisse
  have he : values ι A = values ι (H (Fin.last n)) :=
    funext fun i ↦ funext fun y ↦ congrArg ι (traceFunction_eq_of_iso e.symm i y)
  suffices ∀ j : Fin (n + 1), (H j).IsPunctuallyPureOfWeight ι 0 →
      values ι (H j) ∈ Submodule.span ℝ (simples ι K X) by
    rw [he]
    exact this _ (hw.of_mono e.hom)
  intro j
  induction j using Fin.induction with
  | zero =>
    intro _
    have hz : values ι (H 0) = 0 := by
      funext i y
      simp [values, traceFunction_eq_zero_of_isZero _ h₀]
    rw [hz]
    exact Submodule.zero_mem _
  | succ j ih =>
    intro h
    have := hm j
    rw [values_add ι (φ j)]
    exact Submodule.add_mem _ (ih (h.of_mono (φ j))) (Submodule.subset_span
      ⟨_, hi j, h.of_epi (cokernel.π (φ j)), rfl⟩)

omit [Fact (ringChar K ≠ 2)] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
  [GeometricallyConnected (X ↘ pt K)] [IrreducibleSpace (X ↘ pt K).geometricFiber] in
private lemma corr_ineq (u v : Values K X) (n : ℕ) (t : ℝ) :
    2 * t * corr u v n ≤ t ^ 2 * corr u u n + corr v v n := by
  have : Finite (L n) := Module.finite_of_finite K
  have := (π₀).finite_fieldPoints (L n)
  let := Fintype.ofFinite (Y n)
  rw [corr_self, corr_self, corr, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  nlinarith only [sq_nonneg (t * (u n y).re - (v n y).re),
    sq_nonneg (t * (u n y).im - (v n y).im)]

private lemma span_zero {f : Values K X} (hf : f ∈ Submodule.span ℝ (simples ι K X))
    (ht : Tendsto (corr f f) atTop (𝓝 0)) : f = 0 := by
  classical
  obtain ⟨d, s, hs, -, hd⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hf
  suffices ∀ u ∈ s, d u = 0 by
    rw [← hd]
    exact Finset.sum_eq_zero fun u hu ↦ by rw [this u hu, zero_smul]
  intro u hu
  obtain ⟨B, hb, wb, eu⟩ := hs hu
  have h (v : Values K X) (hv : v ∈ s) :
      ∃ a, HasMean (corr v u) a ∧ (a ≠ 0 ↔ v = u) := by
    obtain ⟨A, ha, wa, ev⟩ := hs hv
    rw [← eu, ← ev]
    exact pair_mean ι ha hb wa wb
  choose! a ha hne using h
  have hsum : HasMean (corr f u) (∑ v ∈ s, d v * a v) := by
    have e (n : ℕ) : corr f u n = ∑ v ∈ s, d v * corr v u n := by
      have : Finite (L n) := Module.finite_of_finite K
      have := (π₀).finite_fieldPoints (L n)
      let := Fintype.ofFinite (Y n)
      rw [← hd]
      simp only [corr, finsum_eq_sum_of_fintype, Finset.sum_apply, Pi.smul_apply,
        Complex.real_smul, Finset.sum_mul, mul_assoc, Complex.re_sum, Complex.re_ofReal_mul,
        ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
      rw [Finset.sum_comm]
    have h' := tendsto_finsetSum s fun v hv ↦ (ha v hv).scale (d v)
    refine h'.congr fun n ↦ ?_
    simp only [e, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem u hu (fun v hv h ↦
    mul_eq_zero.mpr (.inr (not_ne_iff.mp (mt (hne v hv).mp h))))] at hsum
  have hb' (t : ℝ) : 2 * t * (d u * a u) ≤ a u := by
    have h₀ : HasMean (corr f f) 0 := ht.cesaro
    simpa using mean_le (hsum.scale (2 * t)) ((h₀.scale (t ^ 2)).add (ha u hu))
      (Eventually.of_forall fun n ↦ corr_ineq f u n t)
  have hn := (hne u hu).mpr rfl
  by_contra hdu
  have hp := mul_ne_zero hdu hn
  have hl := hb' ((a u + 1) / (d u * a u) / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), div_mul_cancel₀ _ hp] at hl
  linarith

end Curve

private lemma vanish_freq {c : ℂ →₀ ℤ} (hc : ∀ z ∈ c.support, 1 ≤ ‖z‖)
    (ht : Tendsto (fun i ↦ ‖powerEval i c‖) atTop (𝓝 0)) : c = 0 := by
  by_contra hn
  obtain ⟨z, hz, hm⟩ := Finset.exists_max_image c.support (‖·‖)
    (Finsupp.support_nonempty_iff.mpr hn)
  have hd : Tendsto (fun i ↦ powerEval i c / z ^ i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) ht
    rw [norm_div, norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (hc z hz))
  have hh : Tendsto (fun i ↦ (powerEval i c / z ^ i).re) atTop (𝓝 0) :=
    (Complex.continuous_re.tendsto _).comp hd
  have he := tendsto_nhds_unique (coefficient_mean c (zero_lt_one.trans_le (hc z hz)) hm)
    hh.cesaro
  exact Finsupp.mem_support_iff.mp hz (by exact_mod_cast he)

section Torus

omit [Fintype K]
variable [Finite K]
local notation "π₀" => G ↘ pt K
local notation "W" => WeilSheaf K 2 G
local notation "V₀" => Values K (gmScheme K)
local notation "Q" => Nat.card K
local notation "Y" n:max => Scheme.Hom.fieldPoints (gmScheme K ↘ pt K) (galoisExtension K n)

attribute [local instance] torus_smooth gm_dense

private lemma torus_rank (A : W) :
    ∃ C : ℕ, ∀ x, Module.finrank E (A.stalk x).carrier ≤ C := by
  classical
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  obtain ⟨U, hd, hl⟩ := exists_dense_isLisse_upperStar A
  obtain ⟨N, hN⟩ := hl.exists_forall_finrank_stalk_le
  let s := (finite_setOf_notMem_of_dense (k₀ := K) U.isOpen hd).toFinset
  let r (x : (G).finitePoints) := Module.finrank E (A.stalk x).carrier
  refine ⟨max N (s.sup r), fun x ↦ ?_⟩
  by_cases hx : x.val ∈ Set.range U.ι.base
  · obtain ⟨y, hy⟩ := hx
    have hy' : y ∈ U.toScheme.finitePoints :=
      Scheme.Hom.mem_finitePoints_of_isOpenImmersion U.ι (hy ▸ x.property)
    have h := hN ⟨y, hy'⟩
    rw [finrank_stalk_upperStar] at h
    change r (U.ι.mapFinitePoints ⟨y, hy'⟩) ≤ N at h
    rw [show U.ι.mapFinitePoints ⟨y, hy'⟩ = x from Subtype.ext hy] at h
    exact h.trans (le_max_left _ _)
  rw [Scheme.Opens.range_ι] at hx
  exact le_max_of_le_right (Finset.le_sup (f := r) (Set.Finite.mem_toFinset _ |>.mpr hx))

private def restrictValues (U : (G).Opens) (f : V₀) : Values K U.toScheme :=
  fun n y ↦ f n (U.ι.mapFieldPoints _ y)

private def regularValues (f : V₀) : Prop :=
  (∃ C : ℝ, ∀ n y, ‖f n y‖ ≤ C) ∧
    ∃ U : (G).Opens, Dense (U : Set G) ∧ ∀ V : (G).Opens, V ≤ U →
      restrictValues V f ∈ Submodule.span ℝ (simples ι K V.toScheme)

private lemma regular_pure {A : W} (hw : A.IsPunctuallyPureOfWeight ι 0) :
    regularValues ι (values ι A) := by
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  obtain ⟨N, hN⟩ := torus_rank A
  obtain ⟨U, hd, hl⟩ := exists_dense_isLisse_upperStar A
  refine ⟨⟨N, fun n y ↦ ?_⟩, U, hd, fun V hv ↦ ?_⟩
  · have h := norm_map_traceFunction_le hw.hasWeightsAtMost n y
    rw [zero_div, Real.rpow_zero, one_pow, mul_one] at h
    exact h.trans (by exact_mod_cast hN _)
  let j := (G).homOfLE hv
  let B := (WeilSheaf.upperStar j).obj ((WeilSheaf.upperStar U.ι).obj A)
  have he : restrictValues V (values ι A) = values ι B := by
    funext n y
    simp only [values, B, restrictValues, traceFunction_upperStar]
    congr 2
    exact Subtype.ext (by simp only [Scheme.Hom.mapFieldPoints_coe, Category.assoc, j,
      Scheme.homOfLE_ι])
  rw [he]
  exact values_mem ι (hl.upperStar j) ((hw.upperStar U.ι).upperStar j)

private lemma regular_add {f g : V₀} (hf : regularValues ι f) (hg : regularValues ι g) :
    regularValues ι (f + g) := by
  obtain ⟨⟨a, ha⟩, U, hu, h⟩ := hf
  obtain ⟨⟨b, hb⟩, V, hv, h'⟩ := hg
  refine ⟨⟨a + b, fun n y ↦ (norm_add_le _ _).trans (add_le_add (ha n y) (hb n y))⟩,
    U ⊓ V, hu.inter_of_isOpen_left hv U.isOpen, fun T ht ↦ ?_⟩
  exact Submodule.add_mem _ (h T (ht.trans inf_le_left)) (h' T (ht.trans inf_le_right))

private lemma regular_neg {f : V₀} (hf : regularValues ι f) : regularValues ι (-f) := by
  obtain ⟨⟨a, ha⟩, U, hu, h⟩ := hf
  exact ⟨⟨a, fun n y ↦ by simpa using ha n y⟩, U, hu, fun V hv ↦ Submodule.neg_mem _ (h V hv)⟩

private def energy (f : V₀) (n : ℕ) : ℝ := ∑ᶠ y, ‖f n y‖ ^ 2

omit [Fact (ringChar K ≠ 2)] in
private lemma energy_finite (f : V₀) (B : Finset (G).finitePoints)
    (hB : ∀ n y, finitePointOfFieldPoint y ∉ B → f n y = 0)
    (a : ℝ) (ha : ∀ n y, ‖f n y‖ ≤ a) :
    ∃ C : ℝ, ∀ n, energy f n ≤ C := by
  classical
  let d := ∑ x ∈ B, (π₀).degreeOver x.val
  refine ⟨d * a ^ 2, fun n ↦ ?_⟩
  have : Finite (L n) := Module.finite_of_finite K
  have := (π₀).finite_fieldPoints (L n)
  let := Fintype.ofFinite (Y n)
  let s := Finset.univ.filter fun y : Y n ↦ finitePointOfFieldPoint y ∈ B
  have hc : s.card ≤ d := by
    rw [Finset.card_eq_sum_card_fiberwise (s := s) (f := finitePointOfFieldPoint)
      (t := B) fun y hy ↦ (Finset.mem_filter.mp hy).2]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    refine le_trans ?_ ((π₀).card_fieldPoints_base_eq_le (L n) x.property)
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun p ↦ ⟨p.val, congrArg Subtype.val
      (Finset.mem_filter.mp p.property).2⟩) fun p p' h ↦ ?_
    exact Subtype.ext (by simpa using congrArg Subtype.val h)
  rw [energy, finsum_eq_sum_of_fintype, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun y ↦ finitePointOfFieldPoint y ∈ B)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun y : Y n ↦
    finitePointOfFieldPoint y ∉ B)) (f := fun y ↦ ‖f n y‖ ^ 2)
    (fun y hy ↦ by rw [hB n y (Finset.mem_filter.mp hy).2, norm_zero, zero_pow two_ne_zero]),
    add_zero]
  refine (Finset.sum_le_sum (s := s) (fun y _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (ha n y) 2)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr

private lemma regular_gap {f : V₀} (hf : regularValues ι f)
    (ht : Tendsto (fun n ↦ energy f n / (Q : ℝ) ^ n) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ n, energy f n ≤ C := by
  classical
  obtain ⟨⟨a, ha⟩, U, hd, hu⟩ := hf
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  let D : LisseOnDenseOpen K 2 := ⟨U, U.ι ≫ (gmOpen K).ι, _, isLisse_adicConstant K 2 _⟩
  have : IsAffine U.toScheme := D.isAffine
  have : SmoothOfRelativeDimension 1 (U.toScheme ↘ pt K) := D.smoothOfRelativeDimension
  have : GeometricallyConnected (U.toScheme ↘ pt K) := D.geometricallyConnected
  have : IrreducibleSpace (U.toScheme ↘ pt K).geometricFiber := D.irreducibleSpace_geometricFiber
  have hz : restrictValues U f = 0 := by
    apply span_zero ι (hu U le_rfl)
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) ht
    · rw [corr_self]
      exact div_nonneg (finsum_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    have : Finite (L n) := Module.finite_of_finite K
    have := (U.toScheme ↘ pt K).finite_fieldPoints (L n)
    have := (π₀).finite_fieldPoints (L n)
    let := Fintype.ofFinite ((U.toScheme ↘ pt K).fieldPoints (L n))
    let := Fintype.ofFinite (Y n)
    rw [corr_self, energy, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine le_trans (b := ∑ y ∈ Finset.univ.image (U.ι.mapFieldPoints (L n)), ‖f n y‖ ^ 2)
      ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _))
    rw [Finset.sum_image U.ι.mapFieldPoints_injective.injOn]
    exact le_rfl
  refine energy_finite f (finite_setOf_notMem_of_dense (k₀ := K) U.isOpen hd).toFinset ?_ a ha
  intro n y hy
  have h : y ∈ Set.range (U.ι.mapFieldPoints (L n)) := by
    rw [Scheme.Hom.mem_range_mapFieldPoints_iff_of_isOpenImmersion, Scheme.Opens.range_ι]
    exact not_not.mp fun hn ↦ hy (Set.Finite.mem_toFinset _ |>.mpr hn)
  obtain ⟨x, rfl⟩ := h
  exact congrFun (congrFun hz n) x

private def largeValues (f : V₀) : Prop :=
  ∀ x : (G).finitePoints, ∃ c : ℂ →₀ ℤ, (∀ z ∈ c.support, 1 ≤ ‖z‖) ∧
    ∀ n (y : Y n), finitePointOfFieldPoint y = x →
      f n y = powerEval (n / (π₀).degreeOver x.val) c

private lemma large_pure {A : W} {w : ℝ} (hw : A.IsPunctuallyPureOfWeight ι w)
    (hp : 0 ≤ w) : largeValues (values ι A) := by
  intro x
  obtain ⟨c, he, hs⟩ := trace_freq ι (A.stalk x) 1
  refine ⟨c, fun z hz ↦ ?_, fun n y hy ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hs z hz
    rw [div_one, hw x a ha]
    exact Real.one_le_rpow (by exact_mod_cast (WeilSheaf.one_lt_residueCard x).le)
      (by positivity)
  rw [values, A.traceFunction_eq_trace_frobeniusEnd_stalk_pow _ y x (congrArg Subtype.val hy),
    he, one_pow, div_one]

/-! ## Separating the weights of a virtual trace -/

omit [Fact (ringChar K ≠ 2)]

private lemma energy_nonneg (f : V₀) (n : ℕ) : 0 ≤ energy f n :=
  finsum_nonneg fun _ ↦ sq_nonneg _

private lemma energy_add (f g : V₀) (n : ℕ) :
    energy (f + g) n ≤ 2 * (energy f n + energy g n) := by
  classical
  have : Finite (L n) := Module.finite_of_finite K
  have := (π₀).finite_fieldPoints (L n)
  let := Fintype.ofFinite (Y n)
  simp only [energy, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, Finset.mul_sum,
    Pi.add_apply]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖f n y‖ - ‖g n y‖)]

private lemma energy_neg (f : V₀) (n : ℕ) : energy (-f) n = energy f n := by
  simp [energy]

private def smallEnergy (f : V₀) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → (Q : ℝ) ^ n * energy f n ≤ C

private lemma small_zero : smallEnergy (K := K) 0 := by
  exact ⟨0, by simp [energy]⟩

private lemma small_add {f g : V₀} (hf : smallEnergy f) (hg : smallEnergy g) :
    smallEnergy (f + g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨2 * (a + b), fun n hn ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_left (energy_add f g n) (by positivity :
    0 ≤ (Q : ℝ) ^ n)).trans ?_
  rw [mul_left_comm, mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (ha n hn) (hb n hn)) (by norm_num)

private lemma small_neg {f : V₀} (hf : smallEnergy f) : smallEnergy (-f) := by
  simpa only [smallEnergy, energy_neg] using hf

private lemma small_limit {f : V₀} (hf : smallEnergy f) : Tendsto (energy f) atTop (𝓝 0) := by
  obtain ⟨C, hc⟩ := hf
  have hq : 1 < (Q : ℝ) := by exact_mod_cast Finite.one_lt_card
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (Q : ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ hq)).mul_const C
  rw [zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall (energy_nonneg _)) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
  exact hc n hn.ne'

private def scaleValues (u : V₀) : V₀ :=
  fun n y ↦ (Real.sqrt Q : ℂ)⁻¹ ^ n * u n y

private lemma energy_scale (u : V₀) (n : ℕ) :
    (Q : ℝ) ^ n * energy (scaleValues u) n = energy u n := by
  have hp : 0 < Q := Nat.card_pos
  rw [energy, energy, mul_finsum]
  refine finsum_congr fun y ↦ ?_
  rw [scaleValues, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← mul_assoc, ← pow_mul, mul_comm n, pow_mul,
    inv_pow, Real.sq_sqrt (by positivity), inv_pow, mul_inv_cancel₀ (by positivity), one_mul]

private lemma large_zero : largeValues (K := K) 0 :=
  fun _ ↦ ⟨0, by simp, by simp⟩

private lemma large_add {f g : V₀} (hf : largeValues f) (hg : largeValues g) :
    largeValues (f + g) := by
  intro x
  obtain ⟨c, hc, he⟩ := hf x
  obtain ⟨b, hb, he'⟩ := hg x
  refine ⟨c + b, fun z hz ↦ ?_, fun n y hy ↦ by simp [he n y hy, he' n y hy]⟩
  exact (Finset.mem_union.mp (Finsupp.support_add hz)).elim (hc z) (hb z)

private lemma large_neg {f : V₀} (hf : largeValues f) : largeValues (-f) := by
  intro x
  obtain ⟨c, hc, he⟩ := hf x
  exact ⟨-c, by simpa using hc, fun n y hy ↦ by simp [he n y hy]⟩

private lemma energy_single (f : V₀) (n : ℕ) (y : Y n) :
    ‖f n y‖ ≤ Real.sqrt (energy f n) := by
  classical
  have : Finite (L n) := Module.finite_of_finite K
  have := (π₀).finite_fieldPoints (L n)
  let := Fintype.ofFinite (Y n)
  rw [Real.le_sqrt (norm_nonneg _) (energy_nonneg f n), energy, finsum_eq_sum_of_fintype]
  exact Finset.single_le_sum (f := fun y ↦ ‖f n y‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ y)

private lemma large_vanish {f u : V₀} (hf : largeValues f)
    (hu : ∃ C : ℝ, ∀ n y, ‖u n y‖ ≤ C)
    (ht : Tendsto (energy (f + scaleValues u)) atTop (𝓝 0)) : f = 0 := by
  obtain ⟨C, hc⟩ := hu
  have hq : 1 < Real.sqrt Q := by
    rw [Real.lt_sqrt (by norm_num), one_pow]
    exact_mod_cast Finite.one_lt_card (α := K)
  have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (Real.sqrt Q)⁻¹)
    (inv_lt_one_of_one_lt₀ hq)).mul_const C
  have hh := ht.sqrt.add hs
  rw [Real.sqrt_zero, zero_mul, zero_add] at hh
  funext i p
  let x := finitePointOfFieldPoint p
  obtain ⟨c, h, he⟩ := hf x
  have hd := (π₀).degreeOver_ne_zero x.property
  rw [he i p rfl]
  suffices c = 0 by rw [this, map_zero]; rfl
  apply vanish_freq h
  have hm : Tendsto (fun n : ℕ ↦ (π₀).degreeOver x.val * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hd)) tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (hh.comp hm)
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨y, hy⟩ := (π₀).exists_fieldPoints_base_eq_of_degreeOver_dvd
    (mul_ne_zero hd hn.ne') x.property (dvd_mul_right _ n)
  have hy' := he _ y (Subtype.ext hy)
  rw [Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hd)] at hy'
  rw [← hy', ← add_sub_cancel_right (f _ y) (scaleValues u _ y)]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact energy_single (f + scaleValues u) _ y
  simp only [scaleValues, norm_mul, norm_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hc _ y) (by positivity)

private lemma scale_zero : scaleValues (K := K) 0 = 0 := by
  ext
  simp [scaleValues]

end Torus

section Integral

omit [Fintype K]
variable [Finite K]

local notation "W" => WeilSheaf K 2 G
local notation "V₀" => Values K (gmScheme K)
local notation "Q" => Nat.card K

private def splitsTrace (f : V₀) : Prop :=
  ∃ a u e : V₀, largeValues a ∧ regularValues ι u ∧ smallEnergy e ∧ f = a + scaleValues u + e

private lemma regular_zero : regularValues (K := K) ι 0 :=
  ⟨⟨0, by simp⟩, ⊤, by simp, fun _ _ ↦ Submodule.zero_mem _⟩

private lemma splits_zero : splitsTrace (K := K) ι 0 :=
  ⟨0, 0, 0, large_zero, regular_zero ι, small_zero, by simp [scale_zero]⟩

private lemma splits_add {f g : V₀} (hf : splitsTrace ι f) (hg : splitsTrace ι g) :
    splitsTrace ι (f + g) := by
  obtain ⟨a, u, e, ha, hu, he, rfl⟩ := hf
  obtain ⟨b, v, d, hb, hv, hd, rfl⟩ := hg
  refine ⟨a + b, u + v, e + d, large_add ha hb, regular_add ι hu hv, small_add he hd, ?_⟩
  funext n y
  simp only [Pi.add_apply, scaleValues, mul_add]
  abel

private lemma splits_neg {f : V₀} (hf : splitsTrace ι f) : splitsTrace ι (-f) := by
  obtain ⟨a, u, e, ha, hu, he, rfl⟩ := hf
  refine ⟨-a, -u, -e, large_neg ha, regular_neg ι hu, small_neg he, ?_⟩
  funext n y
  simp only [Pi.add_apply, Pi.neg_apply, scaleValues, mul_neg]
  abel

private lemma splits_pure {A : W} {w : ℤ} (hw : A.IsPunctuallyPureOfWeight ι w) :
    splitsTrace ι (values ι A) := by
  by_cases hn : 0 ≤ w
  · exact ⟨values ι A, 0, 0, large_pure ι hw (by exact_mod_cast hn), regular_zero ι, small_zero,
      by simp [scale_zero]⟩
  by_cases he : w = -1
  · subst w
    rw [Int.cast_neg, Int.cast_one] at hw
    let := Fintype.ofFinite K
    let b := (halfTwist K 2 ι)⁻¹
    have hb : ι (b : E) = Real.sqrt q := by
      unfold b
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_halfTwist, inv_inv]
    have hp := hw.constantTwist_zero (b := b) (by
      rw [hb, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Nat.card_eq_fintype_card, Real.sqrt_eq_rpow, neg_neg])
    refine ⟨0, _, 0, large_zero, regular_pure ι hp, small_zero, ?_⟩
    rw [zero_add, add_zero]
    funext n y
    rw [scaleValues, values, values, traceFunction_constantTwist, map_mul, map_pow, hb,
      Nat.card_eq_fintype_card, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity),
      one_pow, one_mul]
  have hh : (w : ℝ) ≤ -2 := by exact_mod_cast (show w ≤ -2 by omega)
  obtain ⟨C, -, hc⟩ := energy_bound ι A (hw.hasWeightsAtMost.mono hh)
  refine ⟨0, 0, values ι A, large_zero, regular_zero ι, ⟨C, ?_⟩, by simp [scale_zero]⟩
  intro n hn
  have hp : 0 < Q := Nat.card_pos
  have h := hc n (Nat.one_le_iff_ne_zero.mpr hn)
  rw [show (-2 + 1 : ℝ) = -1 by norm_num, mul_neg_one, Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm] at h
  exact h

private lemma splits_mixed {A : W} (hw : A.IsMixedOfWeightsIn ι (Set.range (Int.cast : ℤ → ℝ))) :
    splitsTrace ι (values ι A) := by
  induction hw with
  | of_isZero hz =>
    convert splits_zero (K := K) ι using 1
    funext n y
    simp [values, traceFunction_eq_zero_of_isZero _ hz]
  | of_mono i _ hi ih =>
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hi
    rw [values_add ι i]
    exact splits_add ι ih (splits_pure ι hw)

open WeilComplex

private def complexValues (A : WeilComplex K 2 G) : V₀ := fun n y ↦ ι (A.traceFunction n y)

private lemma splits_complex (A : WeilComplex K 2 G)
    (h : ∀ i, ((homologySheaf i).obj A).IsMixedOfWeightsIn ι (Set.range (Int.cast : ℤ → ℝ))) :
    splitsTrace ι (complexValues ι A) := by
  obtain ⟨s, hs⟩ := A.exists_finset_isZero_homologySheaf
  let f (i : ℤ) := (i.negOnePow : ℤ) • values ι ((homologySheaf i).obj A)
  have he : complexValues ι A = ∑ i ∈ s, f i := by
    funext n y
    simp only [complexValues, A.traceFunction_eq_sum s hs, map_sum, map_zsmul, Finset.sum_apply,
      f, Pi.smul_apply, values]
  rw [he]
  clear he hs
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact splits_zero ι
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine splits_add ι ?_ ih
    unfold f
    rcases Int.units_eq_one_or i.negOnePow with hu | hu
    · rw [hu]
      simpa using splits_mixed ι (h i)
    rw [hu]
    simpa using splits_neg ι (splits_mixed ι (h i))

private lemma splits_gap {f : V₀} (hf : splitsTrace ι f) (ht : Tendsto (energy f) atTop (𝓝 0)) :
    smallEnergy f := by
  obtain ⟨a, u, e, ha, hu, he, rfl⟩ := hf
  have hd : Tendsto (energy (a + scaleValues u)) atTop (𝓝 0) := by
    have h := (ht.add (small_limit (small_neg he))).const_mul 2
    rw [zero_add, mul_zero] at h
    refine squeeze_zero (energy_nonneg _) (fun n ↦ ?_) h
    simpa only [add_neg_cancel_right] using energy_add (a + scaleValues u + e) (-e) n
  have hz := large_vanish ha hu.1 hd
  rw [hz, zero_add] at hd ⊢
  refine small_add ?_ he
  have hp : 0 < Q := Nat.card_pos
  have h (n : ℕ) : energy u n / (Q : ℝ) ^ n = energy (scaleValues u) n := by
    rw [← energy_scale, mul_div_cancel_left₀ _ (by positivity)]
  obtain ⟨C, hc⟩ := regular_gap ι hu
    (hd.congr' (Eventually.of_forall fun n ↦ (h n).symm))
  exact ⟨C, fun n _ ↦ (energy_scale u n).trans_le (hc n)⟩

/-- For two integral-weight Weil complexes on the torus, a sum of squared trace
differences tending to zero is already bounded by a constant times the inverse field size. -/
theorem traceEnergy_gap_of_integral_weights (A B : WeilComplex K 2 G)
    (ha : ∀ i, ((homologySheaf i).obj A).IsMixedOfWeightsIn ι (Set.range (Int.cast : ℤ → ℝ)))
    (hb : ∀ i, ((homologySheaf i).obj B).IsMixedOfWeightsIn ι (Set.range (Int.cast : ℤ → ℝ)))
    (ht : Tendsto (fun n ↦ ∑ᶠ y, ‖ι (A.traceFunction n y) - ι (B.traceFunction n y)‖ ^ 2)
      atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → (Q : ℝ) ^ n *
      (∑ᶠ y, ‖ι (A.traceFunction n y) - ι (B.traceFunction n y)‖ ^ 2) ≤ C := by
  have hs : splitsTrace ι (complexValues ι A - complexValues ι B) := by
    rw [sub_eq_add_neg]
    exact splits_add ι (splits_complex ι A ha) (splits_neg ι (splits_complex ι B hb))
  exact splits_gap ι hs ht

end Integral

/-! ## Parseval on the extension tower -/

local notation "S" m:max n:max => marginalSpectrum K ι m n 0
local notation "V₀" => Values K (gmScheme K)

private lemma square_extension {i : ℕ} [Fact (ringChar (L i) ≠ 2)] (hi : i ≠ 0)
    (A : Kernel K 2) (B : Kernel (L i) 2)
    (h : ∀ x, ι (extFn A.extend i x) = (-1) ^ (i + 1) * trace ι B.extend x)
    (z : (L i)ˣ) :
    ι (extFn (multConv A (multConv A (phasePower K ι 0))) i z) =
      trace ι (multConv B (multConv B (phasePower (L i) ι 0))) z := by
  have hb (x : (L i)ˣ) : ι (extFn (phasePower K ι 0) i x) =
      1 * trace ι (phasePower (L i) ι 0) x := by rw [ext_phase ι hi, one_mul]
  rw [ext_convolution ι hi A B _ _ h (ext_convolution ι hi A B _ _ h hb), mul_one,
    ← sq, ← pow_mul, mul_comm (i + 1), pow_mul]
  norm_num

private def squareDiff : V₀ :=
  complexValues ι (rawProduct K ι 2 0 0) - complexValues ι (rawProduct K ι 0 2 0)

private lemma squareDiff_transform (hq : q % 4 = 1) {i : ℕ} (hi : i ≠ 0)
    (η : MulChar (L i) ℂ) :
    ‖mellinTransform (fun x ↦ squareDiff (K := K) ι i (gmPoint K i x)) η‖ ^ 2 =
      difference (mellinSignedSum (L i) (normLift_card hq hi) η).re
        (mellinSignedSum (L i) (normLift_card hq hi)
          (η * (quadraticChar (L i)).ringHomComp (Int.castRingHom ℂ))).re := by
  have h := normLift_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four h⟩
  let c := (quadraticChar (L i)).ringHomComp (Int.castRingHom ℂ)
  let t (η : MulChar (L i) ℂ) := mellinSignedSum (L i) h η
  have he (x : (L i)ˣ) : squareDiff (K := K) ι i (gmPoint K i x) =
      trace ι (rawProduct (L i) ι 2 0 0) x - trace ι (rawProduct (L i) ι 0 2 0) x :=
    congrArg₂ (· - ·) (square_extension ι hi _ _ (ext_legendre ι hi) x)
      (square_extension ι hi _ _ (ext_twisted ι _ _ hi (ext_legendre ι hi)) x)
  have ht : mellinTransform (fun x ↦ squareDiff (K := K) ι i (gmPoint K i x)) η =
      mellinTransform (trace ι (rawProduct (L i) ι 2 0 0)) η -
      mellinTransform (trace ι (rawProduct (L i) ι 0 2 0)) η := by
    simp only [mellinTransform, he, mul_sub, Finset.sum_sub_distrib]
  have hr (η) : ((t η).re : ℂ) = t η :=
    Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad h η)
  have hm (ξ : MulChar (L i) ℂ) : twistedMellin ι ξ = t ξ :=
    (mellinSignedSum_eq_traceFunction ι h ξ).symm
  rw [ht, mellinTransform_rawProduct, mellinTransform_rawProduct, mellinTransform_phasePower ι η h]
  simp only [Int.natAbs_zero, pow_zero, mul_one, one_mul, hm]
  change ‖t η ^ 2 - t (η * c) ^ 2‖ ^ 2 = _
  rw [← hr, ← hr (η * c), ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

private lemma squareDiff_energy (hq : q % 4 = 1) {i : ℕ} (hi : i ≠ 0) :
    energy (squareDiff (K := K) ι) i = tower hq i difference := by
  classical
  let := Fintype.ofFinite (MulChar (L i) ℂ)
  rw [energy, ← finsum_comp_equiv (gmPointsEquiv K (L i)).symm, finsum_eq_sum_of_fintype]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr
    (Fintype.card_pos (α := MulChar (L i) ℂ)).ne' : (Fintype.card (MulChar (L i) ℂ) : ℝ) ≠ 0)
  erw [← parseval (fun x ↦ squareDiff (K := K) ι i (gmPoint K i x)), tower, dite_eq_right hi,
    card_chars, total_test]
  exact Finset.sum_congr rfl fun η _ ↦ squareDiff_transform ι hq hi η

omit [Fact (ringChar K ≠ 2)] in
private lemma mellin_square_difference_gap (hq : q % 4 = 1)
    (ht : Tendsto (fun i ↦ tower hq i difference) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ i : ℕ, i ≠ 0 →
      (q : ℝ) ^ i * tower hq i difference ≤ C := by
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hs : splitsTrace ι (squareDiff (K := K) ι) := by
    rw [squareDiff, sub_eq_add_neg]
    exact splits_add ι (splits_complex ι _ (rawProduct_integral_weights_unconditional ι 2 0 0))
      (splits_neg ι (splits_complex ι _ (rawProduct_integral_weights_unconditional ι 0 2 0)))
  obtain ⟨C, hc⟩ := splits_gap ι hs (ht.congr' (by
    filter_upwards [eventually_gt_atTop 0] with i hi
    exact (squareDiff_energy ι hq hi.ne').symm))
  refine ⟨C, fun i hi ↦ ?_⟩
  simpa only [Nat.card_eq_fintype_card, squareDiff_energy ι hq hi] using hc i hi

/-! ## A congruence for a quadratic pair -/

open TameCurveBound LegendreSheaf NecklaceMC NecklaceTwistedOrigin

local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)

section Residues

omit [Fact (ringChar K ≠ 2)]
variable [DecidableEq K]

private lemma pair_mod_eight (hq : q % 4 = 1) (η : MulChar K ℂ) (D r : ℤ)
    (hr : (D : ℂ) * (q : ℂ) * (mellinSignedSum K hq η +
      mellinSignedSum K hq (η * χ)) = r) (hd : D % 2 = 1) : r % 8 = 4 := by
  classical
  let b (t : K) := (1 + quadraticChar K t) / 2
  have hb (t : K) (ht : t ∈ LegendreIrred.good K) :
      2 * (η t * (b t : ℂ)) = η t + (η * χ) t := by
    have hn := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have he : 2 * b t = 1 + quadraticChar K t := by
      unfold b
      rcases quadraticChar_dichotomy hn with h | h <;> rw [h] <;> decide
    rw [MulChar.mul_apply, MulChar.ringHomComp_apply, eq_intCast]
    have he' : 2 * (b t : ℂ) = 1 + quadraticChar K t := by exact_mod_cast he
    linear_combination (η t) * he'
  let a (ξ : MulChar K ℂ) : ℤ := if ξ = 1 then (q : ℤ) - 2 else -1
  obtain ⟨m, hm, he⟩ : ∃ m : ℤ, ¬2 ∣ m ∧ 2 * m = a η + a (η * χ) := by
    refine ⟨(a η + a (η * χ)) / 2, ?_⟩
    unfold a
    split_ifs <;> omega
  have hs : ∑ t ∈ LegendreIrred.good K, η t * (b t : ℂ) = (m : ℂ) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    rw [Finset.mul_sum, Finset.sum_congr rfl hb, Finset.sum_add_distrib, char_sum_good,
      char_sum_good]
    simpa [a] using congrArg (Int.cast : ℤ → ℂ) he.symm
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ξ, hξ, -⟩ := exists_lift_mulChar K ι η
  let u (t : K) := quadraticChar K (1 - t) * LegendreIrred.cubic t
  have hi : (∑ t ∈ LegendreIrred.good K, ξ t * b t * ((u t : E) - 2) / 4) ∈ integers := by
    refine Subalgebra.sum_mem _ fun t ht ↦ ?_
    obtain ⟨ht₁, ht⟩ := Finset.mem_erase.mp ht
    have ht₀ := (Finset.mem_erase.mp ht).1
    have hd : (4 : ℤ) ∣ u t - 2 := by
      have h := cubic_mod_four hq ht₀ ht₁
      unfold u
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr ht₁.symm) with e | e <;> rw [e] <;> omega
    obtain ⟨d, hd⟩ := hd
    rw [← Int.cast_ofNat (R := E) (n := 2), ← Int.cast_sub, hd, Int.cast_mul,
      Int.cast_ofNat, mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num)]
    exact integers.mul_mem (integers.mul_mem (integralValue ξ (Units.mk0 t ht₀)).property
      (intCast_mem integers _)) (intCast_mem integers _)
  have he : (D : ℂ) * 2 * (∑ t ∈ LegendreIrred.good K, η t * b t * (u t : ℂ)) = r := by
    rw [← hr, mellinSignedSum, mellinSignedSum, ← mul_add, mul_assoc (D : ℂ) (q : ℂ),
      mul_inv_cancel_left₀ (by positivity), ← Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    unfold u
    rw [← mul_assoc, hb t ht, Int.cast_mul, LegendreIrred.cubic, Int.cast_sum]
    ring
  have hw : (D : E) * (∑ t ∈ LegendreIrred.good K, ξ t * b t * ((u t : E) - 2) / 4) =
      ((2 : E) ^ 3)⁻¹ * ((r - 4 * D * m : ℤ) : E) := by
    apply ι.injective
    simp only [← Finset.sum_div, map_div₀, map_sum, map_mul, map_sub, map_intCast, map_ofNat,
      map_inv₀, map_pow, ← MulChar.ringHomComp_apply, hξ, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hs, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    linear_combination he / 8
  have hv := integers.mul_mem (intCast_mem integers D) hi
  rw [hw] at hv
  have hh := integer_dvd 3 hv
  have hdm : (D * m) % 2 = 1 := by
    rw [Int.mul_emod, hd, show m % 2 = 1 by omega]; decide
  rw [mul_assoc] at hh
  norm_num at hh
  omega

end Residues

private lemma twist_roots [DecidableEq K] (hq : q % 4 = 1) (η : MulChar K ℂ) {d : ℕ}
    (hd : q = d ^ 2) : ∃ a b : ℂ,
      (∃ k : ℕ, ‖a‖ = ((d : ℝ) ^ k)⁻¹) ∧ (∃ k : ℕ, ‖b‖ = ((d : ℝ) ^ k)⁻¹) ∧
      mellinSignedSum K hq η = a + b ∧ ∀ n, normLiftSum hq η n = a ^ n + b ^ n := by
  obtain ⟨τ⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ξ, rfl, -⟩ := exists_lift_mulChar K τ η
  obtain ⟨u, v, he⟩ := Multiset.card_eq_two.mp ((roots_card _).trans (twist_rank_two ξ))
  let a (x : E) := τ x / (q : ℂ)
  have hn (x : E) (h : x ∈ (twistH ξ).frobeniusEnd.charpoly.roots) :
      ∃ k : ℕ, ‖a x‖ = ((d : ℝ) ^ k)⁻¹ := by
    let D := puncturedDatum (punctures K) _ (isLisse_mellinLegendreSheaf K 2 ξ)
    have hp : D.sheaf.IsPunctuallyPureOfWeight τ 1 :=
      isPunctuallyPureOfWeight_mellinLegendreSheaf K 2 ξ τ
    have hx := NecklaceTwistedOrigin.eigen h
    obtain ⟨w, hw⟩ := open_integral τ (boundary_stalk_integral_weights τ) D 1
      (by simpa using hp) 1 x hx
    have hm := ((WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr hp.isMixedOfWeightsAtMost
      ).hasWeightsAtMostOver_compactlySupportedCohomology 1 x hx
    have hq' : 1 < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
    rw [Nat.card_eq_fintype_card] at hw
    have hl : ‖τ x‖ ≤ (q : ℝ) := by simpa [Nat.card_eq_fintype_card] using hm
    have hw' : w ≤ 2 := by
      rw [hw, ← Real.rpow_one (q : ℝ)] at hl
      have ht := (Real.rpow_le_rpow_left_iff hq').mp (show (q : ℝ) ^ ((w : ℝ) / 2) ≤
        (q : ℝ) ^ (1 : ℝ) by simpa using hl)
      exact_mod_cast (show (w : ℝ) ≤ 2 by linarith)
    have hdp : 0 < d := by have := Fintype.card_pos (α := K); nlinarith
    refine ⟨(2 - w).toNat, ?_⟩
    rw [show a x = _ from rfl, norm_div, hw, Complex.norm_natCast, hd, Nat.cast_pow,
      Real.rpow_div_two_eq_sqrt _ (by positivity), Real.sqrt_sq (by positivity),
      Real.rpow_intCast, ← zpow_natCast _ (2 - w).toNat,
      Int.toNat_of_nonneg (by omega), ← zpow_neg,
      neg_sub, zpow_sub₀ (by positivity)]
    norm_num
  refine ⟨a u, a v, hn u (by simp [he]), hn v (by simp [he]), ?_, fun n ↦ ?_⟩
  · rw [twist_at_one τ hq, tr, LinearMap.trace_pow_eq_sum_pow_roots_charpoly, he]
    simp [a, add_div]
  by_cases h : n = 0
  · norm_num [h, normLiftSum]
  rw [normLiftSum, dite_eq_right h, twist_over_extension τ hq ξ h, tr,
    LinearMap.trace_pow_eq_sum_pow_roots_charpoly, he]
  simp [a, add_div, div_pow]

private def mainRoot (a : ℂ) : ℂ := by
  classical
  exact if ‖a‖ = 1 then a else 0

private def remainderForm (d : ℕ) (x : ℂ) : Prop :=
  ∃ (s : ℤ) (k : ℕ), -1 ≤ s ∧ s ≤ 1 ∧ x * (d : ℂ) ^ k = s

private lemma real_remainder {a b : ℂ} {d : ℕ}
    (ha : ∃ k : ℕ, ‖a‖ = ((d : ℝ) ^ k)⁻¹)
    (hne : ‖a‖ ≠ ‖b‖) (hr : starRingEnd ℂ (a + b) = a + b)
    (hr' : starRingEnd ℂ (a ^ 2 + b ^ 2) = a ^ 2 + b ^ 2) (hd : 1 < d) :
    remainderForm d a := by
  rw [map_add] at hr
  rw [map_add, map_pow, map_pow] at hr'
  have h : starRingEnd ℂ a = a := by
    have he : (starRingEnd ℂ a - a) * (starRingEnd ℂ a - b) = 0 := by
      linear_combination (starRingEnd ℂ a - starRingEnd ℂ b - a - b) * hr / 2 + hr' / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right fun e ↦
      hne (by rw [← sub_eq_zero.mp e, Complex.norm_conj]))
  obtain ⟨k, hk⟩ := ha
  have hm : (a * (d : ℂ) ^ k) ^ 2 = 1 ^ 2 := by
    let z := a * (d : ℂ) ^ k
    have hz : starRingEnd ℂ z = z := by simp [z, h]
    have ht : ‖z‖ = 1 := by
      simp only [z, norm_mul, hk, norm_pow, Complex.norm_natCast]
      exact inv_mul_cancel₀ (by positivity)
    change z ^ 2 = _
    have he := Complex.mul_conj z
    rw [hz, Complex.normSq_eq_norm_sq, ht] at he
    simpa [sq] using he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm with h | h
  · exact ⟨1, k, by decide, le_rfl, by simpa using h⟩
  exact ⟨-1, k, le_rfl, by decide, by simpa using h⟩

private lemma pair_remainder {a b : ℂ} {d : ℕ}
    (ha : ∃ k : ℕ, ‖a‖ = ((d : ℝ) ^ k)⁻¹)
    (hb : ∃ k : ℕ, ‖b‖ = ((d : ℝ) ^ k)⁻¹)
    (hr : starRingEnd ℂ (a + b) = a + b)
    (hr' : starRingEnd ℂ (a ^ 2 + b ^ 2) = a ^ 2 + b ^ 2)
    (hd : 1 < d) (hn : mainRoot a + mainRoot b ≠ 0) :
    remainderForm d (a + b - (mainRoot a + mainRoot b)) := by
  classical
  unfold mainRoot at *
  split_ifs at * with h h'
  · exact ⟨0, 0, by decide, by decide, by simp⟩
  · rw [add_zero, add_sub_cancel_left]
    exact real_remainder hb (by rwa [h]) (by rwa [add_comm]) (by rwa [add_comm]) hd
  · rw [zero_add, add_sub_cancel_right]
    exact real_remainder ha (by grind) hr hr' hd
  simp at hn

private lemma main_approx {a : ℂ} {d : ℕ} (hd : 1 < d)
    (ha : ∃ k : ℕ, ‖a‖ = ((d : ℝ) ^ k)⁻¹) :
    ‖a‖ ≤ 1 ∧ ‖a - mainRoot a‖ ≤ (d : ℝ)⁻¹ := by
  have h : (1 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨k, hk⟩ := ha
  unfold mainRoot
  split_ifs with hm
  · simp [hm]
  have hk' : k ≠ 0 := by intro he; simp [he] at hk; contradiction
  rw [sub_zero, hk]
  exact ⟨inv_le_one_of_one_le₀ (one_le_pow₀ h.le),
    inv_anti₀ (by positivity) (le_self_pow₀ h.le hk')⟩

omit [Fact (ringChar K ≠ 2)] in
private lemma incompatible_remainders [DecidableEq K] (hq : q % 4 = 1) (η : MulChar K ℂ)
    {d : ℕ} (hd : d % 8 = 1) (he : q = d ^ 2)
    {x y : ℂ} (hx : remainderForm d x) (hy : remainderForm d y)
    (h : mellinSignedSum K hq η + mellinSignedSum K hq (η * χ) = x + y) : False := by
  obtain ⟨s, k, hs, hs', hx⟩ := hx
  obtain ⟨t, l, ht, ht', hy⟩ := hy
  have hm (i : ℕ) : (d : ℤ) ^ i % 8 = 1 := by
    have hd' : (d : ℤ) % 8 = 1 := by omega
    induction i with
    | zero => rw [pow_zero]; decide
    | succ i ih => rw [pow_succ, Int.mul_emod, ih, hd']; decide
  have hr := pair_mod_eight hq η ((d : ℤ) ^ (k + l))
    ((q : ℤ) * (s * (d : ℤ) ^ l + t * (d : ℤ) ^ k)) (by
      rw [h]
      push_cast
      rw [pow_add, ← hx, ← hy]
      ring) (by have := hm (k + l); omega)
  have hq' : (q : ℤ) % 8 = 1 := by rw [he, Nat.cast_pow]; exact hm 2
  rw [Int.mul_emod, hq', one_mul, Int.emod_emod, Int.add_emod, Int.mul_emod s,
    Int.mul_emod t, hm k, hm l, mul_one, mul_one] at hr
  omega

open scoped Classical in
private lemma pair_main {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    powerEval 1 ((pairSq a b).filter fun z ↦ ‖z‖ = 1) = (mainRoot a + mainRoot b) ^ 2 := by
  have he (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℤ) :
      powerEval 1 ((Finsupp.single (x * y) n).filter fun z ↦ ‖z‖ = 1) =
        (n : ℂ) * (mainRoot x * mainRoot y) := by
    have ht : ‖x * y‖ = 1 ↔ ‖x‖ = 1 ∧ ‖y‖ = 1 := by
      rw [norm_mul]
      exact ⟨fun h ↦ ⟨by nlinarith [norm_nonneg x], by nlinarith [norm_nonneg y]⟩,
        by rintro ⟨h, h'⟩; rw [h, h', one_mul]⟩
    by_cases h : ‖x * y‖ = 1
    · rw [Finsupp.filter_single_of_pos (fun z : ℂ ↦ ‖z‖ = 1) h]
      simp [mainRoot, (ht.mp h).1, (ht.mp h).2, powerEval]
    rw [Finsupp.filter_single_of_neg (fun z : ℂ ↦ ‖z‖ = 1) h, map_zero]
    simp only [mainRoot]
    split_ifs <;> simp_all
  rw [pairSq, Finsupp.filter_add, Finsupp.filter_add, map_add, map_add,
    he a a ha ha, he a b ha hb, he b b hb hb]
  push_cast
  ring

private lemma pair_support {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    {z : ℂ} (hz : z ∈ (pairSq a b).support) : ‖z‖ ≤ 1 := by
  by_contra! hn
  have h (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : z ≠ x * y := fun he ↦ hn.not_ge (by
    rw [he, norm_mul]
    exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans (by rwa [one_mul]))
  exact Finsupp.mem_support_iff.mp hz (by simp [pairSq, Finsupp.single_eq_of_ne
    (h _ _ ha ha), Finsupp.single_eq_of_ne (h _ _ ha hb), Finsupp.single_eq_of_ne (h _ _ hb hb)])

open scoped Classical in
private lemma single_signal [DecidableEq K] (hq : q % 4 = 1)
    {d : ℕ} (hd : 1 < d) (he : q = d ^ 2) (η : MulChar K ℂ) :
    ∃ (c : ℂ →₀ ℤ) (x : ℂ), (∀ n, powerEval n c = normLiftSum hq η n ^ 2) ∧
      (∀ z ∈ c.support, ‖z‖ ≤ 1) ∧
      (powerEval 1 (c.filter fun z ↦ ‖z‖ = 1) = x ^ 2) ∧
      ‖mellinSignedSum K hq η - x‖ ≤ 2 * (d : ℝ)⁻¹ ∧
      (x ≠ 0 → remainderForm d (mellinSignedSum K hq η - x)) := by
  obtain ⟨a, b, ha, hb, hx, ht⟩ := twist_roots hq η he
  obtain ⟨ha', hu⟩ := main_approx hd ha
  obtain ⟨hb', hv⟩ := main_approx hd hb
  refine ⟨pairSq a b, mainRoot a + mainRoot b, fun n ↦ by rw [ht, pairSq_eval],
    fun _ ↦ pair_support ha' hb', ?_, ?_, ?_⟩
  · exact pair_main ha' hb'
  · rw [hx, add_sub_add_comm, two_mul]
    exact (norm_add_le _ _).trans (add_le_add hu hv)
  have hr : starRingEnd ℂ (a + b) = a + b := by
    rw [← hx]
    exact mellinSignedSum_real_of_quad _ _
  have hr' : starRingEnd ℂ (a ^ 2 + b ^ 2) = a ^ 2 + b ^ 2 := by
    rw [← ht, normLiftSum, dite_eq_right (by decide : (2 : ℕ) ≠ 0)]
    exact mellinSignedSum_real_of_quad _ _
  rw [hx]
  exact pair_remainder ha hb hr hr' hd

private def liftError [DecidableEq K] (hq : q % 4 = 1) (η : MulChar K ℂ) (i : ℕ) : ℝ :=
  ‖normLiftSum hq η i ^ 2 - normLiftSum hq (η * χ) i ^ 2‖ ^ 2

private lemma pair_signal [DecidableEq K] (hq : q % 4 = 1)
    {d : ℕ} (hd : 1 < d) (hm : d % 8 = 1) (he : q = d ^ 2) (η : MulChar K ℂ) :
    ∃ r : ℝ, HasMean (liftError hq η) r ∧ 0 ≤ r ∧
      ‖mellinSignedSum K hq η - mellinSignedSum K hq (η * χ)‖ ^ 2 ≤
        16 * r + 16 / (q : ℝ) := by
  classical
  obtain ⟨c, x, hc, sc, ec, bx, rx⟩ := single_signal hq hd he η
  obtain ⟨b, y, hb, sb, eb, by', ry⟩ := single_signal hq hd he (η * χ)
  let u := c - b
  let s := u.support.filter fun z ↦ ‖z‖ = 1
  let R := ∑ z ∈ s, (u z : ℝ) ^ 2
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨R, ?_, hR, ?_⟩
  · have h (i) : liftError hq η i = ‖powerEval i u‖ ^ 2 := by
      rw [liftError, show u = c - b from rfl, map_sub, hb, hc]
    simp only [HasMean, h]
    exact mean_square u.support u fun z hz ↦
      (Finset.mem_union.mp (Finsupp.support_sub hz)).elim (sc z) (sb z)
  by_cases hs : s.Nonempty
  · obtain ⟨z, hz⟩ := hs
    have h₁ : 1 ≤ |(u z : ℝ)| := by
      exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hz).1)
    have hl : 1 ≤ R := le_trans (by nlinarith [sq_abs (u z : ℝ)])
      (Finset.single_le_sum (f := fun w ↦ (u w : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) hz)
    have h₂ := (norm_sub_le _ _).trans
      (add_le_add (norm_mellinSignedSum_le_two hq η) (norm_mellinSignedSum_le_two hq (η * χ)))
    nlinarith [norm_nonneg (mellinSignedSum K hq η - mellinSignedSum K hq (η * χ)),
      show 0 ≤ (16 : ℝ) / q by positivity]
  have hf : u.filter (fun z ↦ ‖z‖ = 1) = 0 := by
    rw [← Finsupp.support_eq_empty, Finsupp.support_filter]
    exact Finset.not_nonempty_iff_eq_empty.mp hs
  have ht := congrArg (powerEval 1) hf
  rw [show u = c - b from rfl, Finsupp.filter_sub, map_sub, ec, eb, map_zero, sub_eq_zero] at ht
  have hxy : x = y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h | h
    · exact h
    by_cases hy : y = 0
    · simpa [hy] using h
    exact (incompatible_remainders hq η hm he (rx (by rwa [h, neg_ne_zero]))
      (ry hy) (by rw [h]; ring)).elim
  rw [hxy] at bx
  have hh := (norm_sub_le _ _).trans (add_le_add bx by')
  rw [sub_sub_sub_cancel_right] at hh
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  rw [he, Nat.cast_pow]
  exact le_add_of_nonneg_of_le (by positivity)
    (by rw [div_eq_mul_inv, ← inv_pow]; ring_nf; exact le_rfl)

omit [Fact (ringChar K ≠ 2)] in
private lemma full_lift_difference [DecidableEq K] (hq : q % 4 = 1)
    (s : Finset (MulChar K ℂ)) (i : ℕ) (hi : i ≠ 0) :
    ∑ η ∈ s, liftError hq η i ≤ (q : ℝ) ^ i * tower hq i difference := by
  classical
  let _ := Fintype.ofFinite (MulChar (L i) ℂ)
  let c := (quadraticChar (L i)).ringHomComp (Int.castRingHom ℂ)
  let h := normLift_card hq hi
  let x (η : MulChar (L i) ℂ) := mellinSignedSum (L i) h η
  have hr (η) : ((x η).re : ℂ) = x η :=
    Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad h η)
  have he (η : MulChar K ℂ) : normLift (η * χ) i = normLift η i * c := by
    ext z
    simp only [normLift, MulChar.compLocalHom_apply, MulChar.mul_apply, c,
      MulChar.ringHomComp_apply, NecklaceMC.char_norm (Basic.ringChar_ne_two_of_card_mod_four hq)]
  let g (η : MulChar (L i) ℂ) := difference (x η).re (x (η * c)).re
  have hh (η : MulChar K ℂ) : liftError hq η i = g (normLift η i) := by
    simp only [liftError, normLiftSum, dite_eq_right hi, he]
    change ‖x _ ^ 2 - x _ ^ 2‖ ^ 2 = _
    rw [← hr, ← hr (normLift η i * c), ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  have hp (η) : 0 ≤ g η := sq_nonneg _
  have ht : ((q : ℝ) ^ i - 1) * tower hq i difference = ∑ η, g η := by
    rw [tower, dite_eq_right hi, ← total_test h difference, ext_card hi, Nat.cast_pow]
  simp_rw [hh]
  have hsub : ∑ η ∈ s, g (normLift η i) ≤ ∑ η, g η := by
    rw [← Finset.sum_image (normLift_injective i).injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun η _ _ ↦ hp η)
  have hn : 0 ≤ tower hq i difference := by
    rw [tower, dite_eq_right hi]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith only [ht, hsub, hn]

private def deltaTest : Test := fun x y ↦ (x - y) ^ 2

private lemma total_delta [DecidableEq K] (hq : q % 4 = 1)
    {d : ℕ} (hd : 1 < d) (hm : d % 8 = 1) (he : q = d ^ 2)
    (C : ℝ) (hc : ∀ i : ℕ, i ≠ 0 → (q : ℝ) ^ i * tower hq i difference ≤ C) :
    ((q : ℝ) - 1) * average hq deltaTest ≤ 16 * C + 16 := by
  classical
  let := Fintype.ofFinite (MulChar K ℂ)
  choose r hr using pair_signal hq hd hm he
  have hl : ∑ η, r η ≤ C := by
    have ht := tendsto_finsetSum Finset.univ fun η _ ↦ (hr η).1
    simp only [← Finset.mul_sum] at ht
    simp_rw [Finset.sum_comm (s := Finset.univ)] at ht
    refine mean_le ht (tendsto_const_nhds (x := C) (f := atTop (α := ℕ))).cesaro ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    exact (full_lift_difference hq Finset.univ i hi.ne').trans (hc i hi.ne')
  rw [total_test]
  refine le_trans (b := ∑ η, (16 * r η + 16 / (q : ℝ))) (Finset.sum_le_sum fun η _ ↦ ?_) ?_
  · rw [deltaTest, ← Complex.sub_re, ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans (hr η).2.2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_chars]
  refine add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num)) ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

omit [Fact (ringChar K ≠ 2)] in
private lemma delta_limit (hq : q % 4 = 1) :
    Tendsto (fun n ↦ tower hq n deltaTest) atTop (𝓝 2) := by
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨τ⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have h₁ := tower_zero τ hq 1 1 (fun z hz ↦ by
    refine (marginalSpectrum_through_cubic_axis τ hq 1 1 0 (by decide)
      (.inl (by decide)) z hz).trans_lt ?_
    rw [div_lt_one (by positivity), Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1), one_pow]
    exact_mod_cast Fintype.one_lt_card (α := K))
  have ha (f : ℕ → Test) (hf : f = leftU ∨ f = rightU) :
      Tendsto (fun n ↦ tower hq n (f 2)) atTop (𝓝 0) := by
    simpa using axis_limit τ hq (R := 1) (fun _ h h' ↦ by omega) f hf 1 le_rfl
  have he : deltaTest = leftU 2 + rightU 2 - (2 : ℝ) • (leftU 1 * rightU 1) +
      (2 : ℝ) • (1 : Test) := by
    ext x y
    simp only [deltaTest, leftU, rightU, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      Pi.smul_apply, smul_eq_mul, Pi.one_apply, (u_values x).1, (u_values y).1,
      (u_values x).2.1, (u_values y).2.1]
    ring
  simp only [he, map_add, map_sub, map_smul, tower_one, smul_eq_mul, mul_one]
  simpa using (((ha leftU (.inl rfl)).add (ha rightU (.inr rfl))).sub
    (h₁.const_mul 2)).add_const 2

/-! ## The fourth coefficients -/

omit [Fact (ringChar K ≠ 2)] in
private lemma difference_not_zero (hq : q % 4 = 1) :
    ¬ Tendsto (fun i ↦ tower hq i difference) atTop (𝓝 0) := by
  intro ht
  obtain ⟨C, hc⟩ := mellin_square_difference_gap hq ht
  have hp := tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < (q : ℝ) by exact_mod_cast Fintype.one_lt_card)
  have hm : Tendsto (fun n : ℕ ↦ 4 * (n + 1)) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro n; simp only [id]; omega) tendsto_id
  obtain ⟨i, hl, hb⟩ := (hm.eventually (((delta_limit hq).eventually_const_le
    (by norm_num : (1 : ℝ) < 2)).and (hp.eventually (eventually_gt_atTop (16 * C + 17))))).exists
  let n := 4 * (i + 1)
  let d := q ^ (2 * (i + 1))
  have hn : n ≠ 0 := by unfold n; positivity
  have hd : 1 < d := one_lt_pow₀ Fintype.one_lt_card (by positivity)
  have hd' : d % 8 = 1 := by
    have h : q ^ 2 % 8 = 1 := by
      have h' : q % 8 = 1 ∨ q % 8 = 5 := by omega
      rw [Nat.pow_mod]
      rcases h' with h' | h' <;> rw [h']
    unfold d
    rw [pow_mul, Nat.pow_mod, h, one_pow]; decide
  have he : Fintype.card (L n) = d ^ 2 := by
    unfold d
    rw [ext_card hn, ← pow_mul, show n = 2 * (i + 1) * 2 by unfold n; omega]
  have hf := normLift_card hq hn
  have : Fact (ringChar (L n) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hf⟩
  have hh := total_delta hf hd hd' he C (by
    intro j hj
    have he' : tower hf j difference = tower hq (n * j) difference := by
      rw [tower, tower, dite_eq_right hj, dite_eq_right (mul_ne_zero hn hj)]
      exact average_transfer _ _ (by rw [ext_card hj, ext_card (mul_ne_zero hn hj),
        ext_card hn, pow_mul _ n j]) _
    rw [he', ext_card hn, Nat.cast_pow, ← pow_mul]
    exact hc _ (mul_ne_zero hn hj))
  change 1 ≤ tower hq n deltaTest at hl
  rw [tower, dite_eq_right hn] at hl
  rw [ext_card hn, Nat.cast_pow] at hh
  have hq' : 0 ≤ (q : ℝ) ^ n - 1 := sub_nonneg.mpr
    (one_le_pow₀ (by exact_mod_cast Fintype.one_lt_card.le))
  change 16 * C + 17 < (q : ℝ) ^ n at hb
  linarith only [hb, hh, mul_le_mul_of_nonneg_left hl hq']

/-- The coefficient of the cross spectrum at one is at least the corresponding
fourth-axis coefficient. This holds without any decay assumptions. -/
theorem marginalSpectrum_cross_ge_fourth_axis (hq : q % 4 = 1) :
    (S 4 0) 1 ≤ (S 2 2) 1 := by
  by_contra! hs
  exact difference_not_zero hq (diff_limit ι hq (by omega))

/-- Fourth-axis decay alone implies the cross sign over all field orders. -/
theorem marginalSpectrum_cross_sign_of_fourth_axis (hq : q % 4 = 1)
    (h₄ : ∀ z ∈ (S 4 0).support, ‖z‖ < 1) : 0 ≤ (S 2 2) 1 := by
  have hz : (S 4 0) 1 = 0 := Finsupp.notMem_support_iff.mp fun h ↦ (h₄ _ h).ne norm_one
  exact hz.ge.trans (marginalSpectrum_cross_ge_fourth_axis ι hq)

/-- The cross spectrum decays strictly given just the fourth and sixth axis tests. -/
theorem marginalSpectrum_cross_of_fourth_sixth (hq : q % 4 = 1)
    (h₄ : ∀ z ∈ (S 4 0).support, ‖z‖ < 1) (h₆ : ∀ z ∈ (S 6 0).support, ‖z‖ < 1) :
    ∀ z ∈ (S 2 2).support, ‖z‖ < 1 := by
  refine marginalSpectrum_cross_of_sign ι hq ?_
    (marginalSpectrum_cross_sign_of_fourth_axis ι hq h₄)
  intro r hr hr'
  interval_cases r
  · exact h₄
  exact h₆

/-- The fourth-axis coefficient cannot be positive. Equivalently the Cesàro
fourth moment is at least two. -/
theorem marginalSpectrum_fourth_axis_nonpos (hq : q % 4 = 1) : (S 4 0) 1 ≤ 0 := by
  have hd : HasMean (fun i ↦ (powerEval i (diffSpec K ι)).re) (diffSpec K ι 1 : ℝ) := by
    simpa only [HasMean, one_pow, div_one] using
      coefficient_mean (diffSpec K ι) (z := 1) (by simp) (fun z hz ↦ by
        rw [norm_one]; exact (diff_radius ι hq hz).1)
  have h₄ : HasMean (fun i ↦ tower hq i (leftU 4)) (-((S 4 0) 1 : ℝ)) := by
    simpa using even_axis_mean ι hq 2 norm_one
  have h₂ : HasMean (fun i ↦ tower hq i (leftU 2)) 0 := by
    simpa [(low_unit ι hq norm_one).2] using even_axis_mean ι hq 1 norm_one
  have hu := ((h₄.add h₂).add (mean_const_real 1)).scale 4
  have hl := mean_le hd hu (by
    filter_upwards [eventually_gt_atTop 0] with i hi
    rw [diff_eval ι hq hi.ne', Complex.ofReal_re]
    have hb : tower hq i difference ≤ tower hq i ((2 : ℝ) •
        ((leftU 4 + leftU 2 + 1) + (rightU 4 + rightU 2 + 1))) := by
      rw [tower, dite_eq_right hi.ne']
      apply avg_mono
      intro x y _ _
      simp only [difference, leftU, rightU, Pi.add_apply, Pi.one_apply, Pi.smul_apply,
        smul_eq_mul, (u_values x).2.1, (u_values x).2.2.2, (u_values y).2.1, (u_values y).2.2.2]
      nlinarith only [sq_nonneg (x ^ 2 + y ^ 2 - 2)]
    have he (m) : tower hq i (rightU m) = tower hq i (leftU m) := by
      simpa only [left_zero, right_zero, one_mul, mul_one] using tower_symm ι hq 0 m i
    simp only [map_smul, map_add, tower_one, smul_eq_mul, he] at hb
    linarith)
  rw [diff_one ι hq] at hl
  have hh : ((S 4 0) 1 : ℝ) ≤ ((S 2 2) 1 : ℝ) := by
    exact_mod_cast marginalSpectrum_cross_ge_fourth_axis ι hq
  push_cast at hl
  have h : (2 : ℝ) * ((S 4 0) 1 : ℝ) ≤ 1 := by linarith
  have h' : 2 * (S 4 0) 1 ≤ 1 := by exact_mod_cast h
  omega

/-- Axis parities through degree eight suffice for strict cross decay. -/
theorem marginalSpectrum_cross_of_axis_parity (hq : q % 4 = 1)
    (ha : ∀ r : ℕ, 2 ≤ r → r ≤ 4 → EvenAxisParity K ι r) :
    ∀ z ∈ (S 2 2).support, ‖z‖ < 1 := by
  have h := marginalSpectrum_even_axis_of_parity_through ι hq 3 ha
  exact marginalSpectrum_cross_of_fourth_sixth ι hq (h 2 le_rfl (by decide))
    (h 3 (by decide) le_rfl)

/-- Over every field of order one modulo four, all high degrees and all phases
reduce to a single parity on each even axis. -/
theorem marginalSpectrum_lt_one_iff_axis_parity (hq : q % 4 = 1) :
    (∀ m n : ℕ, 3 ≤ m + n → ∀ j : ℤ,
      ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1) ↔
      ∀ r : ℕ, 2 ≤ r → EvenAxisParity K ι r := by
  rw [marginalSpectrum_lt_one_iff_even_and_sign ι hq, marginalSpectrum_even_axis_iff_parity ι hq]
  exact ⟨And.left, fun ha ↦ ⟨ha, le_of_eq (Finsupp.notMem_support_iff.mp fun hz ↦
    (marginalSpectrum_cross_of_axis_parity ι hq (fun r hr _ ↦ ha r hr) 1 hz).ne norm_one).symm⟩⟩

/-- It suffices to check the axis parities on the smallest field of order one
modulo four in each odd characteristic. -/
theorem marginalSpectrum_high_of_minimal_axis_parity (hq : q % 4 = 1)
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    (hb : Fintype.card F = if ringChar K % 4 = 1 then ringChar K else ringChar K ^ 2)
    (τ : E →+* ℂ) (ha : ∀ r : ℕ, 2 ≤ r → EvenAxisParity F τ r)
    (m n : ℕ) (hm : 3 ≤ m + n) (j : ℤ) :
    ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1 := by
  refine marginalSpectrum_high_of_minimal_field_tests ι hq hb τ ha (fun h ↦ ?_) m n hm j
  have hf : Fintype.card F % 4 = 1 := by rw [hb, ite_eq_right (by omega), Nat.pow_mod, h]
  have he (z : ℂ) (hz : ‖z‖ = 1) : marginalSpectrum F τ 2 2 0 z = 0 :=
    Finsupp.notMem_support_iff.mp fun hu ↦
      (marginalSpectrum_cross_of_axis_parity τ hf (fun t ht _ ↦ ha t ht) z hu).ne hz
  simp [he 1 norm_one, he (-1) (by simp)]

/-- On the quadratic extension the fourth coefficient is one of three integers.
The parity test in degree four excludes precisely the middle value. -/
theorem marginalSpectrum_fourth_axis_parity_iff (hq : q % 4 = 1) :
    let c := (S 4 0) 1 + (S 4 0) (-1)
    (-2 ≤ c ∧ c ≤ 0) ∧ (EvenAxisParity K ι 2 ↔ c ≠ -1) := by
  intro c
  have hd : (2 : ℕ) ≠ 0 := by decide
  have hf := normLift_card hq hd
  have : Fact (ringChar (L 2) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hf⟩
  have he : marginalSpectrum (L 2) ι 4 0 0 1 = c :=
    marginalSpectrum_even_quadratic_one ι hq hf ι (ext_card hd) 4 0 (by decide)
  have hu := marginalSpectrum_fourth_axis_nonpos ι hf
  rw [he] at hu
  have ht : HasMean (fun i ↦ tower hf i (leftU 4)) (-(c : ℝ)) := by
    simpa [he] using even_axis_mean ι hf 2 norm_one
  have hl := mean_le ht (mean_const_real (41 / 20)) (by
    filter_upwards [axis_window ι hf 2 le_rfl (fun _ h h' ↦ by omega)] with i hi
    exact hi.2)
  have hh : -41 ≤ 20 * c := by
    exact_mod_cast (show (-41 : ℝ) ≤ 20 * (c : ℝ) by linarith)
  change (-2 ≤ c ∧ c ≤ 0) ∧ (Even c ↔ c ≠ -1)
  rw [Int.even_iff]
  omega

section Geometry

open ProEtale MonoidalCategory Functor.LaxMonoidal

omit [Fintype K] in
private lemma hom_sections [Finite K] {X : Scheme.{0}} [X.Over (pt K)]
    [LocallyOfFiniteType (X ↘ pt K)] [QuasiCompact (X ↘ pt K)]
    (A B : ProEtaleWeilSheaf K 2 X) (T : WeilSheaf K 2 X)
    (u : T.obj ≅ ProEtaleWeilSheaf.ihom K 2 X A B)
    (i : A.carrier ⟶ B.carrier) (hi : i ≠ 0) : Nontrivial T.globalSections.carrier := by
  let v := ProEtaleWeilSheaf.ihomAdicConstantIso B
  let t := Mod.transpose (i ≫ v.inv.hom.f)
  have ht : t ≠ 0 := fun h ↦ hi (by
    have hz := (Mod.transpose_eq_zero_iff _).mp h
    have hv : v.inv.hom.f ≫ v.hom.hom.f = 𝟙 _ := congrArg (fun f ↦ f.hom.f) v.inv_hom_id
    exact (Category.comp_id i).symm.trans ((congrArg (i ≫ ·) hv.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v.hom.hom.f) hz).trans (zero_comp)))))
  let j : AdicSheaf.unit 2 (X ↘ pt K).geometricFiber ⟶ T.obj.carrier := t ≫ u.inv.hom.f
  refine ⟨globalSectionOfModHom j, globalSectionOfModHom (0 : AdicSheaf.unit 2
    (X ↘ pt K).geometricFiber ⟶ T.obj.carrier), fun h ↦ ht ?_⟩
  have hz := (bijective_globalSectionOfModHom T.obj.carrier).1 h
  have hu : u.inv.hom.f ≫ u.hom.hom.f = 𝟙 _ := congrArg (fun f ↦ f.hom.f) u.inv_hom_id
  exact (Category.comp_id t).symm.trans ((congrArg (t ≫ ·) hu.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u.hom.hom.f) hz).trans (zero_comp))))

omit [Fintype K] in
private lemma twisted_hom [Finite K] {X : Scheme.{0}} [X.Over (pt K)]
    (A B : WeilSheaf K 2 X) (b : Eˣ)
    (g : ((adicConstant K 2 X).constantTwist b).obj ⟶ ProEtaleWeilSheaf.ihom K 2 X A.obj B.obj)
    (h' : g ≠ 0) : ∃ f : A ⟶ B.constantTwist b⁻¹, f ≠ 0 := by
  let v := ProEtaleWeilSheaf.ihomAdicConstantIso B.obj
  let C := (adicConstant K 2 X).constantTwist b
  obtain ⟨f, hf⟩ := transpose_weil A.obj B.obj C.obj _ h'
  let w : ProEtaleWeilSheaf.ihom K 2 X C.obj B.obj ≅ (B.constantTwist b⁻¹).obj :=
    ProEtaleWeilSheaf.ihomMapIsoLeft ((adicConstant K 2 X).constantTwistObjIso b).symm B.obj ≪≫
      ProEtaleWeilSheaf.ihomConstantTwistLeftIso _ _ b ≪≫
      (ProEtaleWeilSheaf.constantTwist K 2 X b⁻¹).mapIso v ≪≫
      (B.constantTwistObjIso b⁻¹).symm
  refine ⟨ObjectProperty.homMk (f ≫ w.hom), ?_⟩
  intro hz
  have hh : f ≫ w.hom = 0 := congrArg (fun j ↦ j.hom) hz
  exact hf ((cancel_mono w.hom).mp (hh.trans zero_comp.symm))

omit [Fintype K] in
private lemma geometric_twist_iso [Finite K] {X : Scheme.{0}} [X.Over (pt K)]
    [LocallyOfFiniteType (X ↘ pt K)] [QuasiCompact (X ↘ pt K)]
    [IrreducibleSpace (X ↘ pt K).geometricFiber] {A B : WeilSheaf K 2 X}
    (ha : A.IsGeometricallyIrreducible) (hb : B.IsGeometricallyIrreducible)
    (i : A.obj.carrier ⟶ B.obj.carrier) (hi : i ≠ 0) :
    ∃ b : Eˣ, Nonempty (A ≅ B.constantTwist b) := by
  have hl := (isIrreducibleLisse_of_geometricallyIrreducible ha).1
  let T := (A.dual hl).tensorObj B hl.dual
  obtain ⟨e⟩ := nonempty_iso_dual_dual A hl
  let u : T.obj ≅ ProEtaleWeilSheaf.ihom K 2 X A.obj B.obj :=
    ProEtaleWeilSheaf.ihomMapIsoLeft ((ObjectProperty.ι _).mapIso e) _
  have := hom_sections A.obj B.obj T u i hi
  obtain ⟨a, h⟩ := Module.End.exists_eigenvalue T.globalSections.frobeniusEnd
  let b := Units.mk0 a (FrobeniusModule.ne_zero_of_hasEigenvalue h)
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hx
  let g := homOfGlobalSection T b x hx.1
  have hg : g ≠ 0 := homOfGlobalSection_ne_zero T b x hx.1 hx.2
  have h' : g.hom ≫ u.hom ≠ 0 := fun hz ↦ hg (ObjectProperty.hom_ext _
    ((cancel_mono u.hom).mp (hz.trans zero_comp.symm)))
  obtain ⟨f, hf⟩ := twisted_hom A B b _ h'
  have hg' : (B.constantTwist b⁻¹).IsGeometricallyIrreducible := hb
  exact ⟨b⁻¹, schur_iso (isIrreducibleLisse_of_geometricallyIrreducible ha)
    (isIrreducibleLisse_of_geometricallyIrreducible hg') f hf⟩

local notation "A₁" => WeilSheaf.constantTwist
  (KatzMC.kummerTwist (complementMap K) (legendreSheaf K 2)) (-(halfTwist K 2 ι ^ 2))
local notation "B₁" => KatzMC.kummerTwist (parameterMap K) (A₁)

private lemma trace_nonzero_off_one (hq : q % 4 = 1)
    (x : Kˣ) (hx : x.val ≠ 1) : trace ι (legendreKernel K 2 ι).extend x ≠ 0 := by
  classical
  have hn : LegendreIrred.cubic x.val ≠ 0 := by
    have := cubic_mod_four hq x.ne_zero hx
    omega
  have hv : cubic x.val ≠ 0 := by
    simpa only [LegendreIrred.cubic, Int.cast_sum, cubic, MulChar.ringHomComp_apply,
      eq_intCast] using (Int.cast_ne_zero.mpr hn : (LegendreIrred.cubic x.val : ℂ) ≠ 0)
  rw [trace_legendreKernel]
  refine div_ne_zero (mul_ne_zero ?_ hv) (by positivity)
  rw [MulChar.ringHomComp_apply, eq_intCast]
  rcases quadraticChar_dichotomy (sub_ne_zero.mpr hx.symm) with h | h <;> simp [h]

/-- On the punctured parameter line, the signed kernel and its quadratic twist
have no nonzero geometric morphism. Here the Frobenius structures are forgotten. -/
theorem legendreKernel_geometric_hom_quadTwist_eq_zero (hq : q % 4 = 1)
    (f : (A₁).obj.carrier ⟶ (B₁).obj.carrier) : f = 0 := by
  classical
  have ha : (A₁).IsGeometricallyIrreducible :=
    irred_constant_twist (isGeometricallyIrreducible_kummerTwist (complementMap K)
      (LegendreIrred.isGeometricallyIrreducible_legendreSheaf K 2)) _
  have hb : (B₁).IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_kummerTwist (parameterMap K) ha
  have : IrreducibleSpace (legendreBase K ↘ pt K).geometricFiber :=
    (doubleTwist K).irreducibleSpace_geometricFiber
  by_contra hn
  obtain ⟨b, ⟨e⟩⟩ := geometric_twist_iso (A := A₁) (B := B₁) ha hb f hn
  have h (x : Kˣ) (hx : x.val ≠ 1) :
      ι b * (quadraticChar K x.val : ℂ) = 1 := by
    have he : trace ι (legendreKernel K 2 ι).extend x =
        ι b * trace ι (quadTwist (legendreKernel K 2 ι)).extend x := by
      have hh := traceFunction_eq_of_iso e 1 (legendreBasePoint K x x.ne_zero hx)
      rw [traceFunction_constantTwist (B₁) b, pow_one] at hh
      refine (trace_fromParameter ι (A₁)
        (isIrreducibleLisse_of_geometricallyIrreducible ha).1 x hx).trans ?_
      rw [hh, map_mul]
      exact congrArg (ι b * ·) (trace_fromParameter ι (B₁)
        (isIrreducibleLisse_of_geometricallyIrreducible hb).1 x hx).symm
    rw [trace_quadTwist, MulChar.ringHomComp_apply, eq_intCast, ← mul_assoc] at he
    exact mul_right_cancel₀ (trace_nonzero_off_one ι hq x hx) (he.symm.trans (one_mul _).symm)
  have h₁ := h (-1) (by simpa using (show (-1 : K) ≠ 1 from minus_ne))
  rw [Units.val_neg, Units.val_one, Basic.quadraticChar_neg_one_of_card_mod_four hq,
    Int.cast_one, mul_one] at h₁
  obtain ⟨a, ha'⟩ := quadraticChar_exists_neg_one (Fact.out : ringChar K ≠ 2)
  have h₀ : a ≠ 0 := by intro h; simp [h] at ha'
  have h₂ : a ≠ 1 := by intro h; simp [h] at ha'
  have h₃ := h (Units.mk0 a h₀) h₂
  rw [Units.val_mk0, ha', h₁] at h₃
  norm_num at h₃

attribute [local instance] parameter_open parameter_qc

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma dilate_one (a : Kˣ) :
    (deck K (Additive.ofMul a)).hom.mapFieldPoints (L 1) (gmBasePoint K 1) = gmBasePoint K a := by
  apply (gmPointsEquiv K (L 1)).injective
  apply Units.ext
  have h := coord_dilate K (gmBasePoint K 1).val (gmBasePoint K 1).property (Additive.ofMul a)
  change (gmPointsEquiv K (L 1)
    ((deck K (Additive.ofMul a)).hom.mapFieldPoints (L 1) (gmBasePoint K 1))).val =
      algebraMap K (L 1) a.val * (gmPointsEquiv K (L 1) (gmBasePoint K 1)).val at h
  rw [h, gmBasePoint, gmBasePoint, gmPoint, gmPoint, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp

omit [Fintype K] in
private lemma geometric_rank [Finite K] (A B : WeilSheaf K 2 G)
    (e : A.obj.carrier ≅ B.obj.carrier) (x : (G).finitePoints) :
    Module.finrank E (A.stalk x).carrier = Module.finrank E (B.stalk x).carrier := by
  let s := (G ↘ pt K).geometricFiberPointOfFinitePoint x
  let i : A.stalkObj s ≅ B.stalkObj s :=
    (Sheaf.Γ _ _).mapIso ((s)^*[WeilCoefficients.{0} 2].mapIso
      ((AdicSheaf.forget _).mapIso e))
  exact (WeilCoefficients.linearEquivOfIso i).finrank_eq

omit [Fintype K] in
private lemma zero_rank_one [Finite K] (A : WeilSheaf K 2 (legendreBase K)) :
    Module.finrank E (((extensionByZero (parameterMap K)).obj A).stalk
      (finitePointOfFieldPoint (gmBasePoint K 1))).carrier = 0 := by
  apply Module.finrank_zero_iff.mpr
  apply subsingleton_stalk_extensionByZero
  rw [show (finitePointOfFieldPoint (gmBasePoint K 1)).val =
      (gmBasePoint K 1).val (IsLocalRing.closedPoint (L 1)) from rfl,
    ← Scheme.Hom.mem_range_mapFieldPoints_iff_of_isOpenImmersion]
  rintro ⟨y, hy⟩
  have hc := congrArg (fun t ↦ (gmPointsEquiv K (L 1) t).val) hy
  rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, parameterMap, gmOfUnit_coord, gmBasePoint, gmPoint,
    Equiv.apply_symm_apply, map_one, Units.val_one] at hc
  have hu := ((isUnit_parameter_sub_one K).map y.val.appTop.hom).map
    (Scheme.ΓSpecIso (.of (L 1))).hom.hom
  rw [map_sub, map_one, map_sub, map_one, hc, sub_self] at hu
  exact hu.ne_zero rfl

omit [Fintype K] in
private lemma move_rank [Finite K] (F : WeilSheaf K 2 G) (t : G ⟶ G) [t.IsOver (pt K)]
    [IsOpenImmersion t] (p : (G).finitePoints)
    (e : F.obj.carrier ≅ ((WeilSheaf.upperStar t).obj F).obj.carrier) :
    Module.finrank E (F.stalk p).carrier =
      Module.finrank E (F.stalk (t.mapFinitePoints p)).carrier :=
  (geometric_rank F ((WeilSheaf.upperStar t).obj F) e p).trans (finrank_stalk_upperStar t F p)

omit [Fintype K] in
private lemma inside_rank [Finite K] (A : WeilSheaf K 2 (legendreBase K))
    (x : (legendreBase K).finitePoints) :
    Module.finrank E (((extensionByZero (parameterMap K)).obj A).stalk
      ((parameterMap K).mapFinitePoints x)).carrier = Module.finrank E (A.stalk x).carrier := by
  obtain ⟨v⟩ := nonempty_equiv_stalk_extensionByZero (parameterMap K) A x
  exact v.toLinearEquiv.finrank_eq

omit [Fintype K] in
private lemma rank_difference [Finite K] (A : WeilSheaf K 2 (legendreBase K))
    (hr : ∀ x, Module.finrank E (A.stalk x).carrier = 2)
    (t : G ⟶ G) [t.IsOver (pt K)] [IsOpenImmersion t]
    (x : (legendreBase K).finitePoints)
    (he : t.mapFinitePoints (finitePointOfFieldPoint (gmBasePoint K 1)) =
      (parameterMap K).mapFinitePoints x) :
    let F := (extensionByZero (parameterMap K)).obj A
    IsEmpty (F.obj.carrier ≅ ((WeilSheaf.upperStar t).obj F).obj.carrier) := by
  intro F
  refine ⟨fun e ↦ ?_⟩
  let p := finitePointOfFieldPoint (gmBasePoint K 1)
  let r (z : (G).finitePoints) := Module.finrank E (F.stalk z).carrier
  have hz : r p = 0 := zero_rank_one A
  have h₁ : r p = r (t.mapFinitePoints p) := move_rank F t p e
  have h₂ : r ((parameterMap K).mapFinitePoints x) = 2 := (inside_rank A x).trans (hr x)
  exact (by decide : (0 : ℕ) ≠ 2) (hz.symm.trans (h₁.trans ((congrArg r he).trans h₂)))

omit [Fintype K] in
private lemma dilate_not_iso [Finite K] (A : WeilSheaf K 2 (legendreBase K))
    (hr : ∀ x, Module.finrank E (A.stalk x).carrier = 2) (a : Kˣ) (ha : a ≠ 1) :
    let F := (extensionByZero (parameterMap K)).obj A
    IsEmpty (F.obj.carrier ≅ ((WeilSheaf.upperStar (deck K (Additive.ofMul a)).hom).obj
      F).obj.carrier) := by
  intro F
  let p := finitePointOfFieldPoint (gmBasePoint K 1)
  let t := (deck K (Additive.ofMul a)).hom
  have hx : a.val ≠ 1 := fun h ↦ ha (Units.ext h)
  let x := finitePointOfFieldPoint (legendreBasePoint K a a.ne_zero hx)
  have hm := parameterMap_point K a a.ne_zero hx
  rw [show Units.mk0 a.val a.ne_zero = a from Units.ext rfl] at hm
  have he : t.mapFinitePoints p = (parameterMap K).mapFinitePoints x :=
    (congrArg finitePointOfFieldPoint (dilate_one a)).trans
      (congrArg finitePointOfFieldPoint hm).symm
  exact rank_difference A hr t x he

/-- No nonidentity dilation preserves the geometric extension by zero of the
signed Legendre kernel. At one the stalk ranks are zero and two. -/
theorem legendreKernel_extensionByZero_not_iso_dilate (a : Kˣ) (ha : a ≠ 1) :
    let A : WeilSheaf K 2 (legendreBase K) := A₁
    let F := (extensionByZero (parameterMap K)).obj A
    IsEmpty (F.obj.carrier ≅ ((WeilSheaf.upperStar (deck K (Additive.ofMul a)).hom).obj
      F).obj.carrier) := by
  intro A F
  refine dilate_not_iso A ?_ a ha
  intro x
  obtain ⟨u⟩ := nonempty_equiv_stalk_constantTwist
    (KatzMC.kummerTwist (complementMap K) (legendreSheaf K 2)) (-(halfTwist K 2 ι ^ 2)) x
  exact u.toLinearEquiv.finrank_eq.trans
    ((KatzMC.finrank_stalk_kummerTwist (complementMap K) (legendreSheaf K 2) x).trans
      (finrank_stalk_legendreSheaf K 2 x))

end Geometry

end Paley.Arithmetic.MellinMultConv
