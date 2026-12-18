/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceKernel
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.WeilSheaf.ExtensionByZeroAdjunction
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import all Paley.Arithmetic.MellinConferenceFourier
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.RepresentationTheory.WeilGroupBoundedExtension
import WeilConjectures.WeilSheaf.RealPurity
import WeilConjectures.WeilSheaf.BaseChangeField.Stalk
import WeilConjectures.WeilSheaf.BaseChangeField.Comparison
import WeilConjectures.WeilSheaf.FrobeniusTwistSubobject
import WeilConjectures.WeilSheaf.GeometricConstituentMono
import WeilConjectures.WeilSheaf.LisseFiltration
import WeilConjectures.WeilSheaf.CondensedModelWeil
import all Paley.Arithmetic.MellinConferenceGerms
import all Paley.Arithmetic.MellinConferenceSplitting
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.LegendreIrreducibility
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteMixed
import Mathlib.Tactic

/-!
The top weight of a mixed sheaf on the torus as a sum of simple germs.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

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

open Limits LegendreSymPower MellinSheaf
local notation "T" => gmScheme K
local notation "π₀" => T ↘ pt
attribute [local instance 1100] CategoryTheory.instOverClass

variable {ι : E →+* ℂ}

def place {n : ℕ} (x : (L n)ˣ) := finitePointOfFieldPoint (gmPoint K n x)

def exponent {n : ℕ} (x : (L n)ˣ) : ℕ := n / (π₀).degreeOver (place x).val

def spectrum (F : WeilSheaf K 2 T) {n : ℕ} (x : (L n)ˣ) :=
  (rootsOf (F.stalk (place x))).map (· ^ exponent x)

def leading (ι : E →+* ℂ) (F : WeilSheaf K 2 T) {n : ℕ} (x : (L n)ˣ) :=
  psum (upper ι (rootsOf (F.stalk (place x)))) (exponent x)

variable {F G : WeilSheaf K 2 (gmScheme K)}

theorem exact_roots (i : F ⟶ G) [Mono i] (z : (T).finitePoints) :
    rootsOf (G.stalk z) = rootsOf (F.stalk z) + rootsOf ((cokernel i).stalk z) := by
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i)
    inferInstance inferInstance
  apply psum_ext (roots_nonzero _)
  · exact fun h ↦ (Multiset.mem_add.mp h).elim (roots_nonzero _) (roots_nonzero _)
  intro n _
  rw [psum_add, psum_roots, psum_roots, psum_roots]
  exact (LegendreIrred.trace_exact hs z n).symm

theorem leading_add (ι : E →+* ℂ) (i : F ⟶ G) [Mono i] {n : ℕ} (x : (L n)ˣ) :
    leading ι G x = leading ι F x + leading ι (cokernel i) x := by
  simp only [leading, exact_roots i, upper, Multiset.filter_add, psum_add]

theorem small_stalk {w : ℝ} (hw : w < 0) (hf : F.HasWeightsAtMost ι w)
    (z : (T).finitePoints) : SmallRoots ι (rootsOf (F.stalk z)) := by
  have hq : 1 < ((π₀).residueCard z.val : ℝ) := by
    rw [Scheme.Hom.residueCard]
    exact_mod_cast one_lt_pow₀ (Finite.one_lt_card (α := K)) ((π₀).degreeOver_ne_zero z.property)
  exact ⟨roots_nonzero _, fun x hx ↦ (hf z x (NecklaceTwistedOrigin.eigen hx)).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))⟩

theorem leading_zero {w : ℝ} (hw : w < 0) (hf : F.HasWeightsAtMost ι w)
    {n : ℕ} (x : (L n)ˣ) : leading ι F x = 0 := by
  have hz : upper ι (rootsOf (F.stalk (place x))) = 0 :=
    Multiset.filter_eq_nil.mpr fun a ha ↦ not_not.mpr ((small_stalk hw hf _).2 a ha)
  simp [leading, hz, psum]

theorem leading_pure (hf : F.IsPunctuallyPureOfWeight ι 0)
    {n : ℕ} (x : (L n)ˣ) : leading ι F x = F.traceFunction n (gmPoint K n x) := by
  have hz : upper ι (rootsOf (F.stalk (place x))) = rootsOf (F.stalk (place x)) := by
    refine Multiset.filter_eq_self.mpr fun a ha ↦ ?_
    rw [hf _ a (NecklaceTwistedOrigin.eigen ha), zero_div, Real.rpow_zero]
    exact lt_irrefl _
  rw [leading, hz, psum_roots, traceFunction_eq_trace]
  rfl

/-- A fixed finite exceptional set of closed points works at all degrees. -/
def Generic (ι : E →+* ℂ) (F : WeilSheaf K 2 T) : Prop :=
  ∃ (l : List W) (B : Set (T).finitePoints), B.Finite ∧ (∀ D ∈ l, SimplePure ι D) ∧
    ∀ (n : ℕ) (x : (L n)ˣ), place x ∉ B →
      leading ι F x = (l.map fun D ↦ values D n x.val).sum

theorem generic_negative {w : ℝ} (hw : w < 0) (hf : F.HasWeightsAtMost ι w) :
    Generic ι F :=
  ⟨[], ∅, Set.finite_empty, by simp, fun _ x _ ↦ leading_zero hw hf x⟩

theorem generic_add (i : F ⟶ G) [Mono i] (h₁ : Generic ι F)
    (h₂ : Generic ι (cokernel i)) : Generic ι G := by
  obtain ⟨l, B, hb, hl, he⟩ := h₁
  obtain ⟨m, C, hc, hm, hf⟩ := h₂
  refine ⟨l ++ m, B ∪ C, hb.union hc, fun A hA ↦ ?_, fun n x hx ↦ ?_⟩
  · exact (List.mem_append.mp hA).elim (hl _) (hm _)
  rw [leading_add ι i, he n x (fun h ↦ hx (.inl h)), hf n x (fun h ↦ hx (.inr h)),
    List.map_append, List.sum_append]

section Lisse

variable {U : Scheme} [U.Over (Spec (.of K))] [LocallyOfFiniteType (U ↘ Spec (.of K))]
    [QuasiCompact (U ↘ Spec (.of K))] (j : U ⟶ affineLine K) [j.IsOver (Spec (.of K))]
    [IsOpenImmersion j]
    [QuasiCompact j] [IsDominant j]

theorem lisse_terms {H : WeilSheaf K 2 U} (hl : H.IsLisse) (hw : H.IsPunctuallyPureOfWeight ι 0) :
    ∃ l : List W, (∀ D ∈ l, SimplePure ι D) ∧
      ∀ (n : ℕ) (x : (U ↘ pt).fieldPoints (L n)),
        H.traceFunction n x = (l.map fun D ↦ values D n
          (AffineSpace.fieldPointsEquiv K _ (j.mapFieldPoints (L n) x))).sum := by
  have h := hl.filtrationClosure_isIrreducibleLisse
  clear hl
  induction h with
  | of_isZero hz => exact ⟨[], by simp, fun n x ↦ traceFunction_eq_zero_of_isZero _ hz n x⟩
  | of_mono i _ hi ih =>
    obtain ⟨l, hl, he⟩ := ih (hw.of_mono i)
    have hc := hw.of_epi (cokernel.π i)
    let A : W := ⟨U, j, _, hi.1⟩
    have hs : SimplePure ι A := ⟨hi, hc⟩
    refine ⟨A :: l, fun D hD ↦ ?_, fun n x ↦ ?_⟩
    · rcases List.mem_cons.mp hD with rfl | hD
      · exact hs
      exact hl _ hD
    have hA : values A n (AffineSpace.fieldPointsEquiv K _ (j.mapFieldPoints (L n) x)) =
        (cokernel i).traceFunction n x := by
      rw [values, affineLineTraceFunction, Equiv.symm_apply_apply]
      exact traceFunction_directImage_mapFieldPoints j (cokernel i) n x
    rw [List.map_cons, List.sum_cons, ← he, hA, add_comm]
    have hs' := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i)
      inferInstance inferInstance
    simp only [traceFunction_eq_trace]
    exact (LegendreIrred.trace_exact hs' _ _).symm

end Lisse

theorem generic_pure (hw : F.IsPunctuallyPureOfWeight ι 0) : Generic ι F := by
  have := torus_smooth K
  have : IsNoetherian T := isNoetherian_of_locallyOfFiniteType π₀
  obtain ⟨U, hd, hl⟩ := exists_dense_isLisse_upperStar F
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  have : IsDominant (gmOpen K).ι := gm_dense K
  let D : W := ⟨U, U.ι ≫ (gmOpen K).ι, _, hl⟩
  have : IsAffine U.toScheme := D.isAffine
  obtain ⟨l, hs, he⟩ := lisse_terms (U.ι ≫ (gmOpen K).ι) hl (hw.upperStar U.ι)
  refine ⟨l, _, finite_setOf_notMem_of_dense (k₀ := K) U.isOpen hd, hs, fun n x hx ↦ ?_⟩
  have hx' : gmPoint K n x ∈ Set.range (U.ι.mapFieldPoints (L n)) := by
    rw [Scheme.Hom.mem_range_mapFieldPoints_iff_of_isOpenImmersion, Scheme.Opens.range_ι]
    exact not_not.mp hx
  obtain ⟨y, hy⟩ := hx'
  have hxy : (U.ι ≫ (gmOpen K).ι).mapFieldPoints (L n) y =
      (gmOpen K).ι.mapFieldPoints (L n) (gmPoint K n x) := by
    rw [← hy]
    exact Subtype.ext (by simp only [Scheme.Hom.mapFieldPoints_coe, Category.assoc])
  have ht := he n y
  simp only [traceFunction_upperStar, hy, hxy, ← gm_line_point, Equiv.apply_symm_apply] at ht
  exact (leading_pure hw _).trans ht

theorem generic_mixed (hw : F.IsMixedOfWeightsAtMost ι 0) : Generic ι F := by
  rw [isMixedOfWeightsAtMost_iff_filtrationClosure] at hw
  induction hw with
  | of_isZero hz =>
    exact generic_negative neg_one_lt_zero
      (isPunctuallyPureOfWeight_of_isZero hz (-1)).hasWeightsAtMost
  | of_mono i _ hi ih =>
    apply generic_add i ih
    obtain ⟨w, hw, hp⟩ := hi
    rcases hw.eq_or_lt with rfl | hw
    · exact generic_pure hp
    exact generic_negative hw hp.hasWeightsAtMost

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
