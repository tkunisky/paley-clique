/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryFiniteDefect
public import Paley.Arithmetic.MellinConferenceLeftExact
import all Paley.Arithmetic.NecklaceTwistedOrigin
import WeilConjectures.WeilSheaf.CurveEndpoints
import WeilConjectures.WeilSheaf.RealPurity
import WeilConjectures.WeilSheaf.LSeries
import Mathlib.Tactic

/-!
The alternating trace of a completion, separated by weight
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section

open AlgebraicGeometry CategoryTheory Limits WeilSheaf
open NecklaceTwistedOrigin MellinByConference.Curve
open scoped ProEtale

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {U : Scheme} [U.Over (Spec (.of K))]
  [IsSeparated (U ↘ Spec (.of K))] [QuasiCompact (U ↘ Spec (.of K))]
  [LocallyOfFiniteType (U ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (U ↘ Spec (.of K))]

local notation "pt" => Spec (CommRingCat.of K)
local notation "E" => PadicAlgCl 2
variable {ι : E →+* ℂ}

open MellinModTwoEuler
variable {C : Scheme} [C.Over (Spec (.of K))]
  [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [GeometricallyConnected (C ↘ Spec (.of K))]
  (j : U ⟶ C) [IsOpenImmersion j] [IsDominant j] [QuasiCompact j]
  [j.IsOver (Spec (.of K))]

local notation "P" => (lowerStar (k₀ := K) (l := 2) j)

variable {F : WeilSheaf K 2 U}

omit [Fact (ringChar K ≠ 2)] in
theorem pure_large {M : FrobeniusModule.{1} E} {w : ℝ}
    (hm : M.IsPureOfWeight ι (Nat.card K) w) (hw : 0 < w) :
    Large ι (rootsOf M) := by
  intro z hz
  have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    ((Polynomial.mem_roots M.frobeniusEnd.charpoly_monic.ne_zero).mp hz)
  rw [hm z he]
  exact Real.one_lt_rpow (by exact_mod_cast Finite.one_lt_card) (by positivity)

theorem tr_equiv {A B : FrobeniusModule.{1} E} (e : A.Equiv B) (n : ℕ) :
    tr A n = tr B n := by
  rw [← psum_roots, ← psum_roots, rootsOf, rootsOf, e.charpoly_frobeniusEnd]

abbrev co (F : WeilSheaf K 2 U) (i : ℤ) := ((P).obj F).compactlySupportedCohomology i

omit [GeometricallyConnected (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (U ↘ Spec (.of K))]
  [QuasiCompact j] in
open Pretriangulated in
theorem nonzero_degree (A : WeilSheaf K 2 C) (r : ℤ) (h : r ≠ 0) {α : E}
    (ha : (A.compactlySupportedCohomology r).frobeniusEnd.HasEigenvalue α) :
    (((upperStar j).obj A).compactlySupportedCohomology r).frobeniusEnd.HasEigenvalue α := by
  obtain ⟨Z, _, i, _, _, _, _, hi⟩ :=
    exists_isReduced_isClosedImmersion_range_eq_compl_of_curve (k₀ := K) j
  obtain ⟨a, b, c, ht⟩ := WeilComplex.exists_distTriang_derivedLowerShriek_structure_openClosed
    j i hi (toComplex.obj A)
  let T := Triangle.mk a b c
  let eu := WeilComplex.cohomologyEquivOfIso
    ((WeilComplex.derivedLowerShriek K 2 (U ↘ Spec (.of K))).mapIso
      ((toComplexCompUpperStarIso j).app A)) r
  let ez := WeilComplex.cohomologyEquivOfIso
    ((WeilComplex.derivedLowerShriek K 2 (Z ↘ Spec (.of K))).mapIso
      ((toComplexCompUpperStarIso i).app A)) r
  have hz := subsingleton_compactlySupportedCohomology_of_isFinite ((upperStar i).obj A) h
  rcases FrobeniusModule.hasEigenvalue_of_exact _ _ (WeilComplex.cohomologyMap_frobenius a r)
      (WeilComplex.cohomologyMap_frobenius b r) (WeilComplex.exact_cohomologyMap T r ht) ha with
    hu|hz'
  · exact eu.hasEigenvalue hu
  obtain ⟨z, -, hn⟩ := (ez.hasEigenvalue hz').exists_hasEigenvector
  exact (hn (hz.elim _ _)).elim

omit [GeometricallyConnected (C ↘ Spec (.of K))] in
theorem trace_proper (hF : F.IsLisse) (n : ℕ) :
    altTrace ((P).obj F) n = tr (F.cohomology 0) n - tr (co j F 1) n + tr (co j F 2) n := by
  obtain ⟨e⟩ := WeilSheaf.nonempty_equiv_compactlySupportedCohomology_cohomology K 2 C ((P).obj F) 0
  let t : ((P).obj F).globalSections.Equiv F.globalSections := globalSectionsLowerStarEquiv j F
  have h := tr_equiv (((e.trans (cohomologyZeroEquiv _)).trans t).trans
    (cohomologyZeroEquiv F).symm) n
  rw [altTrace, finsum_eq_sum_of_support_subset _ (s := {0, 1, 2})]
  · rw [← h]
    norm_num [show (2 : ℤ).negOnePow = 1 by decide, co, tr]
    ring
  intro i hi
  by_contra hn
  have hn : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by simpa using hn
  have : Subsingleton (co j F i).carrier := by
    apply open_closed j ((P).obj F) i hn.1
    obtain ⟨w⟩ := nonempty_equiv_compactlySupportedCohomology_of_iso (upperStarDirectImageIso j F) i
    have hz : Subsingleton (F.compactlySupportedCohomology i).carrier := by
      rcases lt_or_ge i 0 with hi | hi
      · exact F.subsingleton_compactlySupportedCohomology_of_neg hi
      exact subsingleton_compactlySupportedCohomology_of_isLisse hF (by omega)
    exact ⟨fun x y ↦ w.toLinearEquiv.injective (hz.elim _ _)⟩
  exact hi (by simp only [LinearMap.trace_eq_zero_of_subsingleton, smul_zero])

theorem proper_weights (hF : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι 0) :
    Large ι (rootsOf (co j F 1)) ∧ Large ι (rootsOf (co j F 2)) ∧
      ∀ x, Bounded ι (((P).obj F).stalk x) := by
  obtain ⟨e⟩ := nonempty_equiv_compactlySupportedCohomology_of_iso (upperStarDirectImageIso j F) 2
  refine ⟨pure_large (K := K) (pure_middle_h1 j hF hw) zero_lt_one,
    pure_large (K := K) (w := 0 + 2) (fun α ha ↦
      isPureOfWeightOver_compactlySupportedCohomology_two ι F hF hw α
        (e.hasEigenvalue (nonzero_degree j _ 2 (by decide) ha))) (by norm_num), ?_⟩
  intro x z hz
  have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hz)
  simpa using IsLisse.hasWeightsAtMost_directImage j j.denseRange hF
    hw.hasWeightsAtMost x z he

end

end Paley.Arithmetic.Ordinary
