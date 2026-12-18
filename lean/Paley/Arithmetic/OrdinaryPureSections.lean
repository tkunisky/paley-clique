/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryFrobenius
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.LegendreIrreducibility
import WeilConjectures.ZetaLinearAlgebra.FrobeniusModule.WeightGap
import WeilConjectures.WeilSheaf.CohomologyExact
import WeilConjectures.WeilSheaf.CohomologyNonneg
import WeilConjectures.WeilSheaf.CurveCohomologyWeights
import Mathlib.Tactic

/-!
Global sections are exact for sequences of pure lisse sheaves of weight zero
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

open WeilComplex Pretriangulated in
theorem pure_sections {S : ShortComplex (WeilSheaf K 2 U)} (hS : S.ShortExact)
    (ha : S.X₁.IsLisse) (wa : S.X₁.IsPunctuallyPureOfWeight ι 0)
    (wb : S.X₃.IsPunctuallyPureOfWeight ι 0) (n : ℕ) :
    tr (S.X₁.cohomology 0) n + tr (S.X₃.cohomology 0) n = tr (S.X₂.cohomology 0) n := by
  let L := derivedLowerStar (k₀ := K) (l := 2) (U ↘ pt)
  let T := L.mapTriangle.obj (singleTriangle hS)
  have ht : T ∈ distTriang _ := L.map_distinguished _ (singleTriangle_distinguished hS)
  have hd : cohomologyδ T 0 1 rfl = 0 := by
    by_contra h
    obtain ⟨α, h₀, h₁⟩ := FrobeniusModule.exists_hasEigenvalue_of_ne_zero _
      (cohomologyδ_frobenius T 0 1 rfl) h
    have hu := WeilSheaf.IsPunctuallyPureOfWeight.isPureOfWeightOver_globalSections wb α
      ((cohomologyZeroEquiv S.X₃).hasEigenvalue h₀)
    have hl := ordinary_lower ha wa h₁
    rw [zero_div, Real.rpow_zero] at hu
    rw [hu, ← Real.sqrt_eq_rpow] at hl
    exact (not_lt.mpr hl) ((Real.lt_sqrt zero_le_one).mpr (by
      rw [one_pow]; exact_mod_cast Finite.one_lt_card))
  have hi : Function.Injective (cohomologyMap T.mor₁ 0) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (exact_cohomologyδ_right T (-1) 0 rfl ht x).mp hx
    have hz : Subsingleton (T.obj₃.cohomologyFrobeniusModule (-1)).carrier :=
      S.X₃.subsingleton_cohomology_of_neg (r := -1) (by decide)
    rw [hz.elim y 0, map_zero]
  have hs : Function.Surjective (cohomologyMap T.mor₂ 0) := by
    intro x
    exact (exact_cohomologyδ_left T 0 1 rfl ht x).mp (by rw [hd]; rfl)
  exact LegendreIrred.trace_of_exact _ _ (cohomologyMap_frobenius T.mor₁ 0)
    (cohomologyMap_frobenius T.mor₂ 0) hi hs
    (LinearMap.exact_iff.mp (exact_cohomologyMap T 0 ht)).symm n

end

end Paley.Arithmetic.Ordinary
