/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceComparison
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
import WeilConjectures.DeligneLaumon.AffineLine.CurvePunctualPart
import WeilConjectures.DeligneLaumon.Reduction.MixedLisseOpen
import Mathlib.Tactic
import WeilConjectures.WeilSheaf.DualIrreducible

/-!
The parabolic sum formula for arithmetic simple sheaves of rank at least two.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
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

open QuadraticGauss TameCurveBound Filter Topology
variable {D : LisseOnDenseOpen K 2}
attribute [local instance] NecklaceTwistedOrigin.chart_dom

/-- Higher rank excludes constant subobjects and quotients, even after all prescribed
quadratic twists have been applied. -/
structure Many (D : W) : Prop where
  simple : D.sheaf.IsIrreducibleLisse
  rank : 2 ≤ rk D

namespace Many

theorem mask (h : Many D) (a : K) : Many (twistAt a D) :=
  ⟨simple_twistAt h.simple a, by rw [rk_twistAt]; exact h.rank⟩

omit [Fintype K] in
private theorem sections [Finite K] (D : LisseOnDenseOpen K 2) (A : WeilSheaf K 2 D.U)
    (ha : A.IsIrreducibleLisse) (hr : 2 ≤ Module.finrank E (A.stalk (basePoint D)).carrier) :
    Subsingleton A.globalSections.carrier := by
  have := D.irreducibleSpace_geometricFiber
  by_contra! hs
  obtain ⟨α, hv⟩ := Module.End.exists_eigenvalue A.globalSections.frobeniusEnd
  let u := Units.mk0 α (FrobeniusModule.ne_zero_of_hasEigenvalue hv)
  obtain ⟨x, hx⟩ := hv.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hx
  let g := homOfGlobalSection A u x hx.1
  have hg : g ≠ 0 := homOfGlobalSection_ne_zero A u x hx.1 hx.2
  let Z := (adicConstant K 2 D.U).constantTwist u
  have hz : Z.IsGeometricallyIrreducible := ProEtale.isIrreducibleAdicLocalSystem_unit
  obtain ⟨e⟩ := schur_iso (isIrreducibleLisse_of_geometricallyIrreducible hz) ha g hg
  have he := (nonempty_equiv_stalk_of_iso e (basePoint D)).some.toLinearEquiv.finrank_eq
  obtain ⟨v⟩ := (adicConstant K 2 D.U).nonempty_equiv_stalk_constantTwist u (basePoint D)
  have h₁ : Module.finrank E ((adicConstant K 2 D.U).stalk (basePoint D)).carrier = 1 :=
    ProEtale.finrank_geometricStalkFunctor_unit
      ((D.U ↘ pt).geometricFiberPointOfFinitePoint (basePoint D))
  have h₂ := he.symm.trans (v.toLinearEquiv.finrank_eq.trans h₁)
  omega

theorem noSections (h : Many D) : Subsingleton D.sheaf.globalSections.carrier :=
  sections D _ h.simple h.rank

theorem noCoinvariants (h : Many D) :
    Subsingleton (D.sheaf.geometricCoinvariants D.lisse).carrier := by
  have : Subsingleton (D.sheaf.dual D.lisse).globalSections.carrier :=
    sections D _ h.simple.dual (by
      change 2 ≤ (D.sheaf.dual D.lisse).finrankStalk _
      rw [finrankStalk_dual]
      exact h.rank)
  change Subsingleton (Module.Dual E (D.sheaf.dual D.lisse).globalSections.carrier)
  infer_instance

theorem dual_noCoinvariants (h : Many D) :
    Subsingleton ((D.sheaf.dual D.lisse).geometricCoinvariants D.lisse.dual).carrier := by
  obtain ⟨e⟩ := nonempty_iso_dual_dual D.sheaf D.lisse
  let Z := ((D.sheaf.dual D.lisse).dual D.lisse.dual).globalSections
  have := h.noSections
  have : Subsingleton Z.carrier :=
    (globalSectionsEquivOfIso e).toLinearEquiv.symm.injective.subsingleton
  change Subsingleton (Module.Dual E Z.carrier)
  infer_instance

end Many

theorem Many.concentrated (h : Many D)
    (r : ℤ) (hr : r ≠ 1) :
    Subsingleton ((completion D).compactlySupportedCohomology r).carrier := by
  let j := D.j ≫ chart K
  by_cases hz : r = 0
  · subst r
    have := h.noSections
    obtain ⟨e⟩ := WeilSheaf.nonempty_equiv_compactlySupportedCohomology_cohomology
      K 2 _ (completion D) 0
    let t : (completion D).globalSections.Equiv D.sheaf.globalSections :=
      globalSectionsLowerStarEquiv j D.sheaf
    exact ((e.trans (cohomologyZeroEquiv _)).trans t).toLinearEquiv.injective.subsingleton
  rcases lt_or_ge r 0 with hn | hn
  · exact (completion D).subsingleton_compactlySupportedCohomology_of_neg hn
  have hu : Subsingleton (D.sheaf.compactlySupportedCohomology r).carrier := by
    by_cases ht : r = 2
    · subst r
      exact subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants
        D.lisse (h.noCoinvariants)
    exact subsingleton_compactlySupportedCohomology_of_isLisse D.lisse (by omega)
  apply open_closed j (completion D) r hz
  have hA : completion D = (lowerStar j).obj D.sheaf := rfl
  rw [hA]
  obtain ⟨e⟩ := nonempty_equiv_compactlySupportedCohomology_of_iso
    (upperStarDirectImageIso j D.sheaf) r
  exact ⟨fun x y ↦ e.toLinearEquiv.injective (hu.elim _ _)⟩

theorem Many.sum (h : Many D)
    {n : ℕ} (hn : n ≠ 0) :
    (∑ x, values D n x) + tr (atInfinity D) n = -tr (middle D) n := by
  unfold values
  rw [← sum_line D hn, altTrace, finsum_eq_single _ 1]
  · simp [tr, middle, completion]
  intro r hr
  have := h.concentrated r hr
  rw [LinearMap.trace_eq_zero_of_subsingleton, smul_zero]

theorem Many.radius_middle {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    {D : LisseOnDenseOpen F 2} {r : ℝ} (h : Many D) (hr : 0 < r) (hs : Slope D.sheaf r) :
    Radius (middle D) r := by
  let j := D.j ≫ chart F
  obtain ⟨Z, _, i, _, _, _, _, hi⟩ :=
    exists_isReduced_isClosedImmersion_range_eq_compl_of_curve (k₀ := F) j
  obtain ⟨⟨_, g, _, hg, _, he⟩, -⟩ :=
    exists_exact_compactlySupportedCohomology_boundary j i hi D.sheaf D.lisse
  intro x hx
  apply le_antisymm
  · exact hs.compact_bound hr D.lisse (h.noCoinvariants) x
      (FrobeniusModule.hasEigenvalue_of_surjective g he hg hx)
  obtain ⟨e⟩ := WeilSheaf.nonempty_equiv_compactlySupportedCohomology_cohomology F 2 _
    (completion D) 1
  exact hs.ordinary_bound hr D.lisse (h.dual_noCoinvariants)
    (NecklaceTwistedOrigin.leray j D.sheaf (e.hasEigenvalue hx))

theorem Many.mass_puncture (h : Many D)
    (a : K) {n : ℕ} (hn : n ≠ 0) : mass D a n = -altTrace (puncture D a) n := by
  unfold mass
  linear_combination puncture_sum D a hn + h.sum hn

theorem Many.mass_recurrent (h : Many D)
    {u : Eˣ} (hs : Normal D ‖(u : E)‖) (a : K) :
    Recurrent (fun n ↦ (u : E)⁻¹ ^ n * mass D a n) := by
  have hm := h.radius_middle (norm_pos_iff.mpr u.ne_zero) hs.lisse
  simp only [mass, mul_add]
  exact (hm.recurrent.add hs.infinity.recurrent).add (hs.stalk a).recurrent

theorem Many.euler (h : Many D) (a : K) :
    middleRank (twistAt a D) + infRank (twistAt a D) + lineRank (twistAt a D) a =
      middleRank D + infRank D + lineRank D a := by
  obtain ⟨u, hu⟩ := exists_normal h.simple
  have ht := simple_twistAt h.simple a
  have hb := hu.atRoot (norm_nonneg _) h.simple a
  have h' := h.mask a
  have he := (h.mass_recurrent hu a).sub (h'.mass_recurrent hb a)
  have hl := trace_congruent (hb.puncture (norm_nonneg _) ht a)
    (hu.puncture (norm_nonneg _) h.simple a) (puncture_parity D a)
  have hz := he.eq_zero fun m k hk ↦ by
    have hn : 2 ^ m * k ≠ 0 := by positivity
    rw [h.mass_puncture _ hn, h'.mass_puncture _ hn, ← mul_sub, neg_sub_neg]
    exact hl m k hk
  simp only [pow_zero, one_mul, mass_zero, sub_eq_zero, Nat.cast_inj] at hz
  exact hz.symm

end

end Paley.Arithmetic.MellinByConference.Curve
