/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeSeedSimple
public import Paley.Arithmetic.MellinConferenceHigherRank
import WeilConjectures.WeilSheaf.DualIrreducible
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
import all Paley.Arithmetic.LegendreSymPower
import all Paley.Arithmetic.MellinConferenceSpectrum

/-!
A last quadratic mask producing Euler characteristic one must have constant traces.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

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

open Splitting

local notation "q" => Fintype.card K
variable {D : LisseOnDenseOpen K 2}

open Recurrence Filter Topology Scheme.Hom Extension TameCurveBound

variable {u : Eˣ}

local notation "Q" => (Nat.card K : ℝ)
local notation "ρ" => (Q ^ ((1 : ℝ) / 2))
open scoped ComplexConjugate

variable {G : LisseOnDenseOpen K 2}

namespace Vertex

local notation "V" => Vertex K ι
local notation "b" => (halfTwist K 2 ι : E)
variable (hq : Fintype.card K % 4 = 1)

open MellinConstituents

namespace Third

open QuadraticGauss
attribute [local instance] NecklaceTwistedOrigin.chart_dom

omit [Fintype K] in
def Flat [Finite K] (ι : E →+* ℂ) (D : LisseOnDenseOpen K 2) (A : WeilSheaf K 2 D.U) :=
  ∃ u : Eˣ, ‖ι u‖ = 1 ∧ ∀ n (x : (D.U ↘ pt).fieldPoints (L n)), A.traceFunction n x = (u : E) ^ n

structure Moving (D : W) : Prop where
  noSections : Subsingleton D.sheaf.globalSections.carrier
  noCoinvariants : Subsingleton (D.sheaf.geometricCoinvariants D.lisse).carrier

namespace Moving

omit [Fintype K] in
private theorem sections [Finite K] (D : LisseOnDenseOpen K 2) (A : WeilSheaf K 2 D.U)
    (ha : A.IsIrreducibleLisse) (hw : A.IsPunctuallyPureOfWeight ι 0) (hr : ¬ Flat ι D A) :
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
  apply hr
  have ht (n) (x : (D.U ↘ pt).fieldPoints (L n)) : A.traceFunction n x = (u : E) ^ n := by
    rw [← traceFunction_eq_of_iso e]
    simp only [Z, traceFunction_constantTwist, traceFunction_adicConstant, mul_one]
  refine ⟨u, ?_, ht⟩
  let z := basePoint D
  let d := (D.U ↘ pt).degreeOver z.val
  have hd : d ≠ 0 := (D.U ↘ pt).degreeOver_ne_zero z.property
  have he : rootsOf (A.stalk z) = {(u : E) ^ d} := by
    apply roots_single _ (pow_ne_zero d u.ne_zero)
    intro n hn
    obtain ⟨y, hy⟩ := (D.U ↘ pt).exists_fieldPoints_base_eq_of_degreeOver_dvd
      (mul_ne_zero hd hn) z.property (dvd_mul_right _ _)
    have hf := ht _ y
    rw [traceFunction_eq_trace_frobeniusEnd_stalk_pow _ _ _ z hy, pow_mul,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)] at hf
    exact hf
  have hx := hw z _ (NecklaceTwistedOrigin.eigen
    (show (u : E) ^ d ∈ rootsOf (A.stalk z) by simp [he]))
  rw [map_pow, norm_pow, zero_div, Real.rpow_zero, ← one_pow d] at hx
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hd).mp hx

theorem of_not_flat (hd : SimplePure ι D) (hh : ¬ Flat ι D D.sheaf) : Moving D := by
  have hn : ¬ Flat ι D (D.sheaf.dual D.lisse) := by
    rintro ⟨u, hu, ht⟩
    apply hh
    refine ⟨u⁻¹, by simp [hu], fun n x ↦ ι.injective ?_⟩
    have he := congrArg ι (ht n x)
    rw [map_traceFunction_dual D.lisse hd.pure, map_pow] at he
    have hc := Complex.mul_conj' (ι u)
    rw [hu, Complex.ofReal_one, one_pow] at hc
    rw [Units.val_inv_eq_inv_val, map_pow, map_inv₀, inv_eq_of_mul_eq_one_right hc, ← map_pow, ← he,
      starRingEnd_self_apply]
  have := D.irreducibleSpace_geometricFiber
  have hs := sections D _ hd.simple.dual (pure_dual D.lisse hd.pure) hn
  refine ⟨sections D _ hd.simple hd.pure hh, ?_⟩
  change Subsingleton (Module.Dual E (D.sheaf.dual D.lisse).globalSections.carrier)
  infer_instance

theorem dual_noCoinvariants (h : Moving D) :
    Subsingleton ((D.sheaf.dual D.lisse).geometricCoinvariants D.lisse.dual).carrier := by
  obtain ⟨e⟩ := nonempty_iso_dual_dual D.sheaf D.lisse
  let Z := ((D.sheaf.dual D.lisse).dual D.lisse.dual).globalSections
  have := h.noSections
  have : Subsingleton Z.carrier :=
    (globalSectionsEquivOfIso e).toLinearEquiv.symm.injective.subsingleton
  change Subsingleton (Module.Dual E Z.carrier)
  infer_instance

end Moving

theorem Moving.concentrated (h : Moving D)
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

theorem Moving.sum (h : Moving D)
    {n : ℕ} (hn : n ≠ 0) :
    (∑ x, values D n x) + tr (atInfinity D) n = -tr (middle D) n := by
  unfold values
  rw [← sum_line D hn, altTrace, finsum_eq_single _ 1]
  · simp [tr, middle, completion]
  intro r hr
  have := h.concentrated r hr
  rw [LinearMap.trace_eq_zero_of_subsingleton, smul_zero]

theorem Moving.radius_middle {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    {D : LisseOnDenseOpen F 2} {r : ℝ} (h : Moving D) (hr : 0 < r) (hs : Slope D.sheaf r) :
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

theorem Moving.mass_puncture (h : Moving D)
    (a : K) {n : ℕ} (hn : n ≠ 0) : Curve.mass D a n = -altTrace (puncture D a) n := by
  unfold Curve.mass
  linear_combination puncture_sum D a hn + h.sum hn

theorem Moving.mass_recurrent (h : Moving D)
    {u : Eˣ} (hs : Normal D ‖(u : E)‖) (a : K) :
    Recurrent (fun n ↦ (u : E)⁻¹ ^ n * Curve.mass D a n) := by
  have hm := h.radius_middle (norm_pos_iff.mpr u.ne_zero) hs.lisse
  simp only [Curve.mass, mul_add]
  exact (hm.recurrent.add hs.infinity.recurrent).add (hs.stalk a).recurrent

theorem final_mask {a : K} (h : Drop D a) (hd : SimplePure ι D)
    (hz : middleRank D + infRank D + lineRank D a = 0)
    (hp : lineRank (twistAt a D) a = 1) :
    Flat ι (twistAt a D) (twistAt a D).sheaf := by
  by_contra hc
  have h' := Moving.of_not_flat (hd.atRoot a) hc
  obtain ⟨u, hu⟩ := exists_normal hd.simple
  have ht := simple_twistAt hd.simple a
  have hb := hu.atRoot (norm_nonneg _) hd.simple a
  have he := (h.mass_recurrent hd.simple hu a).sub (h'.mass_recurrent hb a)
  have hl := trace_congruent (hb.puncture (norm_nonneg _) ht a)
    (hu.puncture (norm_nonneg _) hd.simple a) (puncture_parity D a)
  have hw := he.eq_zero fun m k hk ↦ by
    have hn : 2 ^ m * k ≠ 0 := by positivity
    rw [h.mass_puncture hd.simple _ hn, h'.mass_puncture _ hn, ← mul_sub, neg_sub_neg]
    exact hl m k hk
  simp only [pow_zero, one_mul, mass_zero, sub_eq_zero, Nat.cast_inj] at hw
  omega

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
