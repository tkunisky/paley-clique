/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceRules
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

/-!
# The lisse part of a dilation correlation
Cut the trace down to a dense open.
Its autocorrelation is represented by convolution with the inverse of the dual.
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

open Finset
namespace Correlation

open KatzMC
attribute [local instance] punctured_open punctured_qc

def window (D : W) : Kernel K 2 where
  X := D.restrictToGm.U
  inc := puncturedCoordinate D
  sheaf := D.restrictToGm.sheaf
  lisse := D.restrictToGm.lisse

instance (D : W) : IsOpenImmersion (window D).inc := punctured_open D
instance (D : W) : IsAffine (window D).X := D.restrictToGm.isAffine
instance (D : W) : SmoothOfRelativeDimension 1 ((window D).X ↘ pt) :=
  D.restrictToGm.smoothOfRelativeDimension

def pullInv (F : WeilSheaf K 2 T) := (upperStar (gmInv K)).obj F

theorem window_pure (hd : SimplePure ι D) :
    (window D).sheaf.IsPunctuallyPureOfWeight ι 0 :=
  KatzMC.isPunctuallyPureOfWeight_restrictToGm D hd.pure

omit [Fintype K] in
theorem open_pair [Finite K] {U : Scheme} [U.Over pt]
    (j : U ⟶ T) [IsOpenImmersion j] [j.IsOver pt] [QuasiCompact j]
    (F : WeilSheaf K 2 U) (hl : F.IsLisse) (hf : F.IsPunctuallyPureOfWeight ι 0) :
    ∃ B : WeilSheaf K 2 T, B.IsPunctuallyPureOfWeight ι 0 ∧
      ∀ n : ℕ, n ≠ 0 → ∀ x : (π₀).fieldPoints (L n), ι (B.traceFunction n x) =
        conj (ι (((WeilComplex.derivedLowerShriek K 2 j).obj
          (WeilSheaf.toComplex.obj F)).traceFunction n x)) := by
  have hw := hf.dual hl
  rw [neg_zero] at hw
  refine ⟨_, hw.extensionByZero j, fun n hn x ↦ ?_⟩
  by_cases hx : x ∈ Set.range (j.mapFieldPoints (L n))
  · obtain ⟨y, rfl⟩ := hx
    rw [WeilComplex.traceFunction_derivedLowerShriek_mapFieldPoints _ _ hn,
      WeilComplex.traceFunction_toComplex, traceFunction_extensionByZero_mapFieldPoints,
      map_traceFunction_dual _ hf]
  have hu := hx
  rw [Scheme.Hom.mem_range_mapFieldPoints_iff_of_isOpenImmersion] at hu
  rw [traceFunction_extensionByZero_of_notMem _ _ _ _ hu,
    WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _ hn _ hx, map_zero, map_zero]

theorem pullInv_pure {F : WeilSheaf K 2 T} (hf : F.IsPunctuallyPureOfWeight ι 0) :
    (pullInv F).IsPunctuallyPureOfWeight ι 0 := hf.upperStar (gmInv K)

def sectionValue (D : W) (n : ℕ) (x : (L n)ˣ) :=
  (window D).extend.traceFunction n (gmPoint K n x)

omit [Fintype K] in
private theorem inside [Finite K] (P : W) (j : P.U ⟶ T) [j.IsOver pt] (hj : j ≫ (gmOpen K).ι = P.j)
    (n : ℕ) (y : (P.U ↘ pt).fieldPoints (L n)) :
    P.sheaf.traceFunction n y = P.directImage.traceFunction n
      ((gmOpen K).ι.mapFieldPoints _ (j.mapFieldPoints _ y)) := by
  have he : (gmOpen K).ι.mapFieldPoints _ (j.mapFieldPoints _ y) = P.j.mapFieldPoints _ y :=
    Subtype.ext (by simp only [Scheme.Hom.mapFieldPoints_coe, Category.assoc, hj])
  rw [he]
  exact (traceFunction_directImage_mapFieldPoints P.j P.sheaf n y).symm

theorem section_inside (D : W) {n : ℕ} (hn : n ≠ 0) {x : (L n)ˣ}
    (hx : gmPoint K n x ∈ Set.range ((window D).inc.mapFieldPoints (L n))) :
    sectionValue D n x = tor D n x := by
  obtain ⟨y, hy⟩ := hx
  rw [sectionValue, tor, values, affineLineTraceFunction, gm_line_point, ← hy,
    Kernel.extend, WeilComplex.traceFunction_derivedLowerShriek_mapFieldPoints _ _ hn,
    WeilComplex.traceFunction_toComplex]
  obtain ⟨e⟩ := NecklaceLocalFourier.restrict_image D
  rw [traceFunction_eq_of_iso e]
  exact inside D.restrictToGm (puncturedCoordinate D) (puncturedCoordinate_ι D) n y

theorem section_outside (D : W) {n : ℕ} (hn : n ≠ 0) {x : (L n)ˣ}
    (hx : gmPoint K n x ∉ Set.range ((window D).inc.mapFieldPoints (L n))) :
    sectionValue D n x = 0 := by
  rw [sectionValue, Kernel.extend,
    WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _ hn _ hx]

theorem pullInv_trace (F : WeilSheaf K 2 T) (n : ℕ) (x : (L n)ˣ) :
    (pullInv F).traceFunction n (gmPoint K n x) = F.traceFunction n (gmPoint K n x⁻¹) := by
  rw [pullInv, traceFunction_upperStar, gm_inv_point]

theorem mirror (hd : SimplePure ι D) :
    ∃ B : WeilSheaf K 2 T, B.IsPunctuallyPureOfWeight ι 0 ∧
      ∀ n : ℕ, n ≠ 0 → ∀ x : (L n)ˣ,
        ι (B.traceFunction n (gmPoint K n x)) = conj (ι (sectionValue D n x⁻¹)) := by
  obtain ⟨B, hb, he⟩ := open_pair (window D).inc (window D).sheaf (window D).lisse
    (window_pure hd)
  exact ⟨pullInv B, pullInv_pure hb, fun n hn x ↦ by
    rw [pullInv_trace]
    exact he n hn _⟩

theorem section_equal (D : W) :
    ∃ d : ℕ, ∀ n : ℕ, n ≠ 0 → ∃ s : Finset (L n)ˣ, s.card ≤ d ∧
      ∀ x ∉ s, sectionValue D n x = tor D n x := by
  classical
  have : SmoothOfRelativeDimension 1 (π₀) := MellinMultConv.torus_smooth K
  have : Nonempty (window D).X := inferInstanceAs (Nonempty D.restrictToGm.U)
  let j := (window D).inc
  have h := finite_setOf_notMem_of_dense (k₀ := K) j.opensRange.isOpen
    (show Dense (j.opensRange : Set T) from j.isOpenMap.isOpen_range.dense (Set.range_nonempty _))
  obtain ⟨N, hN⟩ := points_above (h.image (torusIn K).mapFinitePoints)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨s, hs, hv⟩ := hN n
  refine ⟨univ.filter fun x ↦ x.val ∈ s, (card_le_card_of_injOn Units.val
    (fun _ hx ↦ (mem_filter.mp hx).2) Units.val_injective.injOn).trans hs, fun x hx ↦ ?_⟩
  apply section_inside D hn
  rw [Scheme.Hom.mem_range_mapFieldPoints_iff_of_isOpenImmersion]
  by_contra hi
  exact hv x.val (by simpa using hx) ⟨place x, hi, place_locus x⟩

theorem section_le (D : W) (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) (x : (L n)ˣ) :
    ‖ι (sectionValue D n x)‖ ≤ ‖ι (tor D n x)‖ := by
  by_cases hx : gmPoint K n x ∈ Set.range ((window D).inc.mapFieldPoints (L n))
  · rw [section_inside D hn hx]
  rw [section_outside D hn hx, map_zero, norm_zero]
  exact norm_nonneg _

end Correlation

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
