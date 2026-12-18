/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceMass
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
The degree-one convolution sheaf has no nonzero punctual subsheaf.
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
local notation "b" => (halfTwist K 2 ι : E)

variable {u : Eˣ}

open WeilComplex

def NoPunctual (F : WeilSheaf K 2 T) : Prop :=
  ∀ (B : WeilSheaf K 2 T) (i : B ⟶ F), Mono i → B.support.Finite → IsZero B

theorem input_clean (D : W) : NoPunctual (input D) := by
  have := torus_smooth K
  let j := KatzMC.puncturedCoordinate D
  have hj : j ≫ torusIn K = D.restrictToGm.j := KatzMC.puncturedCoordinate_ι D
  have : IsOpenImmersion (j ≫ torusIn K) := by rw [hj]; infer_instance
  have : IsOpenImmersion j := IsOpenImmersion.of_comp j (torusIn K)
  have : QuasiCompact j := inferInstanceAs (QuasiCompact (KatzMC.puncturedCoordinate D))
  obtain ⟨e⟩ := NecklaceLocalFourier.restrict_image D
  have hs : Nonempty (D.directImage ≅ (lowerStar (j ≫ torusIn K)).obj D.restrictToGm.sheaf) := by
    simp only [hj]
    exact ⟨e⟩
  let v : input D ≅ (lowerStar j).obj D.restrictToGm.sheaf :=
    (WeilSheaf.upperStar (torusIn K)).mapIso hs.some ≪≫
      (NecklaceTwistedOrigin.restrict j (torusIn K) D.restrictToGm.sheaf).some
  intro B i hi hb
  exact IsZero.of_mono_eq_zero (i ≫ v.hom)
    (eq_zero_of_support_finite_of_isLisse j D.restrictToGm.lisse hb _)

theorem compact_input (D : W) :
    ((derivedLowerShriek K 2 π₀).obj (toComplex.obj (input D))).obj.IsGE 1 := by
  have := torus_smooth K
  have : IsDominant (gmOpen K).ι := gm_dense K
  have : IsAffine T := (LisseOnDenseOpen.mk (gmOpen K).toScheme (gmOpen K).ι
    (adicConstant K 2 T) (isLisse_adicConstant K 2 T)).isAffine
  refine (isGE_iff_isZero_homologySheaf _ 1).mpr fun i hi ↦ ?_
  by_cases h : i = 0
  · subst i
    exact MellinMultConv.zero_point _ (MellinMultConv.hc_clean _ (input_clean D))
  exact isZero_homologySheaf_derivedLowerShriek_of_neg _ (by omega)

theorem raw_lower (ι : E →+* ℂ) (D : W) : (raw ι D).IsCurvePerverseGE 2 := by
  have : IsAffine (kernel K ι).X := inferInstanceAs (IsAffine (LegendreSheaf.legendreBase K))
  have : SmoothOfRelativeDimension 1 ((kernel K ι).X ↘ pt) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (LegendreSheaf.legendreBase K ↘ pt))
  have : IsOpenImmersion (kernel K ι).inc := parameter_open K
  have hc := compact_input D
  have hp := MellinMultConv.perverse_of_compact _ 1 (isGE_toComplex_obj (input D)) hc
  exact MellinMultConv.perverse_of_compact _ 2 (isGE_multConv_of_perverse (kernel K ι) _ 1 hp)
    (MellinMultConv.compact_mult (kernel K ι) _ hc)

theorem part_clean (ι : E →+* ℂ) (D : W) : NoPunctual (part ι D 1) :=
  (raw_lower ι D).2

theorem no_zero (ι : E →+* ℂ) (D : W) : IsZero (part ι D 0) :=
  (raw_lower ι D).1 0 (by decide)

omit [Fintype K] in
theorem mass_absent [Finite K] {F : WeilSheaf K 2 T} {z : (T).finitePoints} (r : ℝ)
    (h : z ∉ F.support) : mass r F z = 0 := by
  have hu : Subsingleton (F.stalk z).carrier := by
    by_contra! hn
    exact h hn
  have hz : rootsOf (F.stalk z) = 0 := Multiset.card_eq_zero.mp (by
    rw [NecklaceTwistedOrigin.roots_card]
    exact Module.finrank_zero_of_subsingleton)
  simp [mass, hz, countHigh]

theorem NoPunctual.embed {F : WeilSheaf K 2 T} (hf : NoPunctual F) (U : (T).Opens)
    (hd : Dense (U : Set T)) [QuasiCompact U.ι] :
    ∃ f : F ⟶ (lowerStar U.ι).obj ((WeilSheaf.upperStar U.ι).obj F), Mono f := by
  have := torus_smooth K
  let adj := upperStarLowerStarAdjunction (k₀ := K) (l := 2) U.ι
  let f := adj.unit.app F
  have : Mono ((WeilSheaf.upperStar U.ι).map f) := MellinMultConv.mono_unit_map adj F
  have h₁ := (isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (WeilSheaf.upperStar U.ι) f)
  have h₂ : (Limits.kernel f).support.Finite :=
    support_finite_of_isZero_upperStar_of_dense U.ι (by rwa [Scheme.Opens.range_ι]) _ h₁
  exact ⟨f, Preadditive.mono_of_isZero_kernel _ (hf _ (Limits.kernel.ι f) inferInstance h₂)⟩

theorem mass_le_at_full (ι : E →+* ℂ) (hd : Slope D.directImage ‖(u : E)‖)
    {m : ℕ} (hm : m ≠ 0) (x y : (L m)ˣ)
    (hx : fullAt D (locus x.val)) (hy : place y ∉ (part ι D 2).support) :
    mass ‖(u : E)‖ (part ι D 1) (place y) ≤ mass ‖(u : E)‖ (part ι D 1) (place x) := by
  have he := index_eq ι hd hm x y
  have h₀ (z : (T).finitePoints) : mass ‖(u : E)‖ (part ι D 0) z = 0 :=
    mass_absent _ (by rw [support_eq_empty_of_isZero (no_zero ι D)]; simp)
  simp only [index, h₀, mass_input hd (norm_nonneg _) (norm_nonneg _), le_refl,
    ite_true, mass_absent ‖(u : E)‖ hy] at he
  have h := rk_le D ((torusIn K).mapFinitePoints (place y))
  rw [← place_locus] at hx
  unfold fullAt at hx
  omega

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
