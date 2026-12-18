/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceClean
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
The stalk spectrum of an open direct image is bounded by the spectra of its factors.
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

open Splitting

open Scheme.Hom

variable {X U : Scheme} [X.Over (Spec (.of K))] [U.Over (Spec (.of K))]
variable {F G : WeilSheaf K 2 X}

theorem iso_roots (e : F ≅ G) (x : X.finitePoints) :
    rootsOf (F.stalk x) = rootsOf (G.stalk x) :=
  congrArg Polynomial.roots (nonempty_equiv_stalk_of_iso e x).some.charpoly_frobeniusEnd.symm

theorem pull_roots (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (.of K))]
    (F : WeilSheaf K 2 X) (x : U.finitePoints) :
    rootsOf (((upperStar j).obj F).stalk x) = rootsOf (F.stalk (j.mapFinitePoints x)) :=
  congrArg Polynomial.roots (nonempty_equiv_stalk_upperStar j F x (j.mapFinitePoints x) rfl
    (degreeOver_eq_of_isOpenImmersion j x.val)).some.charpoly_frobeniusEnd.symm

theorem zero_roots (h : IsZero F) (x : X.finitePoints) :
    rootsOf (F.stalk x) = 0 := by
  have hs : Subsingleton (F.stalk x).carrier := by
    by_contra! hn
    have : x ∈ F.support := hn
    rw [support_eq_empty_of_isZero h] at this
    exact this
  rw [← Multiset.card_eq_zero, NecklaceTwistedOrigin.roots_card]
  exact Module.finrank_zero_of_subsingleton

theorem roots_mono {F G : WeilSheaf K 2 T} (i : F ⟶ G) [Mono i] (z : (T).finitePoints) :
    rootsOf (F.stalk z) ≤ rootsOf (G.stalk z) := by
  rw [exact_roots i]
  exact Multiset.le_add_right _ _

theorem roots_short [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (i : F ⟶ G) [Mono i] (z : X.finitePoints) :
    rootsOf (G.stalk z) = rootsOf (F.stalk z) + rootsOf ((cokernel i).stalk z) := by
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i)
    inferInstance inferInstance
  apply psum_ext (roots_nonzero _)
  · exact fun h ↦ (Multiset.mem_add.mp h).elim (roots_nonzero _) (roots_nonzero _)
  intro n _
  rw [psum_add, psum_roots, psum_roots, psum_roots]
  exact (LegendreIrred.trace_exact hs z n).symm

theorem embed_quotient {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    (P : A ⥤ B) [PreservesFiniteLimits P] [P.PreservesZeroMorphisms]
    {H J : A} (i : H ⟶ J) [Mono i] :
    ∃ f : cokernel (P.map i) ⟶ P.obj (cokernel i), Mono f := by
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.Exact := ShortComplex.exact_cokernel i
  have hs := hS.map_of_mono_of_preservesKernel P (inferInstanceAs (Mono i)) inferInstance
  exact ⟨_, hs.mono_cokernelDesc⟩

theorem lowerStar_roots [LocallyOfFiniteType (U ↘ pt)]
    (j : U ⟶ T) [IsOpenImmersion j] [j.IsOver (Spec (.of K))]
    [QuasiCompact j] {F G : WeilSheaf K 2 U} (i : F ⟶ G) [Mono i] (z : (T).finitePoints) :
    rootsOf (((lowerStar j).obj G).stalk z) ≤
      rootsOf (((lowerStar j).obj F).stalk z) +
      rootsOf (((lowerStar j).obj (cokernel i)).stalk z) := by
  let P := lowerStar (k₀ := K) (l := 2) j
  obtain ⟨f, hf⟩ := embed_quotient P i
  rw [exact_roots (P.map i)]
  exact add_le_add le_rfl (roots_mono f z)

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
