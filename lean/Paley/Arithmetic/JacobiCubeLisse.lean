/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeBounds
import all Paley.Arithmetic.Row5CubicMellinConicClosure
import all Paley.Arithmetic.Row5CubicPairingsClosure
import WeilConjectures.WeilSheaf.UnramifiedBoundaryPurity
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
# Restriction to the twice punctured line
On this open curve all closed stalks have rank three.
The canonical direct image is lisse there and remains pure.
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

namespace Cube

open LegendreSheaf
attribute [local instance] parameter_open parameter_qc torus_smooth
local notation "B" => legendreBase K
local notation "p₀" => parameterMap K
local notation "j₀" => p₀ ≫ torusIn K
local notation "idPt" => finitePointOfFieldPoint (gmBasePoint K 1)
local notation "b" => (halfTwist K 2 ι : E)

theorem input_rank (hd : Vertex.SignedCubic ι D) (z : (T).finitePoints) (hz : z ≠ idPt) :
    (input D).finrankStalk z = 3 := by
  rw [finrankStalk, input, finrank_stalk_upperStar]
  apply hd.full
  · intro h
    apply (linePoint_mem_gm_iff (0 : K)).mp _ rfl
    rw [← h]
    exact z.val.property
  · intro h
    have he : (torusIn K).mapFinitePoints (place (1 : (L 1)ˣ)) = linePoint 1 := by
      rw [place_locus, Units.val_one, ← map_one (algebraMap K (L 1)), locus_base]
    apply hz
    have hv := congrArg Subtype.val (h.trans he.symm)
    exact Subtype.ext ((torusIn K).isOpenEmbedding.injective hv)

def restricted (D : W) := (upperStar p₀).obj (input D)

theorem lisse (hd : Vertex.SignedCubic ι D) : (restricted D).IsLisse := by
  exact Row5CubicMellinConicClosurePush.lisseOfRank _ (input_clean D) (input_rank hd) p₀
    Row5CubicPairingsClosurePush.parameter_off

omit [Fintype K] in
theorem generic_pure [Finite K] {U C Z : Scheme}
    [U.Over pt] [C.Over pt] [Z.Over pt]
    [SmoothOfRelativeDimension 1 (C ↘ pt)] [GeometricallyConnected (C ↘ pt)]
    [LocallyOfFiniteType (C ↘ pt)] [LocallyOfFiniteType (Z ↘ pt)]
    (i : U ⟶ C) [IsOpenImmersion i] [i.IsOver pt] [QuasiCompact i] [IsDominant i]
    {F : WeilSheaf K 2 U} (hw : F.IsPunctuallyPureOfWeight ι 0)
    (j : Z ⟶ C) [IsOpenImmersion j] [j.IsOver pt] (H : WeilSheaf K 2 C)
    (e : H = (directImage i).obj F)
    (hl : ((upperStar j).obj H).IsLisse) :
    ((upperStar j).obj H).IsPunctuallyPureOfWeight ι 0 := by
  subst H
  intro x
  exact (isPureOfWeight_stalk_upperStar_iff j ((directImage i).obj F) x).mpr
    (hw.isPureOfWeight_stalk_directImage_of_isLisse i (j.mapFinitePoints x) j ⟨x.val,rfl⟩ hl)

omit [Fintype K] in
theorem pure_on [Finite K] {D : LisseOnDenseOpen K 2} (hd : SimplePure ι D)
    {Z : Scheme} [Z.Over pt] [LocallyOfFiniteType (Z ↘ pt)] (j : Z ⟶ affineLine K)
    [IsOpenImmersion j] [j.IsOver pt] (h : ((upperStar j).obj D.directImage).IsLisse) :
    ((upperStar j).obj D.directImage).IsPunctuallyPureOfWeight ι 0 := by
  have : SmoothOfRelativeDimension 1 (Y ↘ pt) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{1} (Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ pt)
  have : GeometricallyConnected (Y ↘ pt) := GeometricallyConnected.of_geometricallyIrreducible _
  exact generic_pure D.j hd.pure j D.directImage rfl h

omit [Fintype K] in
theorem two_pure [Finite K] {D : LisseOnDenseOpen K 2} (hd : SimplePure ι D)
    {Z : Scheme} [Z.Over pt] [LocallyOfFiniteType (Z ↘ pt)] (f : Z ⟶ gmScheme K)
    [IsOpenImmersion f] [f.IsOver pt]
    (H : WeilSheaf K 2 T) (eq : H = (upperStar (torusIn K)).obj D.directImage)
    (hl : ((upperStar f).obj H).IsLisse) :
    ((upperStar f).obj H).IsPunctuallyPureOfWeight ι 0 := by
  subst H
  let e := (upperStarCompIso f (torusIn K)).app D.directImage
  have h := hl.of_iso e.symm
  exact (pure_on hd (f ≫ torusIn K) h).of_epi e.hom

theorem pure (hd : Vertex.SignedCubic ι D) :
    (restricted D).IsPunctuallyPureOfWeight ι 0 := by
  exact two_pure hd.pure p₀ (input D) rfl (lisse hd)

end Cube

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
