/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeSign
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
# Tensoring a simple sheaf by an invertible lisse sheaf

The inverse need not coincide with the original line.
The projection formula follows by taking the mate of pullback compatibility.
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

namespace Twist

section Tensor

omit [Fintype K]
variable [Finite K] {X : Scheme} [X.Over (Spec (.of K))]
    {A B : WeilSheaf K 2 X} (ha : A.IsLisse) (hb : B.IsLisse)

def cancel (e : B.tensorObj A hb ≅ adicConstant K 2 X) :
    A.tensorLeft ha ⋙ B.tensorLeft hb ≅ 𝟭 (WeilSheaf K 2 X) := by
  let d := WeilSheaf.dualIsoOfIso e (hb.tensorObj ha) (WeilSheaf.isLisse_adicConstant K 2 X)
  let φ := (WeilSheaf.objectProperty K 2 X).ι.mapIso (d ≪≫ WeilSheaf.dualAdicConstantIso)
  let a := ProEtaleWeilSheaf.ihomFunctorDualCompIhomFunctorDualIso B A hb ha ≪≫
    ProEtaleWeilSheaf.ihomFunctorMapIsoLeft φ.symm ≪≫
    ProEtaleWeilSheaf.ihomFunctorAdicConstantIso K 2 X
  exact NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _ (a.app M.obj))
    fun f ↦ ObjectProperty.hom_ext _ (a.hom.naturality f.hom)

structure Inverses (ha : A.IsLisse) (hb : B.IsLisse) where
  ab : A.tensorObj B ha ≅ adicConstant K 2 X
  ba : B.tensorObj A hb ≅ adicConstant K 2 X

variable {ha hb}

def Inverses.equiv (e : Inverses ha hb) :
    WeilSheaf K 2 X ≌ WeilSheaf K 2 X :=
  CategoryTheory.Equivalence.mk (A.tensorLeft ha) (B.tensorLeft hb)
    (cancel ha hb e.ba).symm (cancel hb ha e.ab)

theorem Inverses.simple (e : Inverses ha hb) {M : WeilSheaf K 2 X}
    (hM : M.IsIrreducibleLisse) : (A.tensorObj M ha).IsIrreducibleLisse := by
  refine hM.map_equivalence e.equiv fun H₀ ↦ ?_
  change (B.tensorObj H₀ hb).IsLisse ↔ H₀.IsLisse
  exact ⟨fun h ↦ (ha.tensorObj h).of_iso ((cancel hb ha e.ab).app H₀), hb.tensorObj⟩

variable {Z : Scheme} [Z.Over (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Z ↘ Spec (.of K))]
    (j : Z ⟶ X) [j.IsOver (Spec (.of K))]

def Inverses.pull (e : Inverses ha hb) :
    Inverses (ha.upperStar j) (hb.upperStar j) where
  ab := (upperStarTensorObjIso j _ _ ha).symm ≪≫ (upperStar j).mapIso e.ab ≪≫
    upperStarAdicConstantIso _
  ba := (upperStarTensorObjIso j _ _ hb).symm ≪≫ (upperStar j).mapIso e.ba ≪≫
    upperStarAdicConstantIso _

theorem Inverses.project [IsOpenImmersion j] [QuasiCompact j] (e : Inverses ha hb)
    (F : WeilSheaf K 2 Z) :
    Nonempty ((lowerStar j).obj (((upperStar j).obj A).tensorObj F (ha.upperStar j)) ≅
      A.tensorObj ((lowerStar j).obj F) ha) := by
  let a := upperStarLowerStarAdjunction (k₀ := K) (l := 2) j
  let b := e.equiv.symm.toAdjunction
  let c := (e.pull j).equiv.symm.toAdjunction
  let i := conjugateIsoEquiv (a.comp c) (b.comp a)
    (NecklaceLocalFourier.pull_tensor_functor j hb).some
  exact ⟨i.app F⟩

end Tensor

end Twist

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
