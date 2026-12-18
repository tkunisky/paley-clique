/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeSize
public import Paley.Arithmetic.OrdinaryLegendreDual
public import Paley.Arithmetic.JacobiCubeNonreal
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
Conjugate traces on a common dense open.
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

omit [Fintype K] in
/-- The arithmetic dual yields complex conjugation away from a finite set. -/
theorem dual [Finite K] {D : LisseOnDenseOpen K 2} (hd : SimplePure ι D) :
    ∃ G : W, SimplePure ι G ∧ Sparse (K := K)
      (fun n t ↦ ι (values G n t) - conj (ι (values D n t))) := by
  let U := D.j.opensRange
  have hdU : Dense (U : Set Y) := D.j.denseRange
  have h : (U : Set Y) ⊆ Set.range D.j := Set.Subset.rfl
  have : Nonempty U.toScheme := hdU.nonempty.to_subtype
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType (Y ↘ pt)
  have : IsDominant (inc D h) :=
    ⟨(inc D h).isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have hl : (onOpen D h).IsLisse := D.lisse.upperStar _
  let A : W := ⟨U, U.ι, _, hl.dual⟩
  have : IrreducibleSpace (U.toScheme ↘ pt).geometricFiber := A.irreducibleSpace_geometricFiber
  have hs : SimplePure ι A :=
    ⟨(hd.simple.upperStar_of_isDominant (inc D h)).dual,
      pure_dual hl (hd.pure.upperStar (inc D h))⟩
  obtain ⟨d, hS⟩ := off_open U hdU
  refine ⟨A, hs, d, Eventually.of_forall fun n ↦ ?_⟩
  obtain ⟨S, hc, he⟩ := hS n
  refine ⟨S, hc, fun x hx ↦ sub_eq_zero.mpr ?_⟩
  obtain ⟨y, rfl⟩ := (he x).mp hx
  have ea : values A n (coord U n y) = ((onOpen D h).dual hl).traceFunction n y := by
    rw [values, coord, affineLineTraceFunction, Equiv.symm_apply_apply]
    exact traceFunction_directImage_mapFieldPoints U.ι _ n y
  rw [ea, map_traceFunction_dual hl (hd.pure.upperStar (inc D h)), onOpen_values, coord]

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
