/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryExpansionTrace
public import Paley.Arithmetic.MellinConferenceSeed
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.Toolkit.SymOnePresentedPartner
import all Paley.Arithmetic.LegendreSymPowerEuler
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
The rank-three symmetric square away from its singularities.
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

open Ordinary

namespace QuartetSquare

open AppendixAColumnL2 LegendreSheaf

structure Datum (ι : E →+* ℂ) (G : W) : Prop where
  pure : SimplePure ι G
  rank : rk G = 3
  val : ∀ n, n ≠ 0 → ∀ t, t ≠ 0 → t ≠ 1 → values G n t = legTrace ι n t ^ 2 - 1

theorem exists_datum (ι : E →+* ℂ) : ∃ G : W, Datum ι G := by
  classical
  let A := dilatedLegendreDatum (K := K) ι 1 2
  obtain ⟨-, hg, hw, hr⟩ := dilatedLegendreDatum_properties (K := K) ι 1 2
  refine ⟨A, ⟨isIrreducibleLisse_of_geometricallyIrreducible hg, hw⟩,
    hr (basePoint A), ?_⟩
  intro n hn t ht hu
  have ht' : ∀ a ∈ punctures K, t ≠ algebraMap K (L n) a := by
    simp [punctures, ht, hu]
  let e := puncturedAffineLinePointsEquiv K (punctures K) (L n)
  let z := e.symm ⟨t, ht'⟩
  have he : (e z).val = t := by simp [z]
  have h := dilatedLegendreDatum_trace (K := K) ι 1 2 n z
  rw [show ((1 : Kˣ) : K) = 1 from rfl, map_one, one_mul, he, sym_value ι hn] at h
  change values A n t =
    symTrace ((halfTwist K 2 ι : E) ^ n * AppendixASymOne.legFn (e z).val) 1 2 at h
  rw [h, he]
  simp only [symTrace, AppendixASymOne.legFn, LegendreSymEuler.legSum, LegendreSymEuler.cubic,
    Int.cast_sum, legTrace, cubicSum, chi]
  ring

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
