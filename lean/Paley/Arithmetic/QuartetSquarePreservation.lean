/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareProfileShifts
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
The centered-square rays preserve endpoints of the four earlier actions and conversely.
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

namespace QuartetSquare

abbrev tip (x : V) := (left hq).Endpoint x
abbrev ready (x : V) := tip hq x ∧ tip hq x.twist

variable {x : Vertex K ι}

theorem right_tip : (right hq).Endpoint x ↔ tip hq x.twist := by
  change (∃ y, (step hq x.twist).map twist = [y]) ↔ (∃ y, step hq x.twist = [y])
  constructor
  · rintro ⟨y, e⟩
    have h := congrArg (List.map twist) e
    exact ⟨y.twist, by simpa [Function.comp_def, twist_twist] using h⟩
  rintro ⟨y, e⟩
  exact ⟨y.twist, by rw [e, List.map_singleton]⟩
variable {y : Vertex K ι}

theorem next_two {A : Action (Vertex K ι)} {d : ℤ}
    (ha : (left hq).Commuting A) (hd : Third.Shift A d) (hl : -3 < d) (hr : d < 3)
    (hx : x.Good) (hs : A.Endpoint x) (hy : y ∈ step hq x) : A.Endpoint y := by
  obtain ⟨f, hf⟩ := distinguish hq hx hd hl hr
  exact ha.symm.preserve hs hy ⟨f, hf.symm⟩

theorem keep_two (hx : x.Good) (hs : Vertex.ready hq x) (hy : y ∈ step hq x) :
    Vertex.ready hq y := by
  refine ⟨next_two hq (cross_left hq) (Third.shift_two hq) (by decide) (by decide)
    hx hs.1 hy, (Vertex.right_tip hq).mp ?_⟩
  exact next_two hq (cross_right hq) (Third.shift_two_right hq) (by decide) (by decide)
    hx ((Vertex.right_tip hq).mpr hs.2) hy

theorem keep_twist (hx : x.Good) (hs : tip hq x.twist) (hy : y ∈ step hq x) :
    tip hq y.twist := by
  exact (right_tip hq).mp (next_two hq (adjacent hq) (shift_right hq) (by decide)
    (by decide) hx ((right_tip hq).mpr hs) hy)

theorem keep_square_two (hx : x.Good) (hs : ready hq x) (hy : y ∈ Vertex.step hq x) :
    ready hq y := by
  refine ⟨(cross_left hq).preserve hs.1 hy
    (distinguish hq hx (Third.shift_two hq) (by decide) (by decide)), ?_⟩
  have he : y.twist ∈ Vertex.rstep hq x.twist := by
    simpa only [Vertex.mem_rstep, twist_twist] using hy
  exact (cross_right hq).preserve hs.2 he
    (distinguish hq hx.twist (Third.shift_two_right hq) (by decide) (by decide))
variable (hp : ringChar K % 4 = 1)

include hp

theorem keep_cube (hx : x.Good) (hv : Visible x) (hs : Third.ready hq x) (hy : y ∈ step hq x) :
    Third.ready hq y := by
  obtain ⟨f, hf⟩ := distinguish_cube hq hv
  refine ⟨(cross_cube hq hp).symm.preserve hs.1 hy ⟨f, hf.symm⟩, (Third.right_tip hq).mp ?_⟩
  exact next_two hq (cross_cube_right hq hp) (Third.shift_right hq) (by decide)
    (by decide) hx ((Third.right_tip hq).mpr hs.2) hy

theorem keep_square_cube (hx : x.Good) (hv : Visible x) (hs : ready hq x)
    (hy : y ∈ Third.step hq x) : ready hq y := by
  refine ⟨(cross_cube hq hp).preserve hs.1 hy (distinguish_cube hq hv), ?_⟩
  have he : y.twist ∈ Third.rstep hq x.twist := by
    simpa only [Third.mem_rstep, twist_twist] using hy
  exact (cross_cube_right hq hp).preserve hs.2 he
    (distinguish hq hx.twist (Third.shift_right hq) (by decide) (by decide))

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
