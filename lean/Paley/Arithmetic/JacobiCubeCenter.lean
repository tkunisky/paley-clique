/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubePreservation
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
At one the ordinary and opposite profiles exchange roles with multiplicity two.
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

theorem height_pair {s : Multiset E} (hs : ∀ z ∈ s, ‖ι z‖ ≤ 1) (n : ℕ) :
    height K ι (Cube.localRoots hq ι 1 s) (n + 1) = 2 * height K ι s n := by
  classical
  have he (a : E) (ha : a ∈ Cube.pairRoots hq ι) :
      height K ι (s.map ((b * a * chi E (1 : K)) * ·)) (n + 1) = height K ι s n := by
    rw [← height_scale hs]
    simp only [height, Multiset.filter_map, Multiset.card_map, Function.comp_def,
      map_mul, norm_mul, norm_chi_eq_one ι one_ne_zero, Cube.unit_pair hq ι a ha, mul_one]
  obtain ⟨a,c,h⟩ := Multiset.card_eq_two.mp (Cube.card_pair hq ι)
  have ha := he a (by simp [h])
  have hc := he c (by simp [h])
  simp [Cube.localRoots, h, height_add, ha, hc, two_mul]

theorem pos_step (x : V) (n : ℕ) :
    ((step hq x).map fun y ↦ y.positive n).sum = 2 * x.negative n := by
  have he := congrArg (fun s ↦ height K ι s (n + 1)) (lower_step hq x one_ne_zero)
  have hs : ∀ z ∈ opp x 1, ‖ι z‖ ≤ 1 :=
    fun _ hz ↦ (x.pure.atRoot 1).stalk_bound 1 _ (NecklaceTwistedOrigin.eigen hz)
  simp only [height_pool, height_lower, height_pair hq hs] at he
  exact he

theorem neg_step (x : V) (n : ℕ) :
    ((step hq x).map fun y ↦ y.negative n).sum = 2 * x.positive n := by
  have h := ((j_perm hq x).map (fun y ↦ y.positive n)).sum_eq
  simpa only [List.map_map, Function.comp_def, pos_step hq, pos_j, neg_j] using h

theorem stable_step {x y : Vertex K ι} (h : x.Stable) (hy : y ∈ step hq x) : y.Stable := by
  refine Three.mono h fun t ht hd ↦ ?_
  have hp : 0 < x.defect t := by
    unfold Drop at hd
    unfold defect size fixedAt
    omega
  have he := pos hq ht.1 hp hy
  unfold Drop
  unfold defect fixedAt size at he
  omega

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
