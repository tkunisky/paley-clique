/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareLocalProfile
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
The two operations have the same end shifts. A finite nonzero profile distinguishes them.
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

open MellinConstituents
variable {t : K}

theorem height_pair (ht : t ≠ 0) {s : Multiset E} (hs : ∀ z ∈ s, ‖ι z‖ ≤ 1) (n : ℕ) :
    height K ι (Cube.localRoots hq ι t s) (n + 1) = 2 * height K ι s n := by
  classical
  have he (a : E) (ha : a ∈ Cube.pairRoots hq ι) :
      height K ι (s.map ((b * a * chi E t) * ·)) (n + 1) = height K ι s n := by
    rw [← height_scale hs]
    simp only [height, Multiset.filter_map, Multiset.card_map, Function.comp_def,
      map_mul, norm_mul, norm_chi_eq_one ι ht, Cube.unit_pair hq ι a ha, mul_one]
  obtain ⟨a,c,h⟩ := Multiset.card_eq_two.mp (Cube.card_pair hq ι)
  have ha := he a (by simp [h])
  have hc := he c (by simp [h])
  simp [Cube.localRoots, h, height_add, ha, hc, two_mul]

theorem cube_plus (x : V) (ht : t ≠ 0) (n : ℕ) :
    ((Third.step hq x).map fun y ↦ plus y t n).sum = 2 * minus x t n := by
  have he := congrArg (fun s ↦ height K ι s (n + 1)) (Third.lower_step hq x ht)
  have hs : ∀ z ∈ Third.opp x t, ‖ι z‖ ≤ 1 :=
    fun _ hz ↦ (x.pure.atRoot t).stalk_bound t _ (NecklaceTwistedOrigin.eigen hz)
  simp only [height_pool, height_lower, height_pair hq ht hs] at he
  exact he

theorem cube_minus (x : V) (ht : t ≠ 0) (n : ℕ) :
    ((Third.step hq x).map fun y ↦ minus y t n).sum = 2 * plus x t n := by
  have h := ((Third.j_perm hq x).map (fun y ↦ plus y t n)).sum_eq
  simpa only [List.map_map, Function.comp_def, cube_plus hq _ ht, plus_j hq _ ht, minus_j hq _ ht]
    using h
theorem minus_step (x : V) (ht : t ≠ 0) (n : ℕ) :
    ((step hq x).map fun y ↦ minus y t n).sum = minus x t (n - 1) + minus x t (n + 1) := by
  have h := ((j_perm hq x).map (fun y ↦ plus y t n)).sum_eq
  simpa only [List.map_map, Function.comp_def, plus_step hq _ ht, plus_j hq _ ht] using h

theorem cube_depth (ht : t ≠ 0) (n : ℕ) :
    (Third.left (ι := ι) hq).act (depth t n) = depth t n + depth t n := by
  funext x
  unfold depth
  simp only [Action.act, Third.left, sum_add, cube_plus hq _ ht, cube_minus hq _ ht,
    Pi.add_apply]
  ring

theorem depth_step (ht : t ≠ 0) (n : ℕ) :
    (left (ι := ι) hq).act (depth t n) = depth t (n - 1) + depth t (n + 1) := by
  funext x
  unfold depth
  simp only [Action.act, left, sum_add, plus_step hq _ ht, minus_step hq _ ht,
    Pi.add_apply]
  ring

theorem distinguish_cube {x : V} (hx : Visible x) :
    ∃ f, (left hq).act ((left hq).act f) x ≠ (Third.left hq).act ((Third.left hq).act f) x := by
  classical
  obtain ⟨t, ht, h⟩ := hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 (finite_depth x t)
  let P (n : ℕ) := 0 < depth t n x
  let k := Nat.findGreatest P N
  have hk : 0 < depth t k x := Nat.findGreatest_spec (Nat.zero_le N) (show P 0 from h)
  have h₂ : depth t (k + 2) x = 0 := by
    rcases le_total N (k+2) with hn | hn
    · exact hN _ hn
    exact (not_lt.mp (Nat.findGreatest_is_greatest (show k < k + 2 by omega) hn :
      ¬P (k+2))).antisymm (depth_nn ..)
  refine ⟨depth t (k+2), ?_⟩
  rw [depth_step hq ht.1, Action.act_add, depth_step hq ht.1, depth_step hq ht.1,
    cube_depth hq ht.1, Action.act_add, cube_depth hq ht.1]
  simp only [Pi.add_apply, Nat.add_sub_cancel, h₂]
  change depth t k x + depth t (k+2) x + (0 + depth t (k+4) x) ≠ _
  linarith [depth_nn x t (k+4)]

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
