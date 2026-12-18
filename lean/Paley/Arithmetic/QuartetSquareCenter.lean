/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareLengths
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
On each sign the positive lengths change by one with reflection at the shortest length.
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

omit [Fact (ringChar K ≠ 2)] in
theorem height_slight {s : Multiset E} (hs : ∀ x ∈ s, ‖ι x‖ ≤ 1) (n : ℕ) :
    height K ι (slight K ι s) (n + 1) = height K ι s (n - 1 + 1) + height K ι s (n + 2) := by
  have h : ∀ x ∈ lower ι s, ‖ι x‖ ≤ 1 := fun x hx ↦ hs x (Multiset.mem_filter.mp hx).1
  rw [slight, height_add, height_scale h, height_lower, height_raise]
  cases n with
  | zero => simp [height, lower]
  | succ n =>
    rw [height_lower, Nat.add_sub_cancel]

def plus (x : V) (t : K) (n : ℕ) := height K ι (stalkRoots x t) (n + 1)

theorem plus_step (x : V) {t : K} (ht : t ≠ 0) (n : ℕ) :
    ((step hq x).map fun y ↦ plus y t n).sum = plus x t (n - 1) + plus x t (n + 1) := by
  have he := congrArg (fun s ↦ height K ι s (n + 1)) (lower_step hq x ht)
  have hs : ∀ z ∈ stalkRoots x t, ‖ι z‖ ≤ 1 :=
    fun _ hz ↦ x.pure.stalk_bound t _ (NecklaceTwistedOrigin.eigen hz)
  simp only [height_pool, height_lower, height_slight hs] at he
  exact he

theorem pos_step (x : V) (n : ℕ) :
    ((step hq x).map fun y ↦ y.positive n).sum = x.positive (n - 1) + x.positive (n + 1) :=
  plus_step hq x one_ne_zero n

theorem neg_step (x : V) (n : ℕ) :
    ((step hq x).map fun y ↦ y.negative n).sum = x.negative (n - 1) + x.negative (n + 1) := by
  have h := ((j_perm hq x).map (fun y ↦ y.positive n)).sum_eq
  simpa only [List.map_map, Function.comp_def, pos_step hq, pos_j] using h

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

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
