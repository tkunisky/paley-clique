/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinarySymmetries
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
The six height profiles after one Legendre insertion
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

open MellinConstituents
local notation "S" => StableVertex K ι

local notation "ht₀" => height K ι
open MellinBlocks

omit [Fact (ringChar K ≠ 2)] in
theorem height_raise (s : Multiset E) (n : ℕ) :
    ht₀ ((lower ι s).map (b⁻¹ * ·)) n = ht₀ s (n + 1) := by
  have hp : 0 < ‖ι b‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr (Units.ne_zero _))
  cases n with
  | zero => simp [height, lower]
  | succ n =>
    rw [← height_lower s (n + 1), height, height, Multiset.filter_map, Multiset.card_map]
    simp only [Function.comp_def, map_mul, map_inv₀, norm_mul, norm_inv, inv_mul_lt_iff₀ hp,
      pow_succ']

theorem ofirst (x : S) (n : ℕ) :
    ((ostep hq x).map fun y ↦ y.val.first n).sum =
      x.val.first (n + 1) + x.val.first (n - 1) := by
  have he := congrArg (fun s ↦ ht₀ s n) (omark hq x (.inl rfl))
  have hs : ∀ z ∈ x.val.atZero, ‖ι z‖ ≤ 1 :=
    fun _ hz ↦ x.val.pure.stalk_bound 0 _ (NecklaceTwistedOrigin.eigen hz)
  rw [height_pool, height_add, height_raise] at he
  unfold first atZero
  rw [add_comm, he]
  congr 1
  cases n with
  | zero => simp [height]
  | succ n => exact height_scale hs n

theorem ofirst_twist (x : S) (n : ℕ) :
    ((ostep hq x).map fun y ↦ y.val.twist.first n).sum =
      x.val.twist.first (n + 1) + x.val.twist.first (n - 1) := by
  have h := ((operm_twist hq x).map (fun y ↦ y.val.first n)).sum_eq
  simpa only [List.map_map, Function.comp_def, ofirst, otwist] using h

theorem olast (x : S) (n : ℕ) :
    ((ostep hq x).map fun y ↦ y.val.last n).sum =
      x.val.twist.last (n + 1) + x.val.twist.last (n - 1) := by
  have h := ((operm_rev hq x).map (fun y ↦ y.val.first n)).sum_eq
  simpa only [List.map_map, Function.comp_def, ofirst, orev, otwist, ← rev_twist,
    first_rev] using h

theorem olast_twist (x : S) (n : ℕ) :
    ((ostep hq x).map fun y ↦ y.val.twist.last n).sum =
      x.val.last (n + 1) + x.val.last (n - 1) := by
  have h := ((operm_twist hq x).map (fun y ↦ y.val.last n)).sum_eq
  simpa only [List.map_map, Function.comp_def, olast, otwist, twist_twist] using h

theorem ocenter (x : S) (n : ℕ) :
    ((ostep hq x).map fun y ↦ y.val.atCenter n).sum =
      x.val.atCenter (n + 1) + x.val.atCenter (n - 1) := by
  have h := ((operm_mirror hq x).map (fun y ↦ y.val.first n)).sum_eq
  have he (y : S) : (omirror y).val.first = y.val.atCenter := by
    rw [omirror, first, y.property.atZero_mirror]
    rfl
  simpa only [List.map_map, Function.comp_def, ofirst, he] using h

theorem oneg (x : S) (n : ℕ) :
    ((ostep hq x).map fun y ↦ y.val.negative n).sum =
      x.val.negative (n + 1) + x.val.negative (n - 1) := by
  have h := ((operm_mirror hq x).map (fun y ↦ y.val.twist.first n)).sum_eq
  have he (y : S) (k : ℕ) : (omirror y).val.twist.first k = y.val.negative k :=
    y.property.first_twist_mirror hq k
  simpa only [List.map_map, Function.comp_def, ofirst_twist, he] using h

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
