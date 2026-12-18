/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryEuler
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
Rank and extra defect for the action on stable vertices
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

/-- Replace the chosen simple factors by the standard representatives of the vertices. -/
def oactual (x : S) : OrdinaryExpansion ι x.val.rep where
  kernel := (oout hq x).kernel
  leg := (oout hq x).leg
  terms := (ostep hq x).map fun y ↦ y.val.rep
  simple G h := by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp h
    exact y.val.pure
  rank := by rw [List.map_map]; exact ostep_twice hq x
  law z := by
    have he : pool ((ostep hq x).map fun y ↦ y.val.rep) (fun F ↦ spectrumAt F z) =
        pool (oout hq x).terms (fun F ↦ spectrumAt F z) := by
      rw [pool, List.map_map, pool]
      apply congrArg List.sum
      apply ostep_map
      intro G h
      exact iso_roots (rep_iso ((oout hq x).simple G h)
        ((oout hq x).stable hq x.val.pure x.property h).marked).some z
    rw [he]
    exact (oout hq x).law z

theorem osize (x : S) : ((ostep hq x).map fun y ↦ y.val.size).sum = 2 * x.val.size := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (ostep_twice hq x)
  rw [Nat.cast_list_sum, List.map_map, Nat.cast_mul, Nat.cast_ofNat] at h
  exact h

theorem odefect (x : S) {t : K} (ht : away t) :
    ((ostep hq x).map fun y ↦ y.val.defect t).sum = 2 * x.val.defect t := by
  have h := congrArg (Nat.cast : ℕ → ℤ) ((oactual hq x).deficit_regular ht.1 ht.2)
  have he (D : W) : (deficit D t : ℤ) = (rk D : ℤ) - lineRank D t :=
    Nat.cast_sub (rk_le D (linePoint t))
  simp only [oactual, List.map_map, Nat.cast_list_sum, Function.comp_def, he, Nat.cast_mul,
    Nat.cast_ofNat] at h
  exact h

theorem cast_omass (x : V) : omass x.rep 0 = ((x.off + x.size : ℤ) : E) := by
  rw [omass, mass_zero, zero_tr, off, mass, defect, z, i, p, fixedAt, fixedAt]
  change _ + (lineRank x.rep 1 : E) = _
  push_cast
  ring

theorem ooff (x : S) : ((ostep hq x).map fun y ↦ y.val.off).sum = 2 * x.val.off := by
  have h := (oactual hq x).euler hq x.val.pure x.property
  have hh : ((ostep hq x).map fun y ↦ y.val.off + y.val.size).sum =
      2 * (x.val.off + x.val.size) := by
    apply Int.cast_injective (α := E)
    simp only [Int.cast_list_sum, Int.cast_mul, Int.cast_ofNat, List.map_map, Function.comp_def]
    simp only [oactual, List.map_map, Function.comp_def, cast_omass] at h
    exact h
  rw [sum_add, osize, mul_add, add_left_inj] at hh
  exact hh

theorem omark (x : S) {a : K} (ha : a = 0 ∨ a = 1) :
    pool (ostep hq x) (fun y ↦ rootsOf (stalkAt y.val.rep a)) =
      (rootsOf (stalkAt x.val.rep a)).map (b * ·) +
      (lower ι (rootsOf (stalkAt x.val.rep a))).map (b⁻¹ * ·) := by
  have h := (oactual hq x).marked_spectrum hq ha
  rw [oactual, pool, List.map_map] at h
  exact h

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
