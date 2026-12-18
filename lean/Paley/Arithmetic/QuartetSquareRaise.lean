/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareRecovery
public import Paley.Arithmetic.JacobiCubeGeneric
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
Two tensor products and their contribution at a singular point.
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

def raiseRoots (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) (s : Multiset E) :=
  s.map ((halfTwist K 2 ι : E) * ·) +
    (lower ι s).map ((halfTwist K 2 ι : E)⁻¹ * ·)

local notation "R" => raiseRoots K ι

omit [Fact (ringChar K ≠ 2)] in
theorem raise_add (s u : Multiset E) : R (s + u) = R s + R u := by
  simp only [raiseRoots, Multiset.map_add, lower_sum]
  abel

omit [Fact (ringChar K ≠ 2)] in
theorem raise_twice (s : Multiset E) (hs : ∀ x ∈ s, ‖ι x‖ ≤ 1) :
    (R (R s)).map (b * ·) = s.map (b * ·) + cubeExtraRoots K ι s := by
  have hl : lower ι (s.map (b * ·)) = s.map (b * ·) := by
    apply Multiset.filter_eq_self.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hs _ hy)).trans_lt (half_lt_one K ι)
  have hm (t : Multiset E) : (t.map (b⁻¹ * ·)).map (b * ·) = t := by
    simp [Multiset.map_map]
  rw [raiseRoots, Multiset.map_add, hm, raiseRoots, lower_sum, hl, Multiset.map_add,
    hm, Multiset.map_add, cubeExtraRoots]
  rw [show ((s.map (b * ·)).map (b * ·)).map (b * ·) = s.map (b ^ 3 * ·) by
    simp only [Multiset.map_map, Function.comp_def, pow_succ, pow_zero, one_mul, mul_assoc]]
  abel

def slight (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) (s : Multiset E) :=
  (lower ι s).map ((halfTwist K 2 ι : E) * ·) +
  lower ι ((lower ι s).map ((halfTwist K 2 ι : E)⁻¹ * ·))

omit [Fact (ringChar K ≠ 2)] in
theorem extra_eq (s : Multiset E) :
    cubeExtraRoots K ι s = s.map (b ^ 3 * ·) + slight K ι s := by
  rw [cubeExtraRoots, slight, add_assoc]

omit [Fact (ringChar K ≠ 2)] in
theorem slight_small (K : Type) [Field K] [Fintype K] {s : Multiset E}
    (hs : 0 ∉ s) (hb : ∀ x ∈ s, ‖ι x‖ ≤ 1) : SmallRoots ι (slight K ι s) := by
  have h := Cube.extra_small K hs hb
  rw [extra_eq] at h
  exact ⟨fun hz ↦ h.1 (Multiset.mem_add.mpr (.inr hz)),
    fun _ hx ↦ h.2 _ (Multiset.mem_add.mpr (.inr hx))⟩

omit [Fact (ringChar K ≠ 2)] in
theorem slight_full (K : Type) [Field K] [Fintype K] {s : Multiset E}
    (hs : ∀ x ∈ s, ‖ι x‖ = 1) : slight K ι s = 0 := by
  have hl : lower ι s = 0 := Multiset.filter_eq_nil.mpr fun x hx ↦ (hs _ hx).ge.not_gt
  simp [slight, hl, show lower ι 0 = 0 by simp [lower]]

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
