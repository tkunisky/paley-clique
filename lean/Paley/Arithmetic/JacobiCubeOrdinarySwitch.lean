/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeQuadraticSwitch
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
The new axis can always follow a prepared ordinary block.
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
variable (hq : Fintype.card K % 4 = 1)

open MellinConstituents

namespace Third

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

variable {x y : Vertex K ι} {P R : Frame} {m n : ℕ} {w : List (Fin 4)}
variable {r s : MonodromyRecord}
local notation "S" => StableVertex K ι
variable {v : StableVertex K ι} {a b c d : ℕ} {g : List DetLetter} {word : OpenPath}
variable (hp : ringChar K % 4 = 1)
open Radial (Typical)

include hp in
theorem not_tip (hy : y.Good) (h : ¬tip hq y) : CubicAxis hq ι y.data := by
  obtain ⟨z, n, hz, hn, rfl⟩ := predecessor hq hp h
  have hs : Start hq z := ⟨hp, (good_ray hq hp hz n).mp hy, hz⟩
  exact ⟨z, n, hs, hn, (hs.actual hq n).symm⟩

include hp in
theorem not_ready (hy : y.Good) (h : ¬ready hq y) :
    ∃ s b, CubicAxis hq ι s ∧ y.data = (Frame.axis b).put s := by
  by_cases ht : tip hq y
  · have hu := not_tip hq hp hy.twist (fun h' ↦ h ⟨ht,h'⟩)
    refine ⟨_, true, hu, ?_⟩
    rw [Frame.axis_put, ite_eq_left rfl, ← data_twist, twist_twist]
  exact ⟨_, false, not_tip hq hp hy ht, by simp [Frame.axis_put]⟩

def Before (r : MonodromyRecord) := ∀ a i c, r.eval (Radial.firstTest a i c) ≠ 0

include hp in
theorem ord_cub (h : v.val.Good) (hv : otip hq v) (hn : 0 < n)
    (ht : Before v.val.data) (g : List DetLetter) :
    ready hq (run hq (oray hq v n).val g) := by
  by_contra hy
  have hi := (good_oray hq hv n).mpr h
  obtain ⟨_, c, ⟨s, m, hs, hm, rfl⟩, he⟩ := not_ready hq hp (hi.run hq g).good hy
  have seg := (hi.segment hq g).reverse
  rw [data_oray hq hv n, he] at seg
  obtain ⟨u, F, hu, -, heq⟩ :=
    hs.bare_length hq hm (h.cofactor hq) (by omega : 2 ≤ n + 1) seg
  obtain ⟨h₁, h₂⟩ := Radial.ordinary_match (hu.cof hq) (F.cof (h.cofactor hq))
    (by omega : 2 ≤ m + 1) (by omega : 2 ≤ n + 1) (hu.edge_cof hq m) heq
  rw [edge, h₁, h₂] at heq
  exact Radial.first_ne (hu.cof hq).2.1 (h.cofactor hq).2.1 F ht heq

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
