/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeUniqueSeed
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
Every leftmost nonzero contribution has a successor farther to the left.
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

def Ahead (x y : V) : Prop :=
  ∃ k, y.cumulative k ≠ 0 ∧ ∀ t ≤ k, x.cumulative t = 0

variable {x y z : Vertex K ι} {a : K}

theorem Ahead.asymm (h : Ahead x y) (g : Ahead y x) : False := by
  obtain ⟨k, hk, hf⟩ := h
  obtain ⟨m, hm, hg⟩ := g
  rcases le_total k m with he | he
  · exact hk (hg k he)
  exact hm (hf m he)

theorem ahead (h : ∃ t, x.cumulative t ≠ 0) : ∃ y ∈ step hq x, Ahead x y := by
  obtain ⟨R, hR⟩ := cum_neg x
  obtain ⟨k, hk, hm⟩ := Int.exists_least_of_bdd
    (P := fun t ↦ x.cumulative t ≠ 0)
    ⟨-R, fun z hz ↦ le_of_not_gt fun hl ↦ hz (hR z hl)⟩ h
  have h0 (u : ℤ) (hu : u < k) : x.cumulative u = 0 :=
    by_contra fun hn ↦ hu.not_ge (hm u hn)
  have e := cum_step hq x (k - 3)
  rw [h0 _ (by omega), zero_add, sub_add_cancel] at e
  by_contra! hn
  apply hk
  rw [← e]
  have he : ∀ y ∈ step hq x, y.cumulative (k - 3) = 0 :=
    fun y hy ↦ by_contra fun hf ↦ hn y hy ⟨_, hf, fun u hu ↦ h0 u (by omega)⟩
  rw [List.map_congr_left he]
  simp

theorem split {l : List V} (h : y ∈ l) : ∃ r, l.Perm (y :: r) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨_, List.perm_middle⟩

theorem step_sum {l : List V} (h : (step hq y).Perm (x :: l)) (ha : a ≠ 0) :
    x.defect a + (l.map fun i ↦ i.defect a).sum = 2 * y.defect a := by
  have e := defect_step hq y ha
  rw [(h.map _).sum_eq, List.map_cons, List.sum_cons] at e
  exact e

theorem split_back (hy : y ∈ step hq x) (hd : Ahead x y) :
    ∃ z l, Ahead y z ∧ (step hq y).Perm (x :: z :: l) := by
  obtain ⟨k, hk, -⟩ := id hd
  obtain ⟨z, hz, hg⟩ := ahead hq (x := y) ⟨k, hk⟩
  obtain ⟨l, hl⟩ := split (step_back hq hy)
  rw [hl.mem_iff, List.mem_cons] at hz
  obtain ⟨r, hr⟩ := split (hz.resolve_left fun e ↦ hd.asymm (e ▸ hg))
  exact ⟨z, r, hg, hl.trans (List.Perm.cons _ hr)⟩

theorem sum_nonneg (l : List V) (a : K) : 0 ≤ (l.map fun z ↦ z.defect a).sum := by
  refine List.sum_nonneg fun u hu ↦ ?_
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hu
  exact nonneg _ _

theorem half (ha : a ≠ 0) (hy : y ∈ step hq x) : x.defect a ≤ 2 * y.defect a := by
  obtain ⟨l, hl⟩ := split (step_back hq hy)
  rw [← step_sum hq hl ha]
  exact le_add_of_nonneg_right (sum_nonneg l a)

theorem Ahead.monotone (ha : a ≠ 0) {x y : V} (hy : y ∈ step hq x) (hd : Ahead x y) :
    x.defect a ≤ y.defect a := by
  obtain ⟨z, l, hg, hl⟩ := split_back hq hy hd
  have e := step_sum hq hl ha
  rw [List.map_cons, List.sum_cons] at e
  have hp := sum_nonneg l a
  have h0 := nonneg y a
  by_contra! hn
  have h1 := nonneg z a
  have hz : z ∈ step hq y := hl.mem_iff.mpr (by simp)
  have hlt : (z.defect a).toNat < (y.defect a).toNat := by omega
  have := Ahead.monotone ha hz hg
  omega
termination_by (y.defect a).toNat
decreasing_by exact hlt

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
