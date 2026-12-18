/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeSeedProfile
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
The signed third Jacobi convolution takes a three-point column to a simple object.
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

variable {x y : Vertex K ι} {a c d : K}

theorem seed_single (hp : ringChar K % 4 = 1) (h : x.Seed a c d) (h0 : a ≠ 0)
    (ha : a ≠ c) (hd : a ≠ d) (hc : c ≠ d) : ∃ y, step hq x = [y] := by
  classical
  have he := defect_step hq x h0
  have h1 := h.unit a (by simp)
  rw [h1] at he
  have hj {y : V} : y ∈ step hq x → 0 < y.defect a := pos hq h0 (show 0 < x.defect a by omega)
  cases hs : step hq x with
  | nil => simp [hs] at he
  | cons y l =>
    cases l with
    | nil => exact ⟨_, rfl⟩
    | cons z l =>
      have hy : y ∈ step hq x := by simp [hs]
      have hz : z ∈ step hq x := by simp [hs]
      have e1 := hj hy
      have e2 := hj hz
      have h3 : 0 ≤ (l.map fun v ↦ v.defect a).sum := by
        apply List.sum_nonneg
        intro i hi
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hi
        exact nonneg _ _
      simp only [hs, List.map_cons, List.sum_cons] at he
      have hl : l = [] := by
        cases l with
        | nil => rfl
        | cons w l =>
          have e3 := hj (show w ∈ step hq x by simp [hs])
          have h4 : 0 ≤ (l.map fun v ↦ v.defect a).sum := by
            apply List.sum_nonneg
            intro i hi
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp hi
            exact nonneg _ _
          simp only [List.map_cons, List.sum_cons] at he
          omega
      subst l
      obtain ⟨v, hv, hm⟩ := partner hq h hy
      simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hv
      exfalso
      rcases hv with rfl | rfl
      · obtain ⟨u, hu, hr, ht⟩ := opposite_seed hq h ha hd hc
        have e := lower_step hq x h0
        simp only [hs, pool, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, ht] at e
        have a1 := lower_le hq v a
        have a2 := lower_le hq z a
        have e' := congrArg Multiset.card e
        rw [Multiset.card_add, Cube.local_card, Multiset.card_singleton] at e'
        obtain ⟨r, hr'⟩ := Multiset.card_eq_one.mp
          (show (lower ι (stalkRoots v a)).card = 1 by omega)
        have hcj := conjugate_lower hq hm a
        simp only [hr', Multiset.map_singleton, Multiset.singleton_inj] at hcj
        apply lower_nonreal hq hp h0 hu hr _ hcj.symm
        rw [← e, hr']
        simp
      · have e := seed_z hq h
        simp [hs] at e
        have he' : y.z = v.z := conjugate_size hq hm 0
        omega

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
