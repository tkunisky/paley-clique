/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareSize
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
The quadratic part of the local spectrum is visible after a single Jacobi transform.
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

open Classical in
theorem after_j (x : V) {t : K} (ht : t ≠ 0) :
    lower ι (stalkRoots (j hq x) t) =
      ((oppositeRoots x.rep t).map (chi E t * ·)).map (b * ·) := by
  have he := twistAt_congr x.twist.pure (x.pure.atRoot 0)
    (x.twist_value.trans x.pure.at_zero.1.symm) t
  have hχ : chi E t ≠ 0 := fun h ↦ by simpa [h] using sign_norm ht ι
  rw [stalkRoots, j, ((pair hq x.twist).finite t).smaller, roots_congr he]
  congr 1
  exact roots_scale hχ fun n hn ↦ by simpa only [sub_zero] using x.pure.mask_swap ht hn

def lowest (x : V) (t : K) := lower ι (stalkRoots (j hq x) t)

theorem sum_lowest (x : V) {t : K} (ht : t ≠ 0) :
    pool (step hq x) (fun y ↦ lowest hq y t) = slight K ι (stalkRoots (j hq x) t) := by
  rw [← lower_step hq _ ht]
  have e := ((j_perm hq x).map (fun y ↦ lower ι (stalkRoots y t))).sum_eq
  simpa only [pool, List.map_map, Function.comp_def, lowest] using e

theorem zero_iff (x : V) (t : K) :
    slight K ι (stalkRoots (j hq x) t) = 0 ↔ lowest hq x t = 0 := by
  constructor
  · intro h
    have hc := congrArg Multiset.card h
    simp only [slight, Multiset.card_add, Multiset.card_map, Multiset.card_zero] at hc
    exact Multiset.card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hc)
  intro h
  change lower ι _ = 0 at h
  rw [slight, h]
  simp [lower]

theorem low_preserved {x y : V} {t : K} (ht : t ≠ 0) (h : lowest hq x t ≠ 0)
    (hy : y ∈ step hq x) : lowest hq y t ≠ 0 := by
  intro he
  have hz := (zero_iff hq y t).mpr he
  rw [← sum_lowest hq y ht] at hz
  obtain ⟨z, hz'⟩ := Multiset.exists_mem_of_ne_zero h
  have he' := (mem_pool (step hq y) (fun v ↦ lowest hq v t) z).mpr
    ⟨x,step_back hq hy,hz'⟩
  rw [hz] at he'
  exact Multiset.notMem_zero _ he'

theorem single_of_one {x : V} {t : K} (ht : t ≠ 0)
    (h : (slight K ι (stalkRoots (j hq x) t)).card = 1) : ∃ y, step hq x = [y] := by
  have hn : lowest hq x t ≠ 0 := fun e ↦ by simp [(zero_iff hq x t).mpr e] at h
  have hl (y : V) (hy : y ∈ step hq x) : 0 < (lowest hq y t).card :=
    Multiset.card_pos.mpr (low_preserved hq ht hn hy)
  rw [← sum_lowest hq x ht, card_pool] at h
  cases he : step hq x with
  | nil => simp [he] at h
  | cons y l =>
    cases l with
    | nil => exact ⟨y, rfl⟩
    | cons z l =>
      have hy := hl y (by simp [he])
      have hz := hl z (by simp [he])
      simp only [he, List.map_cons, List.sum_cons] at h
      omega

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
