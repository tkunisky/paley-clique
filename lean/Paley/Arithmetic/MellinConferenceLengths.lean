/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceCenter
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
The endpoint translation rule at each length, in both signs.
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

def atZero (x : V) := rootsOf (stalkAt x.rep 0)
def atInf (x : V) := rootsOf (atInfinity x.rep)
def first (x : V) := height K ι x.atZero
def last (x : V) := height K ι x.atInf

theorem first_zero (x : V) : x.first 0 = x.z := by
  rw [first, height, atZero, NecklaceTwistedOrigin.roots_card]; rfl

theorem last_zero (x : V) : x.last 0 = x.i := by
  rw [last, height, atInf, NecklaceTwistedOrigin.roots_card]; rfl

theorem atZero_rev (x : V) : x.rev.atZero = x.atInf := by
  refine psum_ext (roots_nonzero _) (roots_nonzero _) fun n _ ↦ ?_
  rw [atZero, atInf, psum_roots, psum_roots]
  exact x.near_rev n

theorem first_rev (x : V) (n : ℕ) : x.rev.first n = x.last n := by
  rw [first, atZero_rev]; rfl

theorem last_rev (x : V) (n : ℕ) : x.rev.last n = x.first n := by
  rw [← first_rev, rev_rev]

theorem twist_j (x : V) : (j hq x).twist = ji hq x.twist := rfl

theorem twist_ji (x : V) : (ji hq x).twist = j hq x.twist := by
  rw [ji, twist_twist, j, twist_twist]

theorem j_twist (x : V) : j hq x.twist = (ji hq x).twist := (twist_ji hq x).symm

theorem ji_twist (x : V) : ji hq x.twist = (j hq x).twist := rfl

theorem first_ji (x : V) (n : ℕ) : (ji hq x).first n = x.first (n + 1) := by
  symm
  apply height_low (stalkAt x.rep 0) (stalkAt (ji hq x).rep 0)
  · refine psum_ext (fun he ↦ roots_nonzero _ (Multiset.mem_filter.mp he).1)
      (scaled_ne_zero (Units.ne_zero _) (roots_nonzero _)) ?_
    intro m _
    rw [psum_mul, psum_roots]
    exact low_near hq x m
  exact fun _ he ↦ (ji hq x).pure.stalk_bound 0 _ (NecklaceTwistedOrigin.eigen he)

theorem first_j (x : V) (n : ℕ) : (j hq x).first (n + 1) = x.first n := by
  rw [← first_ji hq, ji_j]

theorem last_j (x : V) (n : ℕ) : (j hq x).last n = x.last (n + 1) := by
  rw [← first_rev, ← ji_rev, first_ji, first_rev]

theorem last_ji (x : V) (n : ℕ) : (ji hq x).last (n + 1) = x.last n := by
  rw [← last_j hq, j_ji]

theorem first_step (x : V) (n : ℕ) :
    ((step hq x).map fun y ↦ y.first n).sum =
      (j hq (j hq x)).first n + (ji hq (ji hq x)).first n := by
  induction n generalizing x with
  | zero => simpa only [first_zero] using z_step hq x
  | succ n ih =>
    have h := ((ji_perm hq x).map (fun y ↦ y.first n)).sum_eq
    rw [ih, j_ji] at h
    simp only [List.map_map, Function.comp_def, first_ji] at h
    rw [h, first_j, first_ji, first_ji]

theorem last_step (x : V) (n : ℕ) :
    ((step hq x).map fun y ↦ y.last n).sum =
      (ji hq (ji hq x)).last n + (j hq (j hq x)).last n := by
  have h := ((rev_perm hq x).map (fun y ↦ y.first n)).sum_eq
  simpa only [List.map_map, Function.comp_def, first_step hq, j_rev, ji_rev, first_rev] using h

theorem first_twist_step (x : V) (n : ℕ) :
    ((step hq x).map fun y ↦ y.twist.first n).sum = 2 * x.twist.first n := by
  induction n generalizing x with
  | zero => simpa only [first_zero] using z_twist_step hq x
  | succ n ih =>
    have h := ((j_perm hq x).map (fun y ↦ y.twist.first n)).sum_eq
    rw [ih] at h
    simpa only [List.map_map, Function.comp_def, twist_j, first_ji] using h

theorem last_twist_step (x : V) (n : ℕ) :
    ((step hq x).map fun y ↦ y.twist.last n).sum = 2 * x.twist.last n := by
  have h := ((rev_perm hq x).map (fun y ↦ y.twist.first n)).sum_eq
  simpa only [List.map_map, Function.comp_def, first_twist_step hq, ← rev_twist, first_rev] using h

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
