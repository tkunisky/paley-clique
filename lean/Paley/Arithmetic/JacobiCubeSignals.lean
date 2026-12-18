/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeWeakAction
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
Represent a product of the signed multipliers by a product of their actions on constituents.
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

open Paley.FreeProb.AmalgamatedCentering Finset
local notation "M" i:max => MulChar (L(i + 1)) ℂ

variable {A B : Action (Vertex K ι)} {g f : Signal K} {x : Vertex K ι} {v w : Vertex K ι → ℤ}

omit [Fact (ringChar K ≠ 2)] in
theorem bdd_one : Bdd (1 : Signal K) := ⟨1, fun _ _ ↦ by simp⟩

omit [Fact (ringChar K ≠ 2)] in
theorem Bdd.mul (hf : Bdd f) (hg : Bdd g) : Bdd (f * g) := by
  obtain ⟨C, hc⟩ := hf
  obtain ⟨D, hd⟩ := hg
  refine ⟨C * D, fun i η ↦ ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, norm_mul]
  exact mul_le_mul (hc i η) (hd i η) (norm_nonneg _) ((norm_nonneg _).trans (hc i η))

structure Reps (x : V) (f : Signal K) (v : V → ℤ) : Prop where
  bound : Bdd f
  coeff : ∀ y, Mean (probe x y f) (Convolution.weight x * v y)

theorem base (x : V) : Reps x 1 (Action.point x) := by
  refine ⟨bdd_one, fun y ↦ ?_⟩
  have h : probe x y 1 = fun i ↦ Tower.mean K i (test x y i) := by
    funext i
    simp only [probe, Pi.one_apply, one_mul]
  rw [h]
  exact test_base x y

theorem Reps.list (h : Reps x f v) (s : List V) :
    Mean (fun i ↦ (s.map fun y ↦ probe x y f i).sum)
      (Convolution.weight x * ((s.map v).sum : ℤ)) := by
  induction s with
  | nil => simpa using mean_zero
  | cons y s ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add]
    exact mean_add (h.coeff y) ih

theorem Reps.product (h : Reps x f v) (hg : Models A g) :
    Reps x (f * g) (A.act v) :=
  ⟨h.bound.mul hg.bound, fun y ↦ (h.list _).of_diff (hg.weak x y _ h.bound)⟩

theorem Reps.sub (h : Reps x f v) (h' : Reps x g w) :
    Reps x (f - g) (v - w) := by
  constructor
  · obtain ⟨C, hc⟩ := h.bound
    obtain ⟨D, hd⟩ := h'.bound
    exact ⟨C + D, fun i η ↦ (norm_sub_le _ _).trans (add_le_add (hc i η) (hd i η))⟩
  intro y
  have he := (show Tendsto _ _ _ from h.coeff y).sub (show Tendsto _ _ _ from h'.coeff y)
  simpa only [Mean, probe, Pi.sub_apply, Int.cast_sub, sub_mul, map_sub, sum_sub_distrib,
    mul_sub] using he

theorem Reps.unique (h : Reps x f v) (h' : Reps x f w) : v = w := by
  funext y
  exact Int.cast_injective (α := ℝ) (mul_left_cancel₀ (Convolution.weight_pos x).ne'
    (tendsto_nhds_unique (h.coeff y) (h'.coeff y)))

theorem Reps.balance {y : V} (h : Reps x f v) (h' : Reps y f w) :
    Convolution.weight x * v y = Convolution.weight y * w x := by
  have he := h.coeff y
  rw [show probe x y f = probe y x f by funext i; rw [probe, probe, test_symm x y]] at he
  exact tendsto_nhds_unique he (h'.coeff x)

theorem Models.commute_point (h : Models A f) (h' : Models B g) (x : V) :
    A.act (B.act (Action.point x)) = B.act (A.act (Action.point x)) := by
  have e := ((base x).product h').product h
  rw [one_mul, mul_comm] at e
  exact e.unique (by simpa only [one_mul] using ((base x).product h).product h')

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
