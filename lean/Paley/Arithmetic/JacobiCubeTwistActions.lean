/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeBessel
public import Paley.Arithmetic.JacobiCubeSeparation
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
Both signed operators and their twists commute on all integer-valued functions.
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

open Action

private theorem flat {I : Type} (A B : Action I) (f : I → ℤ) (y : I) :
    A.act (B.act f) y = (((A.step y).flatMap B.step).map f).sum := by
  rw [Action.act]
  induction A.step y with
  | nil => rfl
  | cons z s ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons,
      List.map_append, List.sum_append, ih]; rfl

private theorem counts {I : Type} [DecidableEq I] (x : I) (s : List I) :
    (s.map (point x)).sum = (s.count x : ℤ) := by
  induction s with
  | nil => simp
  | cons z s ih =>
    by_cases he : z = x
    · simp [he, ih, add_comm]
    · simp [he, ih]

variable {A B : Action (Vertex K ι)} {f g : Signal K}

theorem Models.commute (h : Models A f) (h' : Models B g) (v : V → ℤ) :
    A.act (B.act v) = B.act (A.act v) := by
  classical
  funext y
  rw [flat, flat]
  suffices ((A.step y).flatMap B.step).Perm ((B.step y).flatMap A.step) from
    (this.map v).sum_eq
  apply List.perm_iff_count.mpr
  intro x
  have he := congrFun (h.commute_point h' x) y
  rw [flat, flat, counts, counts] at he
  exact_mod_cast he
def rot (g : Signal K) : Signal K := fun i η ↦ g i (η * Tower.twist K i)

omit [Fact (ringChar K ≠ 2)] in
theorem Bdd.rot (h : Bdd f) : Bdd (Third.rot f) := by
  obtain ⟨C, hc⟩ := h
  exact ⟨C, fun i _ ↦ hc i _⟩

theorem probe_twist (x y : V) (f : Signal K) (i : ℕ) :
    probe x.twist y.twist f i = probe x y (rot f) i := by
  classical
  let := Fintype.ofFinite (M i)
  simp only [probe, Tower.mean, LinearMap.coe_mk, AddHom.coe_mk]
  refine congrArg (_ * ·) (Fintype.sum_equiv (Equiv.mulRight (Tower.twist K i)) _ _ ?_)
  intro η
  simp only [show Equiv.mulRight (Tower.twist K i) η = η * Tower.twist K i from rfl,
    Pi.mul_apply, test, cross, fourier_twist, rot, twist_pair]

theorem Models.rotate (h : Models A f)
    (he : ∀ x, B.step x = (A.step x.twist).map twist) : Models B (rot f) where
  bound := h.bound.rot
  weak x y g hg := by
    have eq : rot (rot g * f) = g * rot f := by
      funext i η
      simp only [rot, Pi.mul_apply, twist_pair]
    have ht := h.weak x.twist y.twist (rot g) hg.rot
    simp only [probe_twist, eq] at ht
    have hs (z : V) (i : ℕ) : probe x z.twist g i = probe x.twist z (rot g) i := by
      simpa only [twist_twist] using probe_twist x.twist z g i
    simpa only [he, List.map_map, Function.comp_def, hs] using ht

theorem model_right : Models (right (ι := ι) hq) (rot (root K)) :=
  (model hq).rotate fun _ ↦ rfl

theorem model_two_right : Models (Vertex.right (ι := ι) hq) (rot (Tower.signed hq)) :=
  (model_two hq).rotate fun _ ↦ rfl

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
