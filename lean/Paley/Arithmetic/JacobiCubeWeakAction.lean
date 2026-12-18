/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeFourier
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
The two signed multipliers act on coefficients tested against any bounded function of the character.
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

abbrev Signal (K : Type) [Field K] [Fintype K] :=
  ∀ i : ℕ, MulChar (galoisExtension K (i + 1)) ℂ → ℝ

def Bdd (f : Signal K) := ∃ C : ℝ, ∀ i η, ‖f i η‖ ≤ C

def probe (x y : V) (f : Signal K) (i : ℕ) := Tower.mean K i (f i * test x y i)

structure Models (A : Action V) (g : Signal K) : Prop where
  bound : Bdd g
  weak : ∀ x y : V, ∀ f : Signal K, Bdd f → Tendsto (fun i ↦ probe x y (f * g) i -
      ((A.step y).map fun z ↦ probe x z f i).sum) atTop (𝓝 0)

theorem probe_list (x : V) (s : List V) (f : Signal K) (i : ℕ) :
    Tower.mean K i (f i * (fun η ↦ (s.map fun z ↦ test x z i η).sum)) =
      (s.map fun z ↦ probe x z f i).sum := by
  induction s with
  | nil =>
    change Tower.mean K i (f i * 0) = 0
    rw [mul_zero, map_zero]
  | cons z s ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [show (fun η ↦ test x z i η + (s.map fun w ↦ test x w i η).sum) =
      test x z i + (fun η ↦ (s.map fun w ↦ test x w i η).sum) from rfl, mul_add, map_add, ih]
    rfl

theorem weak {x y : V} {f g : Signal K} (s : List V) (r : Signal K)
    (hf : Bdd f) (h0 : ∀ i η, η ≠ 1 → r i η = 0)
    (he : ∀ i η, g i η * test x y i η = (s.map fun z ↦ test x z i η).sum + r i η)
    (hr : Tendsto (fun i ↦ Tower.mean K i (r i)) atTop (𝓝 0)) :
    Tendsto (fun i ↦ probe x y (f * g) i - (s.map fun z ↦ probe x z f i).sum)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf
  have h := hr.norm.const_mul C
  rw [norm_zero, mul_zero] at h
  refine squeeze_zero_norm (fun i ↦ ?_) h
  have h1 : g i * test x y i = (fun η ↦ (s.map fun z ↦ test x z i η).sum) + r i :=
    funext (he i)
  have h2 : f i * r i = f i 1 • r i := by
    funext η
    by_cases hη : η = 1
    · subst η; rfl
    simp [h0 i η hη]
  rw [probe, Pi.mul_apply, mul_assoc, h1, mul_add, h2, map_add, probe_list, add_sub_cancel_left,
    map_smul, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

theorem model : Models (left (ι := ι) hq) (root K) where
  bound := ⟨2, fun i η ↦ by rw [Real.norm_eq_abs]; exact root_bound hq i η⟩
  weak x y f hf := by
    refine weak _ (residual x y) hf (fun i _ ↦ residual_zero _ _ i) (test_step hq x y) ?_
    simp only [residual, cross_mean]
    exact (Cube.dot_ends y.pure x.pure).comp (tendsto_add_atTop_nat 1)

theorem model_two : Models (Vertex.left (ι := ι) hq) (Tower.signed hq) where
  bound := by
    refine ⟨2, fun i η ↦ ?_⟩
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_mellinSignedSum_le_two (Tower.card hq i) _)
  weak x y f hf := by
    refine weak _ (Convolution.residual x y) hf (fun i _ ↦ Convolution.residual_zero _ _ i)
      (Convolution.test_step hq x y) ?_
    simp only [Convolution.residual, cross_mean]
    exact (dot_ends y.pure x.pure).comp (tendsto_add_atTop_nat 1)

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
