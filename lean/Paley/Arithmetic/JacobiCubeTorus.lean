/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeCongruence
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
# The Mellin sum modulo the two-part
Every character on the extension torus has total zero or $Q-1$.
In either case the trace sum of the signed sheaf is congruent to $-2$.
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

namespace Cube

open Finset
variable (ι : E →+* ℂ)
local notation "b" => (halfTwist K 2 ι : E)

omit [Fact (ringChar K ≠ 2)] in
theorem multiplicative [DecidableEq K] (F : Kˣ → E) (hm : ∀ x y, F (x * y) = F x * F y) :
    (∑ x, F x) = 0 ∨ (∑ x, F x) = q - 1 := by
  by_cases h : ∀ x, F x = 1
  · right
    have hc : Fintype.card Kˣ + 1 = q := by
      rw [Fintype.card_units]
      have := Fintype.card_pos (α := K)
      omega
    rw [← hc, Nat.cast_add, Nat.cast_one]
    simp [h]
  push Not at h
  obtain ⟨y,hy⟩ := h
  left
  have he : F y * ∑ x, F x = ∑ x, F x := by
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun x ↦ (hm y x).symm
  by_contra hne
  exact hy ((mul_eq_right₀ hne).mp he)

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem character_ball [Finite K] (F : Kˣ → E) (h₁ : F 1 = 1) (hm : ∀ x y, F (x * y) = F x * F y)
    (x : Kˣ) : F x ∈ ball := by
  classical
  let := Fintype.ofFinite K
  have he (n : ℕ) : F x ^ n = F (x ^ n) := by
    induction n with
    | zero => simp [h₁]
    | succ n ih => rw [pow_succ, pow_succ, ih, hm]
  have hp : ‖F x‖ ^ Fintype.card Kˣ = 1 := by
    rw [← norm_pow, he, pow_card_eq_one, h₁, norm_one]
  change ‖F x‖ ≤ 1
  by_contra! h
  exact ne_of_gt (one_lt_pow₀ h Fintype.card_ne_zero) hp

omit [Fact (ringChar K ≠ 2)] in
theorem transform (η : MulChar K E) (n : ℕ) (x : (L n)ˣ) :
    η (Algebra.norm K (x ^ q).val) = η (Algebra.norm K x.val) := by
  rw [Units.val_pow_eq_pow_val, map_pow, pow_card]

theorem sum_congruent (η : MulChar K E)
    {k m n : ℕ} (hk : k ≠ 0) (hn : n = 2 ^ (m + 1) * k) :
    ((2 : E) ^ (m+1))⁻¹ * ((b ^ n) ^ 2 *
      (∑ z : (L n)ˣ, cubeSign E z.val * η (Algebra.norm K z.val)) + 3) ∈ ball := by
  have hn' : n ≠ 0 := by rw [hn]; positivity
  let F (x : (L n)ˣ) := η (Algebra.norm K x.val)
  have h₁ : F 1 = 1 := by simp [F]
  have hm (x y : (L n)ˣ) : F (x*y) = F x * F y := by simp [F]
  have h := congruent hk hn F (transform η n) (character_ball F h₁ hm)
  rw [h₁] at h
  have hc := card_congruent (K := K) hk hn
  have ht : ((2 : E) ^ (m+1))⁻¹ * ∑ z, F z ∈ ball := by
    rcases multiplicative F hm with he | he
    · simp [he]
    rwa [he]
  have hs : (b ^ n) ^ 2 ∈ ball := by
    change ‖_‖ ≤ (1 : ℝ)
    simp only [norm_pow, norm_half K ι, one_pow, le_refl]
  have hw := ball.mul_mem hs (ball.add_mem h (ball.mul_mem
    (show (3 : E) ∈ ball by simp) (ball.add_mem hc ht)))
  refine Eq.mpr (congrArg (fun a : E ↦ a ∈ ball) ?_) hw
  dsimp only [F]
  linear_combination -3 * ((2 : E) ^ (m+1))⁻¹ * half_pow_sq (K := K) ι hn'

end Cube

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
