/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareStalks
public import Paley.Arithmetic.JacobiCubeTorus
import all Paley.Arithmetic.MellinConferenceOrbits
import all Paley.Arithmetic.MellinConferenceMoving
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
Count the nonsquare orbits with the signed Legendre trace as an extra weight.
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

open Finset LegendreSecondMoment

local notation "leg" => MellinByConference.signed E

theorem first_congruent {k m n : ℕ} (hk : k ≠ 0) (hn : n = 2 ^ (m + 1) * k)
    (F : (L n)ˣ → E) (hi : ∀ z, F (z ^ q) = F z) (hb : ∀ z, F z ∈ ball) :
    ((2 : E) ^ (m+1))⁻¹ * ((∑ z, leg (z : (L n)ˣ).val * F z) +
      2 * ((∑ z, F z) - F 1)) ∈ ball := by
  classical
  have hn' : n ≠ 0 := by rw [hn]; positivity
  let G (x : Bad (L n) 1) := F x.val.1
  have hc : Fintype.card (L n) = q ^ (k * 2 ^ (m + 1)) := by
    rw [mul_comm k, ← hn, ← Nat.card_eq_fintype_card, nat_card_galoisExtension _ _ hn',
      Nat.card_eq_fintype_card]
  have hg (x : Bad (L n) 1) : G (MellinModTwoEuler.move 1
      (frobeniusAlgEquivOfAlgebraic K (L n)).toRingEquiv x) = G x := by
    refine (congrArg F (Units.ext ?_)).trans (hi x.val.1)
    change frobeniusAlgEquivOfAlgebraic K (L n) x.val.1.val = _
    rw [coe_frobeniusAlgEquivOfAlgebraic, Units.val_pow_eq_pow_val]
  have he := weighted_bad (K := L n) (k := K) (Fact.out (p := ringChar K ≠ 2)) 1 m k hc
    G hg (fun _ ↦ hb _)
  have hs : ∑ z, F z ∈ ball := ball.sum_mem fun z _ ↦ hb z
  have hw := ball.sub_mem (ball.mul_mem (Cube.card_congruent (K := K) hk hn)
    (ball.sub_mem hs (hb 1))) (ball.mul_mem (natCast_mem ball 2) he)
  rw [Nat.cast_ofNat] at hw
  refine Eq.mpr (congrArg (fun a : E ↦ a ∈ ball) ?_) hw
  dsimp only [G]
  linear_combination ((2 : E) ^ (m + 1))⁻¹ * signed_total F

theorem second_congruent {k m n : ℕ} (hk : k ≠ 0) (hn : n = 2 ^ (m + 1) * k)
    (F : (L n)ˣ → E) (hi : ∀ z, F (z ^ q) = F z) (hb : ∀ z, F z ∈ ball) :
    ((2 : E) ^ (m+1))⁻¹ * ((∑ z, leg (z : (L n)ˣ).val ^ 2 * F z) -
      4 * ((∑ z, F z) - F 1)) ∈ ball := by
  let G (z : (L n)ˣ) := leg z.val * F z
  have hg (z) : G (z ^ q) = G z := by
    dsimp only [G]
    rw [hi]
    let e := frobeniusAlgEquivOfAlgebraic K (L n)
    have he : (z ^ q).val = e z.val := by
      rw [Units.val_pow_eq_pow_val]
      simp only [e, coe_frobeniusAlgEquivOfAlgebraic]
    rw [he]
    exact congrArg (· * F z) (kernel_change e.toRingEquiv z.val)
  have hm (z) : G z ∈ ball := by
    apply ball.mul_mem _ (hb z)
    rw [MellinByConference.signed, chi]
    exact ball.mul_mem (intCast_mem ball _) (intCast_mem ball _)
  have h₀ : G 1 = 0 := by simp [G, MellinByConference.signed, chi]
  have h := first_congruent hk hn G hg hm
  rw [h₀, sub_zero] at h
  have he := ball.sub_mem h (ball.mul_mem (show (2 : E) ∈ ball by simp)
    (first_congruent hk hn F hi hb))
  simp only [G, ← mul_assoc, ← sq] at he
  refine Eq.mpr (congrArg (fun a : E ↦ a ∈ ball) ?_) he
  ring

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
