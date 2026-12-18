/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeOrbits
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
# The coefficient three
For an invariant integral weight on the extension torus,
the raw signed cube acts modulo the two-part by three times the off-diagonal sum.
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

open Finset LegendreSecondMoment
local notation "b" => (halfTwist K 2 ι : E)

omit [Fintype K] in
theorem card_congruent [Finite K] {k m n : ℕ} (hk : k ≠ 0) (hn : n = 2 ^ (m + 1) * k) :
    ((2 : E) ^ (m + 1))⁻¹ * (Fintype.card (L n) - (1 : E)) ∈ ball := by
  let := Fintype.ofFinite K
  have h : ∀ i, ∃ j : ℕ, q ^ (2 ^ i * k) = 1 + 2 ^ (i+1) * j := by
    intro i
    induction i with
    | zero =>
      obtain ⟨j, hj⟩ := (Nat.odd_iff.mpr
        (odd_card_of_char_ne_two (Fact.out : ringChar K ≠ 2))).pow (n := k)
      exact ⟨j, by simpa [add_comm] using hj⟩
    | succ i ih =>
      obtain ⟨j, hj⟩ := ih
      refine ⟨j + 2 ^ i * j ^ 2, ?_⟩
      rw [pow_succ' 2 i, mul_assoc, mul_comm 2, pow_mul, hj]
      ring
  have hn' : n ≠ 0 := by rw [hn]; positivity
  have hc : Fintype.card (L n) = q ^ n := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension _ _ hn', Nat.card_eq_fintype_card]
  obtain ⟨j, hj⟩ := h (m+1)
  rw [hc, hn, hj, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
    add_sub_cancel_left, pow_succ _ (m+1), mul_assoc, inv_mul_cancel_left₀ (by positivity)]
  exact ball.mul_mem (by simp) (natCast_mem ball j)

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem triple_adjust {x d : E} (hx : x ∈ ball) (hd : d * (x - 1) ∈ ball) :
    d * (x ^ 2 - 5 * x + 7 - 3) ∈ ball := by
  rw [show x ^ 2 - 5 * x + 7 - 3 = (x - 1) * (x - 4) by ring, ← mul_assoc]
  exact ball.mul_mem hd (ball.sub_mem hx (by simp))

theorem congruent {k m n : ℕ} (hk : k ≠ 0) (hn : n = 2 ^ (m + 1) * k)
    (F : (L n)ˣ → E)
    (hi : ∀ z : (L n)ˣ, F (z ^ q) = F z) (hb : ∀ z, F z ∈ ball) :
    ((2 : E) ^ (m + 1))⁻¹ * ((∑ z, cubeSign E (z : (L n)ˣ).val * F z) -
      3 * ((∑ z, F z) - F 1)) ∈ ball := by
  classical
  have hn' : n ≠ 0 := by rw [hn]; positivity
  have hc : Fintype.card (L n) = q ^ (k * 2 ^ (m + 1)) := by
    rw [mul_comm k, ← hn, ← Nat.card_eq_fintype_card, nat_card_galoisExtension _ _ hn',
      Nat.card_eq_fintype_card]
  let G (x : Bad (L n)) := F x.val.1
  have hi' (x : Bad (L n)) : G (move
      (frobeniusAlgEquivOfAlgebraic K (L n)).toRingEquiv x) = G x := by
    refine (congrArg F (Units.ext ?_)).trans (hi x.val.1)
    change frobeniusAlgEquivOfAlgebraic K (L n) x.val.1.val = _
    rw [coe_frobeniusAlgEquivOfAlgebraic, Units.val_pow_eq_pow_val]
  have h := weighted_bad (K := L n) (k := K) (Fact.out (p := ringChar K ≠ 2)) m k
    hc G hi' (fun x ↦ hb x.val.1)
  have ht := triple_adjust (natCast_mem ball _) (card_congruent (K := K) hk hn)
  have hs : ∑ z, F z ∈ ball := ball.sum_mem fun z _ ↦ hb z
  have hw := ball.sub_mem
    (ball.mul_mem ht (ball.sub_mem hs (hb 1)))
    (ball.mul_mem (natCast_mem ball 2) h)
  rw [Nat.cast_ofNat] at hw
  refine Eq.mpr (congrArg (fun a : E ↦ a ∈ ball) ?_) hw
  dsimp [G]
  linear_combination ((2 : E) ^ (m + 1))⁻¹ * total F

end Cube

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
