/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeTorus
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
# Euler characteristic of the character twists
One stalk with root one normalizes the two-adic slope.
The congruence for the torus sum then gives total rank two.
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
local notation "b" => (halfTwist K 2 ι : E)

theorem one_slope (hd : SimplePure ι D) (he : rootsOf (stalkAt D 1) = {1}) :
    Normal D ‖((1 : Eˣ) : E)‖ := by
  obtain ⟨u, hu⟩ := exists_normal hd.simple
  have hr := hu.stalk 1 1 (NecklaceTwistedOrigin.eigen (show 1 ∈ rootsOf (stalkAt D 1) by
    rw [he]; simp))
  rw [Units.val_one, hr]
  exact hu

theorem one_drop (hr : rk D = 3) (he : rootsOf (stalkAt D 1) = {1}) : Drop D 1 := by
  have hw := congrArg Multiset.card he
  rw [NecklaceTwistedOrigin.roots_card, Multiset.card_singleton] at hw
  change lineRank D 1 = 1 at hw
  rw [Drop, hr, hw]
  decide

theorem mass_trace (hd : SimplePure ι D) (hr : Drop D 1) {n : ℕ} (hn : n ≠ 0) :
    Curve.mass D 0 n = -∑ x : (L n)ˣ, values D n x.val := by
  have h := hr.sum hd.simple hn
  rw [sum_split, ← map_zero (algebraMap K (L n)), rational] at h
  unfold Curve.mass
  linear_combination h

def TwistTrace (ι : E →+* ℂ) (η : MulChar K E) (D : W) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ z : (L n)ˣ, values D n z.val = η (Algebra.norm K z.val) *
    (((halfTwist K 2 ι : E) ^ n) ^ 2 * cubeSign E z.val + if z.val = 1 then 1 else 0)

theorem euler (hd : SimplePure ι D) (hr : rk D = 3) (he : rootsOf (stalkAt D 1) = {1})
    {η : MulChar K E} (hv : TwistTrace ι η D) :
    middleRank D + infRank D + lineRank D 0 = 2 := by
  have h := one_drop hr he
  have hm : Recurrent (Curve.mass D 0) := by
    simpa only [Units.val_one, inv_one, one_pow, one_mul] using
      h.mass_recurrent hd.simple (u := 1) (one_slope hd he) 0
  have ht : Recurrent (fun _ ↦ (2 : E)) := by
    change Series ball (fun _ ↦ (2 : E))
    simpa using Series.term (R := ball) 2 (one_ne_zero : (1 : E) ≠ 0) (by simp)
  have hx := (Projected.recurrent (hm.sub ht)).zero fun m k hk ↦ by
    let n := 2 ^ (m+1) * k
    have hn : n ≠ 0 := by unfold n; positivity
    have e : (∑ z : (L n)ˣ, values D n z.val) =
        (b ^ n) ^ 2 * (∑ z : (L n)ˣ, cubeSign E z.val * η (Algebra.norm K z.val)) + 1 := by
      simp only [hv n hn, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
      congr 1
      · rw [mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp
    change _ * (Curve.mass D 0 n - 2) ∈ ball
    rw [mass_trace hd h hn, e]
    have hw := ball.neg_mem (sum_congruent ι η (m := m) (n := n) hk rfl)
    refine Eq.mpr (congrArg (fun a : E ↦ a ∈ ball) ?_) hw
    ring
  rw [Curve.mass_zero, sub_eq_zero] at hx
  exact_mod_cast hx

end Cube

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
