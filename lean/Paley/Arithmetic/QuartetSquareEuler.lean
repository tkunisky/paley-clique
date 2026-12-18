/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareSignal
public import Paley.Arithmetic.JacobiCubeEuler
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
Every multiplicative twist has two terms in the compactly supported trace, including both ends.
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

open Finset

theorem one_slope (hd : SimplePure ι D) (he : rootsOf (stalkAt D 1) = {b ^ 2}) :
    Normal D ‖((1 : Eˣ) : E)‖ := by
  obtain ⟨u, hu⟩ := exists_normal hd.simple
  have hr := hu.stalk 1 (b ^ 2) (NecklaceTwistedOrigin.eigen (show b ^ 2 ∈ rootsOf (stalkAt D 1) by
    rw [he]; simp))
  rw [norm_pow, norm_half K ι, one_pow] at hr
  rw [Units.val_one, norm_one, hr]
  exact hu

theorem one_drop (hr : rk D = 3) (he : rootsOf (stalkAt D 1) = {b ^ 2}) : Drop D 1 := by
  have hw := congrArg Multiset.card he
  rw [NecklaceTwistedOrigin.roots_card, Multiset.card_singleton] at hw
  change lineRank D 1 = 1 at hw
  rw [Drop, hr, hw]
  decide

variable (ι) in
theorem sum_congruent (η : MulChar K E)
    {k m n : ℕ} (hk : k ≠ 0) (hn : n = 2 ^ (m + 1) * k) :
    ((2 : E) ^ (m+1))⁻¹ *
      ((∑ z : (L n)ˣ, signal (b ^ n) z.val * η (Algebra.norm K z.val)) + 2) ∈ ball := by
  let F (x : (L n)ˣ) := η (Algebra.norm K x.val)
  have h₁ : F 1 = 1 := by simp [F]
  have hm (x y : (L n)ˣ) : F (x*y) = F x * F y := by simp [F]
  have h := congruent ι hk hn F (Cube.transform η n) (Cube.character_ball F h₁ hm)
  rw [h₁] at h
  have hc := Cube.card_congruent (K := K) hk hn
  have ht : ((2 : E) ^ (m+1))⁻¹ * ∑ z, F z ∈ ball := by
    rcases Cube.multiplicative F hm with he | he
    · simp [he]
    rwa [he]
  have hw := ball.add_mem h (ball.mul_mem (show (3 : E) ∈ ball by simp) ht)
  refine Eq.mpr (congrArg (fun a : E ↦ a ∈ ball) ?_) hw
  dsimp only [F]
  ring

def TwistTrace (ι : E →+* ℂ) (η : MulChar K E) (D : W) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ z : (L n)ˣ, values D n z.val = η (Algebra.norm K z.val) *
    signal ((halfTwist K 2 ι : E) ^ n) z.val

theorem euler (hd : SimplePure ι D) (hr : rk D = 3) (he : rootsOf (stalkAt D 1) = {b ^ 2})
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
        (∑ z : (L n)ˣ, signal (b ^ n) z.val * η (Algebra.norm K z.val)) := by
      exact Finset.sum_congr rfl fun z _ ↦ (hv n hn z).trans (mul_comm _ _)
    change _ * (Curve.mass D 0 n - 2) ∈ ball
    rw [Cube.mass_trace hd h hn, e]
    have hw := ball.neg_mem (sum_congruent ι η (m := m) (n := n) hk rfl)
    refine Eq.mpr (congrArg (fun a : E ↦ a ∈ ball) ?_) hw
    ring
  rw [Curve.mass_zero, sub_eq_zero] at hx
  exact_mod_cast hx

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
