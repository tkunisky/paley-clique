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
# Comparing two rational fibers modulo powers of two
Subtract three copies of the shifted input from the raw cubic convolution.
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

variable (ι : E →+* ℂ)
local notation "s" => (halfTwist K 2 ι : E)
local notation "A" n:max => algebraMap K (galoisExtension K n)

theorem raw_congruent (hd : Slope D.directImage ‖(u : E)‖)
    (m k n : ℕ) (hk : k ≠ 0) (hn : n = 2 ^ (m + 1) * k) (a : K) (ha : a ≠ 0) :
    ((2 : E) ^ (m + 1))⁻¹ * ((u : E)⁻¹ ^ n *
      (cubeRaw (s ^ n) (values D n) ((A n) a) + 3 * (s ^ n) ^ 3 *
        ((∑ z : (L n)ˣ, values D n z.val) - values D n ((A n) a)))) ∈ ball := by
  classical
  have hn' : n ≠ 0 := by rw [hn]; positivity
  let t := Units.mk0 ((A n) a) (map_ne_zero_iff _ (algebraMap K (L n)).injective |>.mpr ha)
  let f (z : (L n)ˣ) := (u : E)⁻¹ ^ n * values D n (↑t / z.val)
  have hi (z : (L n)ˣ) : f (z ^ q) = f z := by
    let e := frobeniusAlgEquivOfAlgebraic K (L n)
    change (u : E)⁻¹ ^ n * values D n ((A n) a / (z ^ q).val) = _
    rw [Units.val_pow_eq_pow_val, ← show e z.val = z.val ^ q by
      rw [coe_frobeniusAlgEquivOfAlgebraic], ← e.commutes a, ← map_div₀, values_aut D _ e]
    rfl
  have hb (z : (L n)ˣ) : f z ∈ ball := scaled_value (u := u) hd n _
  have he := congruent hk hn f hi hb
  have hs : -((s ^ n) ^ 3) ∈ ball := by
    change ‖_‖ ≤ (1 : ℝ)
    simp only [norm_neg, norm_pow, norm_half K ι, one_pow, le_refl]
  have h₂ := ball.mul_mem hs he
  let e := ((Equiv.inv (L n)ˣ).trans (Equiv.mulLeft t))
  have ht (x : (L n)ˣ) : (e x).val = ↑t / x.val := by
    simp [e, div_eq_mul_inv]
  have ht' (x : (L n)ˣ) : t * (e x)⁻¹ = x := by
    simp [e, mul_left_comm t]
  have eq₁ : (∑ z, f z) = (u : E)⁻¹ ^ n * ∑ z : (L n)ˣ, values D n z.val := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv e _ _ fun x ↦ by rw [ht]
  have eq₂ : -((s ^ n) ^ 3) * ∑ z, cubeSign E (z : (L n)ˣ).val * f z =
      (u : E)⁻¹ ^ n * cubeRaw (s ^ n) (values D n) t.val := by
    rw [cubeRaw_units, convolve, Finset.mul_sum, Finset.mul_sum]
    refine Fintype.sum_equiv e _ _ fun z ↦ ?_
    rw [ht', ht]
    dsimp only [f]
    ring
  have eq₃ : f 1 = (u : E)⁻¹ ^ n * values D n t.val := by simp [f]
  rw [mul_left_comm, mul_sub, eq₂, eq₁, eq₃] at h₂
  have ht₀ : t.val = (A n) a := rfl
  rw [ht₀] at h₂
  refine Eq.mpr (congrArg (fun x : E ↦ x ∈ ball) ?_) h₂
  ring

def adjusted (D : LisseOnDenseOpen K 2) (n : ℕ) (x : L n) :=
  cubeRaw (s ^ n) (values D n) x - 3 * (s ^ n) ^ 3 * values D n x

/-- The adjusted sum is constant modulo the two-part of the degree after
normalizing the input to have unit 2-adic radius. -/
theorem adjusted_congruent (hd : Slope D.directImage ‖(u : E)‖)
    (m k n : ℕ) (hk : k ≠ 0) (hn : n = 2 ^ (m + 1) * k)
    {a c : K} (ha : a ≠ 0) (hc : c ≠ 0) :
    ((2 : E) ^ (m + 1))⁻¹ * ((u : E)⁻¹ ^ n *
      (adjusted ι D n ((A n) a) - adjusted ι D n ((A n) c))) ∈ ball := by
  have he := ball.sub_mem (raw_congruent ι hd m k n hk hn a ha)
    (raw_congruent ι hd m k n hk hn c hc)
  refine Eq.mpr (congrArg (fun x : E ↦ x ∈ ball) ?_) he
  rw [adjusted, adjusted]
  ring

end Cube

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
