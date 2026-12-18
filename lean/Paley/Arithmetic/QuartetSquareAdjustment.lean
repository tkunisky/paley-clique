/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareEverywhere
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
The point-dependent term modulo powers of two, after deleting the identity.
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

variable (ι : E →+* ℂ)
local notation "s" => (halfTwist K 2 ι : E)
local notation "A" n:max => algebraMap K (galoisExtension K n)

theorem raw_congruent (hd : Slope D.directImage ‖(u : E)‖)
    (m k n : ℕ) (hk : k ≠ 0) (hn : n = 2 ^ (m + 1) * k) (a : K) (ha : a ≠ 0) :
    ((2 : E) ^ (m + 1))⁻¹ * ((u : E)⁻¹ ^ n *
      (squareRaw (s ^ n) (values D n) ((A n) a) - 3 * (s ^ n) ^ 3 * values D n ((A n) a) +
        3 * s ^ n * ∑ z : (L n)ˣ, values D n z.val)) ∈ ball := by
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
  have he := congruent ι hk hn f hi hb
  have hs : s ^ n ∈ ball := by
    change ‖_‖ ≤ (1 : ℝ)
    simp only [norm_pow, norm_half K ι, one_pow, le_refl]
  have hc : ((2 : E) ^ (m + 1))⁻¹ * (1 - (s ^ n) ^ 2) ∈ ball := by
    have h := ball.mul_mem (Cube.card_congruent (K := K) hk hn) (ball.pow_mem hs 2)
    refine Eq.mpr (congrArg (fun x : E ↦ x ∈ ball) ?_) h
    linear_combination -((2 : E) ^ (m + 1))⁻¹ * half_pow_sq (K := K) ι hn'
  have h₂ := ball.add_mem (ball.mul_mem (ball.neg_mem hs) he)
    (ball.mul_mem (ball.mul_mem (ball.mul_mem (show (2 : E) ∈ ball by simp) hs) hc) (hb 1))
  let e := ((Equiv.inv (L n)ˣ).trans (Equiv.mulLeft t))
  have ht (x : (L n)ˣ) : (e x).val = ↑t / x.val := by
    simp [e, div_eq_mul_inv]
  have eq₁ : (∑ z, f z) = (u : E)⁻¹ ^ n * ∑ z : (L n)ˣ, values D n z.val := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv e _ _ fun x ↦ by rw [ht]
  have eq₂ : (∑ z, signal (s ^ n) (z : (L n)ˣ).val * f z) =
      (u : E)⁻¹ ^ n * ∑ z : (L n)ˣ, signal (s ^ n) z.val * values D n (t.val / z.val) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ mul_left_comm _ _ _
  have eq₃ : f 1 = (u : E)⁻¹ ^ n * values D n t.val := by simp [f]
  rw [eq₂, eq₁, eq₃, show t.val = (A n) a from rfl] at h₂
  rw [squareRaw, squareAct_div]
  refine Eq.mpr (congrArg (fun x : E ↦ x ∈ ball) ?_) h₂
  ring

def adjusted (D : LisseOnDenseOpen K 2) (n : ℕ) (x : L n) :=
  squareRaw (s ^ n) (values D n) x - 3 * (s ^ n) ^ 3 * values D n x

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

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
