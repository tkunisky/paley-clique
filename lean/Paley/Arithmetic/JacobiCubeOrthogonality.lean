/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeScalarLaw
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
The cubic multiplier is asymptotically orthogonal in the Chebyshev basis.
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

def wave (K : Type) [Field K] [Fintype K] (n i : ℕ)
    (η : MulChar (galoisExtension K (i + 1)) ℂ) :=
  chebUHalf n (Cube.multiplier η).re

omit [Fact (ringChar K ≠ 2)] in
include hq in
theorem tower_mean (n i : ℕ) :
    Tower.mean K i (wave K n i) = kernel (L(i + 1)) n 1 := by
  let := Fintype.ofFinite (M i)
  exact character_mean (Tower.card hq i) n

include hq in
theorem limit (hp : ringChar K % 4 = 1) (n : ℕ) :
    Tendsto (fun i ↦ Tower.mean K i (wave K n i)) atTop
      (𝓝 (if n = 0 then (1 : ℝ) else 0)) := by
  simp_rw [tower_mean hq]
  by_cases hn : n = 0
  · simp only [hn, kernel, AppendixAMellinStep.unitDelta, ite_true]
    exact tendsto_const_nhds
  rw [ite_eq_right hn]
  have h1 : 1 < (Nat.card K : ℝ) := by exact_mod_cast Finite.one_lt_card
  have h2 := Real.tendsto_sqrt_atTop.comp
    ((tendsto_pow_atTop_atTop_of_one_lt h1).comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero_norm (fun i ↦ ?_)
    ((tendsto_const_nhds (x := (100 : ℝ) ^ n * 540056)).div_atTop h2)
  rw [Real.norm_eq_abs]
  have : Fact (ringChar (L(i + 1)) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  have ht := scalar (Tower.card hq i) (by rw [← Algebra.ringChar_eq K]; exact hp)
    (Nat.pos_of_ne_zero hn)
  simpa only [Function.comp_apply, ← Nat.card_eq_fintype_card,
    nat_card_galoisExtension _ _ (Nat.succ_ne_zero i), Nat.cast_pow] using ht

private theorem zero_term (a c : ℕ) :
    (∑ j ∈ range (min a c + 1), if a + c - 2 * j = 0 then (1 : ℝ) else 0) =
      if a = c then 1 else 0 := by
  by_cases h : a = c
  · subst c
    simp only [min_self, ↓reduceIte]
    rw [sum_eq_single a]
    · simp [show a + a - 2 * a = 0 by omega]
    · intro j hj hne
      rw [mem_range] at hj
      exact ite_eq_right (by omega)
    · simp
  rw [ite_eq_right h]
  exact sum_eq_zero fun j hj => by
    rw [mem_range] at hj
    exact ite_eq_right (by omega)

omit [Fact (ringChar K ≠ 2)] in
theorem wave_mul (a c i : ℕ) :
    wave K a i * wave K c i =
      ∑ k ∈ range (min a c + 1), wave K (a + c - 2 * k) i := by
  funext η
  simp only [Pi.mul_apply, wave, Finset.sum_apply, chebUHalf_mul_eq_sum]

include hq in
theorem ortho (hp : ringChar K % 4 = 1) (a c : ℕ) :
    Tendsto (fun i ↦ Tower.mean K i (wave K a i * wave K c i)) atTop
      (𝓝 (if a = c then (1 : ℝ) else 0)) := by
  simp only [wave_mul, map_sum]
  rw [← zero_term]
  exact tendsto_finsetSum _ fun k _ ↦ limit hq hp _

def samples (hp : ringChar K % 4 = 1) : Samples (fun n ↦ M n) where
  avg := Tower.mean K
  positive := Tower.mean_pos
  basis d := wave K (Nat.pair d.1 d.2)
  ortho d e := by
    simpa only [Nat.pair_eq_pair, ← Prod.ext_iff] using
      ortho hq hp (Nat.pair d.1 d.2) (Nat.pair e.1 e.2)

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
