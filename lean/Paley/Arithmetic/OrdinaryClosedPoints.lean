/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinarySlope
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

/-!
The trace sum off the two marks, grouped by closed point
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

open LegendreSheaf LegendreSecondMoment NecklaceLocalFourier
local notation "deg₀" => Scheme.Hom.degreeOver (Y ↘ pt)

open Finset
local notation "Z₀" => (Scheme.finitePoints (affineLine K))

include hq in
theorem Leg.weighted (h : Leg ι D) (z : Z₀) (hz : z ≠ linePoint 0)
    (hy : z ≠ linePoint 1) {n d m : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hm : 2 ^ m ∣ n) :
    ((2 : E) ^ m)⁻¹ * (d * (psum (spectrumAt D z) (n / d) - 2)) ∈ ball := by
  have he := Nat.mul_div_cancel' hd
  obtain ⟨j, k, hk, hp⟩ := Nat.exists_eq_two_pow_mul_odd
    (show n / d ≠ 0 from fun e ↦ hn (by rw [← he, e, mul_zero]))
  have hl : 2 ^ m ∣ d * 2 ^ j := by
    apply ((Nat.coprime_two_left.mpr hk).pow_left m).dvd_of_dvd_mul_right
    rw [mul_assoc, ← hp, he]
    exact hm
  obtain ⟨l, hl⟩ := hl
  have hl' : (d : E) * 2 ^ j = 2 ^ m * l := by exact_mod_cast hl
  rw [hp]
  convert ball.mul_mem (natCast_mem ball l)
    (h.congruent hq z hz hy j k (by obtain ⟨k, rfl⟩ := hk; omega)) using 1
  field_simp
  linear_combination (psum (spectrumAt D z) (2 ^ j * k) - 2) * hl'

/-- Trace of the negative compactly supported class on the line without 0 and 1. -/
def omass (D : W) (n : ℕ) : E := Curve.mass D 0 n + tr (stalkAt D 1) n

theorem omass_recurrence (hd : SimplePure ι D) (hs : Three (Drop D))
    (h : Normal D ‖(u : E)‖) :
    Recurrent (fun n ↦ (u : E)⁻¹ ^ n * omass D n) := by
  obtain ⟨_, _, -, -, -, -, -, ha, -⟩ := hs 0
  simp only [omass, mul_add]
  exact (ha.mass_recurrent hd.simple h 0).add (h.stalk 1).recurrent

omit [Fact (ringChar K ≠ 2)] in
theorem line_degree (a : K) : deg₀ (linePoint a).val = 1 :=
  Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
    ((AffineSpace.fieldPointsEquiv K (L 1)).symm (algebraMap K _ a)))

def atPlace (D : W) (n : ℕ) (z : Z₀) : E :=
  (deg₀ z.val : E) * psum (spectrumAt D z) (n / deg₀ z.val)

theorem atPlace_mark (D : W) (n : ℕ) (a : K) :
    atPlace D n (linePoint a) = tr (stalkAt D a) n := by
  rw [atPlace, line_degree, Nat.cast_one, one_mul, Nat.div_one, spectrumAt, psum_roots]

theorem closed_places {n : ℕ} (hn : n ≠ 0) :
    ∃ s : Finset Z₀, (∀ z ∈ s, z ≠ linePoint 0 ∧ z ≠ linePoint 1 ∧ deg₀ z.val ∣ n) ∧
      ∀ (D : W), SimplePure ι D → Three (Drop D) → omass D n = -∑ z ∈ s, atPlace D n z := by
  classical
  let T₀ := ((Y ↘ pt).finite_setOf_degreeOver_le n).toFinset
  let U := T₀.filter fun z ↦ deg₀ z.val ∣ n
  have ht (z : Z₀) (h : deg₀ z.val ∣ n) : z ∈ T₀ :=
    Set.Finite.mem_toFinset _ |>.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
  have hm (a : K) : linePoint a ∈ U := by
    have h : deg₀ (linePoint a).val ∣ n := by rw [line_degree]; exact one_dvd _
    exact mem_filter.mpr ⟨ht _ h, h⟩
  refine ⟨(U.erase (linePoint 0)).erase (linePoint 1), ?_, ?_⟩
  · intro z hz
    obtain ⟨h₁, hz⟩ := mem_erase.mp hz
    obtain ⟨h₀, hz⟩ := mem_erase.mp hz
    exact ⟨h₀, h₁, (mem_filter.mp hz).2⟩
  intro D hd hs
  have he : (∑ x, values D n x) = ∑ z ∈ U, atPlace D n z := by
    unfold values
    rw [← NecklaceSealing.affine_sum D.directImage hn, altTrace_pos _ hn,
      sum_traceFunction_eq_sum _ hn ht]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [atPlace, spectrumAt, psum_roots]
  obtain ⟨_, _, -, -, -, -, -, ha, -⟩ := hs 0
  rw [sum_erase_eq_sub (mem_erase.mpr ⟨linePoint_injective.ne one_ne_zero, hm _⟩),
    sum_erase_eq_sub (hm 0), atPlace_mark, atPlace_mark, ← he, omass, Curve.mass]
  linear_combination ha.sum hd.simple hn

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
