/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryClosedPoints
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
The Euler characteristic off zero, one and infinity doubles under ordinary insertion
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

theorem scaled_atPlace (hn : Normal D ‖(u : E)‖) {n : ℕ} (z : Z₀) (hz : deg₀ z.val ∣ n) :
    (u : E)⁻¹ ^ n * psum (spectrumAt D z) (n / deg₀ z.val) ∈ ball := by
  change ‖_‖ ≤ (1 : ℝ)
  rw [spectrumAt, psum_roots, norm_mul, norm_pow, norm_inv, inv_pow,
    inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr u.ne_zero) _), mul_one]
  have h := (hn.line z).trace_bound (by positivity) (n / deg₀ z.val)
  rwa [← pow_mul, Nat.mul_div_cancel' hz] at h

theorem omass_list (l : List W) (hs : ∀ G ∈ l, SimplePure ι G)
    (ht : ∀ G ∈ l, Three (Drop G)) (hn : ∀ G ∈ l, Normal G ‖(u : E)‖) :
    Recurrent (fun n ↦ (u : E)⁻¹ ^ n * (l.map fun F ↦ omass F n).sum) := by
  induction l with
  | nil =>
    exact ⟨0, by simp, by simp⟩
  | cons G l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact (omass_recurrence (hs _ (by simp)) (ht _ (by simp)) (hn _ (by simp))).add
      (ih (fun F h ↦ hs F (by simp [h])) (fun F h ↦ ht F (by simp [h]))
        (fun F h ↦ hn F (by simp [h])))

namespace OrdinaryExpansion

variable (o : OrdinaryExpansion ι D)

include o hq in
theorem congruent (hd : SimplePure ι D) (hs : Three (Drop D)) (hu : Normal D ‖(u : E)‖)
    (m k : ℕ) (hk : k ≠ 0) :
    let n := 2 ^ m * k
    ((2 : E) ^ m)⁻¹ * ((u : E)⁻¹ ^ n *
      (2 * omass D n - (o.terms.map fun F ↦ omass F n).sum)) ∈ ball := by
  let n := 2 ^ m * k
  have hn : n ≠ 0 := by unfold n; positivity
  obtain ⟨s, hs', he⟩ := closed_places (K := K) (ι := ι) hn
  have ht : (o.terms.map fun F ↦ omass F n).sum =
      -(∑ z ∈ s, (o.terms.map fun F ↦ atPlace F n z).sum) := by
    rw [← sum_exchange o.terms s (fun F z ↦ atPlace F n z), List.sum_neg, List.map_map]
    exact sum_congr fun F h ↦ he _ (o.simple _ h) (o.stable hq hd hs h)
  change ((2 : E) ^ m)⁻¹ * ((u : E)⁻¹ ^ n *
    (2 * omass D n - (o.terms.map fun F ↦ omass F n).sum)) ∈ ball
  rw [he D hd hs, ht, mul_neg, neg_sub_neg, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum]
  refine ball.sum_mem fun z h ↦ ?_
  obtain ⟨h₀, h₁, hz⟩ := hs' z h
  simp only [atPlace, sum_scale, ← psum_pool, o.regular z h₀ h₁]
  have hp := o.leg.weighted hq z h₀ h₁ hn hz (dvd_mul_right (2 ^ m) k)
  convert ball.mul_mem hp (scaled_atPlace hu z hz) using 1
  ring

include o hq in
theorem euler (hd : SimplePure ι D) (hs : Three (Drop D)) :
    (o.terms.map fun F ↦ omass F 0).sum = 2 * omass D 0 := by
  obtain ⟨v, hv⟩ := exists_normal hd.simple
  have hf := omass_recurrence hd hs hv
  have hg := omass_list o.terms o.simple (fun _ ↦ o.stable hq hd hs)
    (fun _ ↦ o.normal hq (norm_nonneg _) hv)
  have hz := ((hf.add hf).sub hg).eq_zero fun m k hk ↦ by
    rw [← mul_add, ← mul_sub, ← two_mul]
    exact o.congruent hq hd hs hv m k hk
  rw [pow_zero, one_mul, one_mul, ← two_mul, sub_eq_zero] at hz
  exact hz.symm

end OrdinaryExpansion

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
