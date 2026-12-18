/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareCounts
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
The adjusted index is three times the negative Euler characteristic on the torus.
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

include hq in
theorem expansion_one (D : W) (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) :
    expansion hq ι D (1 : (L 1)ˣ) n = adjusted ι D n 1 := by
  have hx (r : ℕ) : locus (1 : (L r)) = linePoint (1 : K) := by
    rw [← map_one (algebraMap K (L r)), locus_base]
  have hf := expansion_eq hq ι D one_ne_zero hn (1 : (L 1)ˣ) (1 : (L(1*n))ˣ)
    (by rw [Units.val_one, Units.val_one, hx, hx])
  exact hf.trans (congrArg (fun r ↦ adjusted ι D r 1) (one_mul n))

theorem projection (hd : SimplePure ι D) (hm : Marked D) (hu : Normal D ‖(u : E)‖) :
    Projected (fun n ↦ (u : E)⁻¹ ^ n * (b ^ n * Curve.mass D 0 n)) (Curve.mass D 0 0) := by
  let v := u * (halfTwist K 2 ι)⁻¹
  have hv : Normal D ‖(v : E)‖ := by
    simp only [v, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv,
      norm_half, inv_one, mul_one]
    exact hu
  obtain ⟨a, -, -, -, -, ha, -⟩ := hm.protected
  have h := Projected.recurrent (ha.mass_recurrent hd.simple (u := v) hv 0)
  simpa only [v, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv, mul_pow,
    mul_assoc, pow_zero, one_mul] using h

theorem mass_formula {t : K} (hd : SimplePure ι D) (hr : Drop D t) {n : ℕ} (hn : n ≠ 0) :
    Curve.mass D 0 n = -∑ x : (L n)ˣ, values D n x.val := by
  have h := hr.sum hd.simple hn
  rw [sum_split, ← map_zero (algebraMap K (L n)), rational] at h
  unfold Curve.mass
  linear_combination h

theorem combine (a c f w r : E) (z : E) (hz : z = -w)
    (h : r * (a * (f + 3 * c * w)) ∈ ball) : r * (a * f - 3 * (a * (c * z))) ∈ ball := by
  rw [hz]
  refine Eq.mpr (congrArg (fun x : E ↦ x ∈ ball) ?_) h
  ring

theorem index_congruent (hd : SimplePure ι D) (hm : Marked D) (hu : Normal D ‖(u : E)‖)
    (x : K) (hx : x ≠ 0) {m k n : ℕ} (hk : k ≠ 0) (hn : n = 2 ^ (m + 1) * k) :
    ((2 : E) ^ (m + 1))⁻¹ * ((u : E)⁻¹ ^ n * adjusted ι D n (algebraMap K (L n) x) -
      3 * ((u : E)⁻¹ ^ n * (b ^ n * Curve.mass D 0 n))) ∈ ball := by
  have hn' : n ≠ 0 := by rw [hn]; positivity
  obtain ⟨a, -, -, -, -, ha, -⟩ := hm.protected
  have hw := raw_congruent (u := u) (D := D) ι hu.line m k n hk hn x hx
  exact combine ((u : E)⁻¹ ^ n) (b ^ n) (adjusted ι D n (algebraMap K (L n) x))
    (∑ y : (L n)ˣ, values D n y.val) _ (Curve.mass D 0 n) (mass_formula hd ha hn') hw

include hq in
theorem index_one (hd : SimplePure ι D) (hm : Marked D) (hu : Normal D ‖(u : E)‖) :
    index hq ‖(u : E)‖ ι D (place (1 : (L 1)ˣ)) =
      3 * ((middleRank D + infRank D + lineRank D 0 : ℕ) : ℤ) := by
  have hp := projected_expansion hq ι D one_ne_zero u (1 : (L 1)ˣ)
  simp only [pow_one] at hp
  have hs := (projection hd hm hu).scale 3
  have he := (hp.sub hs).zero fun m k hk ↦ by
    have hn : 2 ^ (m + 1) * k ≠ 0 := by positivity
    rw [expansion_one hq D ι hn]
    simpa only [map_one] using index_congruent hd hm hu 1 one_ne_zero hk (m := m) rfl
  rw [sub_eq_zero, Curve.mass_zero] at he
  apply Int.cast_injective (α := E)
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  exact he

theorem count_extra {s : Multiset E} {r : ℝ} (hs : ∀ x ∈ s, ‖x‖ = r) :
    ∀ x ∈ cubeExtraRoots K ι s, ‖x‖ = r := by
  intro x hx
  simp only [cubeExtraRoots, Multiset.mem_add] at hx
  rcases hx with (h | h) | h
  · obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp h
    rw [norm_mul, norm_pow, norm_half, one_pow, one_mul, hs _ ht]
  · obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp h
    rw [norm_mul, norm_half, one_mul, hs _ (Multiset.mem_filter.mp ht).1]
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_filter.mp h).1
  rw [norm_mul, norm_inv, norm_half, inv_one, one_mul, hs _ (Multiset.mem_filter.mp ht).1]

theorem count_ends {r : ℝ} (hd : Normal D r) :
    countHigh r (endRoots ι D) = (endRoots ι D).card := by
  apply countHigh_all
  intro x hx
  apply le_of_eq
  symm
  exact (Multiset.mem_add.mp hx).elim
    (count_extra (fun _ h ↦ hd.stalk 0 _ (NecklaceTwistedOrigin.eigen h)) x)
    (count_extra (fun _ h ↦ hd.infinity _ (NecklaceTwistedOrigin.eigen h)) x)

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
