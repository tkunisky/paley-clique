/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeRealSeed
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
The opposite root on a three-point column and its two nonreal images.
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

variable {x : Vertex K ι} {a c d : K}

include hq in
theorem opposite_seed (h : x.Seed a c d) (ha : a ≠ c) (hd : a ≠ d) (hc : c ≠ d) :
    ∃ u : E, u ≠ 0 ∧ conj (ι u) = ι u ∧ opp x a = {u} := by
  classical
  obtain ⟨D, hD⟩ := exists_blank (K := K) ι
  have hp := (hD.cut hq d).cons (a := c) (by simp [hc])
  have he : values (twistAt a x.rep) = values (twistAt c (twistAt d D)) := by
    refine ((x.pure.atRoot a).same hp.pure ?_).1
    refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine ⟨{algebraMap K (L n) a}, by simp, fun t ht ↦ ?_⟩
    have ht' : t ≠ algebraMap K (L n) a := by simpa using ht
    rw [values_twistAt a x.rep hn.ne' ht', h.val n hn.ne', hp.val n hn.ne']
    simp only [characterProduct, List.map_cons, List.prod_cons, ← mul_assoc, ← sq,
      chi_sq (sub_ne_zero.mpr ht'), one_mul, sub_self]
  let u := chi E (a - c) * chi E (a - d)
  have hu : u ≠ 0 := by
    have h₂ : u ^ 2 = 1 := by
      unfold u
      rw [mul_pow, chi_sq (sub_ne_zero.mpr ha), chi_sq (sub_ne_zero.mpr hd),
        one_mul]
    exact fun e ↦ by simp [e] at h₂
  refine ⟨u, hu, by simp [u, chi], ?_⟩
  rw [opp, oppositeRoots, roots_congr he]
  apply roots_single _ hu
  intro n hn
  change tr ((twistAt c (twistAt d D)).directImage.stalk _) n = _
  rw [← rational, hp.val n hn]
  simp only [characterProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, ← map_sub, chi_base hn Fact.out, u, mul_pow]

include hq in
theorem lower_nonreal (hp : ringChar K % 4 = 1) (ha : a ≠ 0) {u : E}
    (hu : u ≠ 0) (hr : conj (ι u) = ι u) {v : E}
    (hv : v ∈ Cube.localRoots hq ι a {u}) : conj (ι v) ≠ ι v := by
  classical
  obtain ⟨w, hw, ht⟩ := Multiset.mem_bind.mp hv
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ht
  rw [Multiset.mem_singleton.mp hz]
  have hn : chi E a ≠ 0 := fun e ↦ by have h := chi_sq (R := E) ha; simp [e] at h
  have he : conj (ι (chi E a)) = ι (chi E a) := by simp [chi]
  have hb : conj (ι b) = ι b := by simp [map_halfTwist]
  intro h
  simp only [map_mul, he, hr, hb] at h
  have h₁ := mul_right_cancel₀ ((map_ne_zero ι).mpr hu) h
  have h₂ := mul_right_cancel₀ ((map_ne_zero ι).mpr hn) h₁
  exact Cube.pair_nonreal hq hp hw (mul_left_cancel₀ ((map_ne_zero ι).mpr (Units.ne_zero _)) h₂)

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
