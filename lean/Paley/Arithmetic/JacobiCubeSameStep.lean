/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeFlatTrace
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
A cubic image recovers the profile and rank of its input.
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

variable {x y : Vertex K ι}

theorem cum_neg (x : V) : ∃ R : ℕ, ∀ z : ℤ, z < -R → x.cumulative z = 0 := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 x.finite_first
  refine ⟨R, ?_⟩
  rintro (n | n) h
  · change (n : ℤ) < -R at h
    omega
  change -((n : ℤ) + 1) < -R at h
  exact hR n (by omega)

theorem mass_inj (h : step hq x = step hq y) : x.mass = y.mass := by
  have he := mass_step hq x
  rw [h, mass_step] at he
  omega

theorem cum_inj (h : step hq x = step hq y) (z : ℤ) : x.cumulative z = y.cumulative z := by
  obtain ⟨m, hm⟩ := cum_neg x
  obtain ⟨n, hn⟩ := cum_neg y
  suffices he : ∀ k : ℕ, ∀ t : ℤ, t < k - m - n → x.cumulative t = y.cumulative t from
    he (z + m + n + 1).toNat z (by omega)
  intro k
  induction k with
  | zero =>
    intro t ht
    rw [hm t (by omega), hn t (by omega)]
  | succ k ih =>
    intro t ht
    have e := cum_step hq x (t - 3)
    rw [h, cum_step, sub_add_cancel, ih _ (by omega)] at e
    exact add_left_cancel e.symm

theorem p_cum (x : V) : x.p = x.cumulative 0 - x.cumulative (-1) := by
  change x.p = x.mass - x.last 0 - x.first 0
  rw [last_zero, first_zero, mass]
  ring

theorem size_inj (h : step hq x = step hq y) : x.size = y.size := by
  have e := size_step hq x
  rw [h, size_step] at e
  simp only [p_cum, cum_j, cum_ji, cum_inj hq h] at e
  omega

theorem sums_inj (h : step hq x = step hq y) :
    middleRank x.rep + infRank x.rep = middleRank y.rep + infRank y.rep := by
  have hz := cum_inj hq h (-1)
  change x.first 0 = y.first 0 at hz
  rw [first_zero, first_zero] at hz
  have hm := mass_inj hq h
  rw [mass, mass, hz, p, i, p, i] at hm
  omega

theorem opp_card_inj (h : step hq x = step hq y) {t : K} (ht : t ≠ 0) :
    lineRank (twistAt t x.rep) t = lineRank (twistAt t y.rep) t := by
  have he := lower_step hq x ht
  rw [h, lower_step _ _ ht] at he
  have hc := congrArg Multiset.card he
  simp only [Cube.local_card, opp, opposite_card] at hc
  omega

theorem opp_value_inj (hp : ringChar K % 4 = 1) (h : step hq x = step hq y) {t : K} (ht : t ≠ 0) :
    values (twistAt t x.rep) 1 (algebraMap K (L 1) t) =
      values (twistAt t y.rep) 1 (algebraMap K (L 1) t) := by
  have he := lower_step hq x ht
  rw [h, lower_step _ _ ht] at he
  classical
  have hv := congrArg (fun s ↦ psum s 1) he.symm
  have hc : cubeSum E (1 : L 1) ≠ 0 := by
    rw [← Cube.integer_cast]
    exact_mod_cast (show Cube.integerSum (L 1) ≠ 0 by
      simpa using Cube.integer_not_multiple (L 1) (extension_card hq one_ne_zero)
        (by rw [← Algebra.ringChar_eq K]; exact hp) 0)
  have hu : chi E t ≠ 0 := fun e ↦ by have := chi_sq (R := E) ht; simp [e] at this
  simp only [Cube.local_trace hq ι _ _ one_ne_zero, opp, oppositeRoots, psum_roots,
    pow_one] at hv
  rw [rational, rational]
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (Units.ne_zero _)) hc) hu) hv

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
