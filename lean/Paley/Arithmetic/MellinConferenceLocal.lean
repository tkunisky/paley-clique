/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceRank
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
import Mathlib.Tactic

/-!
The two directions of the local laws for the conference operation.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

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

local notation "q" => Fintype.card K
variable {ι : E →+* ℂ}
open Filter Topology

open QuadraticGauss TameCurveBound

variable {D P : LisseOnDenseOpen K 2}

local notation "A" n:max => algebraMap K (galoisExtension K n)
local notation "b" => (halfTwist K 2 ι : E)

theorem roots_scale {X Z : FrobeniusModule.{1} E} {a : E} (ha : a ≠ 0)
    (he : ∀ n, n ≠ 0 → tr X n = a ^ n * tr Z n) :
    rootsOf X = (rootsOf Z).map (a * ·) := by
  apply psum_ext (roots_nonzero X) (scaled_ne_zero ha (roots_nonzero Z))
  intro n hn
  rw [psum_roots, psum_mul, psum_roots, he n hn]

theorem low_scale {X Z : FrobeniusModule.{1} E} {a : E} (ha : ‖ι a‖ = 1)
    (he : ∀ n, n ≠ 0 → tr X n = a ^ n * tr Z n) (n : ℕ) :
    low ι X n = a ^ n * low ι Z n := by
  have h : a ≠ 0 := by intro h; simp [h] at ha
  rw [low, roots_scale h he, lower, Multiset.filter_map]
  simp only [Function.comp_def, map_mul, norm_mul, ha, one_mul, psum_mul]
  rfl

theorem low_ext {X Z : FrobeniusModule.{1} E} (he : ∀ n, n ≠ 0 → tr X n = tr Z n) :
    low ι X = low ι Z := by
  funext n
  simpa only [one_pow, one_mul] using low_scale (ι := ι) (X := X) (Z := Z)
    (a := 1) (by simp) (fun i hi ↦ by rw [he i hi, one_pow, one_mul]) n

theorem SimplePure.twice_infty {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
    {D : LisseOnDenseOpen K 2} (h : SimplePure ι D) (t : K) (n : ℕ) :
    tr (atInfinity (twistAt t D).kummerTwist) n = tr (atInfinity D) n := by
  rw [← (h.atRoot t).infinity t, (h.double t).2]

theorem SimplePure.twice_low {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
    {D : LisseOnDenseOpen K 2} (h : SimplePure ι D) (t : K) :
    low ι (atInfinity (twistAt t D).kummerTwist) = low ι (atInfinity D) :=
  low_ext fun n _ ↦ h.twice_infty t n

theorem canonical_mask {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
    (D : LisseOnDenseOpen K 2) (t : K) {n : ℕ} (hn : n ≠ 0) :
    mask (algebraMap K (galoisExtension K n) t) (values D n)
      (values (twistAt t D) n (algebraMap K (galoisExtension K n) t)) =
        values (twistAt t D) n := by
  funext x
  by_cases hx : x = algebraMap K (galoisExtension K n) t
  · rw [hx, mask_self]
  rw [values_twistAt t D hn hx, mask, spike, ite_eq_right hx, add_zero]

theorem Drop.twist {x : K} (h : Drop D x) (hx : x ≠ 0) : Drop D.kummerTwist x := by
  rw [Drop, rk_twist, lineRank_twist hx]
  exact h

theorem Protected.mask (h : Protected D) : Protected (twistAt 0 D) := by
  obtain ⟨x, y, hx, hy, hxy, dx, dy⟩ := h
  exact ⟨x, y, hx, hy, hxy, dx.mask hx, dy.mask hy⟩

theorem Protected.twist (h : Protected D) : Protected D.kummerTwist := by
  obtain ⟨x, y, hx, hy, hxy, dx, dy⟩ := h
  exact ⟨x, y, hx, hy, hxy, dx.twist hx, dy.twist hy⟩

theorem Protected.exists (h : Protected D) : ∃ x, Drop D x := by
  obtain ⟨x, _, _, _, _, hx, _⟩ := h
  exact ⟨x, hx⟩

/-- One application of the arithmetic conference transform. -/
structure Pair (ι : E →+* ℂ) (D P : W) : Prop where
  mod4 : q % 4 = 1
  left : SimplePure ι D
  right : SimplePure ι P
  points : Protected D
  forward : Exact ι D P
  reverse : Exact ι P D

theorem Protected.pair (h : Protected D) (hq : q % 4 = 1) (hd : SimplePure ι D) :
    ∃ P, Pair ι D P := by
  obtain ⟨P, hp, _, hf, hr⟩ := h.exact_pair hq hd
  exact ⟨P, hq, hd, hp, h, hf, hr⟩

namespace Pair

variable (h : Pair ι D P)
include h

theorem drops {x : K} (hx : Drop D x) : Drop P x :=
  h.forward.drop h.reverse h.mod4 h.left.simple h.right.simple hx

theorem keep : Protected P := by
  obtain ⟨x, y, hx, hy, hxy, dx, dy⟩ := h.points
  exact ⟨x, y, hx, hy, hxy, h.drops dx, h.drops dy⟩

theorem flip : Pair ι P D := ⟨h.mod4, h.right, h.left, h.keep, h.reverse, h.forward⟩

theorem rank : rk P + infRank D.kummerTwist = rk D + infRank P.kummerTwist :=
  h.forward.rank h.reverse h.mod4 h.left.simple h.right.simple

theorem finite (t : K) :
    LocalLaw K ι (stalkAt P t) (middle (twistAt t D)) (stalkAt (twistAt t D) t) :=
  h.forward.at_finite h.mod4 h.left h.points.two t

theorem infinity : LocalLaw K ι (atInfinity P.kummerTwist) (middle D) (atInfinity D) :=
  h.forward.at_infty h.reverse h.mod4 h.left h.points.exists.choose_spec

end Pair

section Sign

variable [DecidableEq K]

omit [Fact (ringChar K ≠ 2)] in
theorem sign_norm {a : K} (ha : a ≠ 0) (ι : E →+* ℂ) :
    ‖ι (chi E a)‖ = 1 := by
  have he := congrArg (fun x ↦ ‖ι x‖) (chi_sq (R := E) ha)
  simp only [map_pow, norm_pow, map_one, norm_one] at he
  nlinarith [norm_nonneg (ι (chi E a))]

theorem other_trace {a t : K} (ht : t ≠ a) (D : W) {n : ℕ} (hn : n ≠ 0) :
    tr (stalkAt (twistAt a D) t) n = chi E (t - a) ^ n * tr (stalkAt D t) n := by
  change tr ((twistAt a D).directImage.stalk _) _ =
    _ * tr (D.directImage.stalk _) _
  rw [← rational, ← rational, values_twistAt a D hn ((A n).injective.ne ht),
    ← map_sub, chi_base hn Fact.out]

theorem other_low {a t : K} (ht : t ≠ a) (D : W) (n : ℕ) :
    low ι (stalkAt (twistAt a D) t) n = chi E (t - a) ^ n * low ι (stalkAt D t) n :=
  low_scale (sign_norm (sub_ne_zero.mpr ht) ι) (fun _ hn ↦ other_trace ht D hn) n

theorem SimplePure.mask_swap (h : SimplePure ι D) {a t : K} (ht : t ≠ a)
    {n : ℕ} (hn : n ≠ 0) :
    tr (stalkAt (twistAt t (twistAt a D)) t) n =
      chi E (t - a) ^ n * tr (stalkAt (twistAt t D) t) n := by
  rw [← other_trace ht _ hn]
  exact (rational _ _ _).symm.trans (by rw [(h.commute t a).1, rational])

end Sign

end

end Paley.Arithmetic.MellinByConference.Curve
