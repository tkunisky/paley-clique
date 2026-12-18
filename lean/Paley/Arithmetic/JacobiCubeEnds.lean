/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceSigned
public import Paley.Arithmetic.JacobiCubeBoundary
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
# The contribution of zero and infinity to the cubic action

The first correction retains every root.
The next two keep lower weights at the first and second thresholds.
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

def cubeExtraRoots (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) (s : Multiset E) :=
  s.map (((halfTwist K 2 ι : E) ^ 3) * ·) +
  (lower ι s).map ((halfTwist K 2 ι : E) * ·) +
  lower ι ((lower ι s).map ((halfTwist K 2 ι : E)⁻¹ * ·))

def cubeEnds (ι : E →+* ℂ) (D : W) (n : ℕ) :=
  psum (cubeExtraRoots K ι (rootsOf (stalkAt D 0))) n +
  psum (cubeExtraRoots K ι (rootsOf (atInfinity D))) n

def signedCube (ι : E →+* ℂ) (D : W) (n : ℕ) (x : L n) :=
  cubeAct ((halfTwist K 2 ι : E) ^ n) (values D n) x - cubeEnds ι D n

omit [Fact (ringChar K ≠ 2)] in
theorem cubeExtra_trace {X Z : FrobeniusModule.{1} E} {u : E} (hu : ‖ι u‖ = 1)
    (he : ∀ n, b ^ n * u ^ n * tr Z n = low ι X n) (n : ℕ) :
    psum (cubeExtraRoots K ι (rootsOf X)) n =
      (b ^ n) ^ 3 * tr X n + (b ^ n) ^ 2 * u ^ n * tr Z n + u ^ n * low ι Z n := by
  have h0 : u ≠ 0 := by intro h; simp [h] at hu
  have hr : (lower ι (rootsOf X)).map (b⁻¹ * ·) = (rootsOf Z).map (u * ·) := by
    apply psum_ext
      (scaled_ne_zero (inv_ne_zero (Units.ne_zero _)) (fun h ↦
        roots_nonzero _ (Multiset.mem_filter.mp h).1)) (scaled_ne_zero h0 (roots_nonzero _))
    intro m _
    rw [psum_mul, psum_mul, psum_roots]
    change b⁻¹ ^ m * low ι X m = _
    rw [← he m,
      inv_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Units.ne_zero _)),
      one_mul]
  have hl : lower ι ((rootsOf Z).map (u * ·)) = (lower ι (rootsOf Z)).map (u * ·) := by
    simp only [lower, Multiset.filter_map, Function.comp_def, map_mul, norm_mul, hu, one_mul]
  rw [cubeExtraRoots, hr, hl, psum_add, psum_add, psum_mul, psum_mul, psum_mul,
    psum_roots, pow_right_comm]
  change _ + b ^ n * low ι X n + u ^ n * low ι Z n = _
  rw [← he n]
  ring

structure Triple (ι : E →+* ℂ) (D : W) (t : K) (G P R : W) : Prop where
  first : Double ι D t G P
  last : Pair ι (twistAt 0 P) R

theorem Protected.triple {t : K} (h : Protected (twistAt t D))
    (hq : q % 4 = 1) (hd : SimplePure ι D) :
    ∃ G P R, Triple ι D t G P R := by
  obtain ⟨G,P,h₁⟩ := h.double hq hd
  obtain ⟨R,h₂⟩ := h₁.outside.keep.mask.pair hq (h₁.outside.right.atRoot 0)
  exact ⟨G,P,R,h₁,h₂⟩

namespace Triple

variable {G R : LisseOnDenseOpen K 2} {t : K} (h : Triple ι D t G P R)
include h

theorem boundary (ht : t ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    cubeRaw (b ^ n) (values D n) ((A n) t) =
      tr (stalkAt R t) n + b ^ n * tr (atInfinity (twistAt 0 P).kummerTwist) n +
      (b ^ n) ^ 2 * tr (atInfinity (twistAt 0 G).kummerTwist) n +
      (b ^ n) ^ 3 * tr (atInfinity (twistAt t D).kummerTwist) n +
      b ^ n * chi E ((A n) t) * tr (stalkAt (twistAt 0 P) 0) n +
      (b ^ n) ^ 2 * chi E ((A n) t) * tr (stalkAt (twistAt 0 G) 0) n +
      (b ^ n) ^ 3 * tr (stalkAt D 0) n +
      (b ^ n) ^ 3 * cubeSum E (1 : L n) * chi E ((A n) t) * tr (stalkAt (twistAt t D) t) n := by
  have hu := map_ne_zero_of_mem_nonZeroDivisors _ (A n).injective
    (mem_nonZeroDivisors_iff_ne_zero.mpr ht)
  have h₁ := h.first.inside.forward n hn
  have h₂ := h.first.outside.forward n hn
  have h₃ := congrFun (h.last.forward n hn) ((A n) t)
  rw [Pi.add_apply] at h₃
  rw [← canonical_mask D t hn] at h₁
  rw [← canonical_mask G 0 hn, map_zero] at h₂
  rw [← canonical_mask P 0 hn, map_zero] at h₃
  have he := cube_boundary (extension_card h.last.mod4 hn) hu _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃
  rw [rational R, rational (twistAt t D), ← map_zero (A n), rational (twistAt 0 G),
    rational (twistAt 0 P), rational D] at he
  exact he

theorem low_at (hd : SimplePure ι D) (ht : t ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    low ι (stalkAt R t) n = b ^ n * tr (stalkAt D t) n := by
  classical
  have he := (h.first.outside.flip.finite t).low_trace n
  rw [other_low ht, sub_zero, (h.first.inside.finite t).low_trace] at he
  have hD : tr (stalkAt (twistAt t (twistAt t D)) t) n = tr (stalkAt D t) n := by
    rw [← rational, ← rational D, (hd.double t).1]
  rw [hD] at he
  rw [(h.last.finite t).low_trace, h.first.outside.right.mask_swap ht hn, sub_zero,
    mul_left_comm, ← he, ← mul_assoc, ← sq, pow_right_comm, chi_sq ht, one_pow, one_mul]

variable [DecidableEq K]

theorem formula (hd : SimplePure ι D) (ht : t ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    signedCube ι D n ((A n) t) = b ^ n * tr (middle (twistAt t (twistAt 0 P))) n +
      (b ^ n) ^ 3 * cubeSum E (1 : L n) * chi E t ^ n * tr (stalkAt (twistAt t D) t) n := by
  have hi (m : ℕ) : b ^ m * (1 : E) ^ m * tr (atInfinity G) m = low ι (atInfinity D) m := by
    have e := h.first.inside.flip.infinity.low_trace m
    rw [hd.twice_low] at e
    rw [one_pow, mul_one, e]
  have hj := h.first.outside.flip.infinity.low_trace n
  rw [h.first.inside.right.twice_low] at hj
  have hz := (h.first.outside.flip.finite 0).low_trace n
  have low := h.low_at hd ht hn
  rw [(h.last.finite t).low_trace] at low
  rw [signedCube, cubeAct, h.boundary ht hn, rational D, chi_base hn Fact.out, cubeEnds,
    cubeExtra_trace (sign_norm ht ι) (h.first.at_zero ht),
    cubeExtra_trace (by simp) hi, one_pow, mul_one, one_mul, hj, hz,
    hd.twice_infty, h.first.inside.right.twice_infty, h.first.outside.right.twice_infty,
    (h.last.finite t).eqn n hn]
  linear_combination low

end Triple

end

end Paley.Arithmetic.MellinByConference.Curve
