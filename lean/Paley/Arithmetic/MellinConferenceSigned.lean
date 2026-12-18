/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceLocal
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
The signed convolution at a rational point, with all boundary terms.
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

/-- The correction from a single stalk. -/
def extra (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) (X : FrobeniusModule.{1} E)
    (n : ℕ) : E :=
  low ι X n + ((halfTwist K 2 ι : E) ^ n) ^ 2 * tr X n

/-- The term constant on the punctured line. -/
def ends (ι : E →+* ℂ) (D : W) (n : ℕ) : E :=
  extra K ι (stalkAt D 0) n + extra K ι (atInfinity D) n

/-- Signed convolution with both endpoint contributions removed. -/
def signed (ι : E →+* ℂ) (D : W) (n : ℕ) (x : L n) : E :=
  C ((halfTwist K 2 ι : E) ^ n) (values D n) x - ends ι D n

/-- Two auxiliary applications of the conference transform. -/
structure Double (ι : E →+* ℂ) (D : W) (t : K) (G P : W) : Prop where
  inside : Pair ι (twistAt t D) G
  outside : Pair ι (twistAt 0 G) P

theorem Protected.double {t : K} (h : Protected (twistAt t D))
    (hq : q % 4 = 1) (hd : SimplePure ι D) :
    ∃ G P, Double ι D t G P := by
  obtain ⟨G, hg⟩ := h.pair hq (hd.atRoot t)
  obtain ⟨P, hp⟩ := hg.keep.mask.pair hq (hg.right.atRoot 0)
  exact ⟨G, P, hg, hp⟩

namespace Double

variable {G : LisseOnDenseOpen K 2} {t : K} (h : Double ι D t G P)
include h

theorem boundary (ht : t ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    C (b ^ n) (values D n) ((A n) t) =
      tr (stalkAt P t) n + b ^ n * tr (atInfinity (twistAt 0 G).kummerTwist) n +
      (b ^ n) ^ 2 * tr (atInfinity (twistAt t D).kummerTwist) n +
      b ^ n * chi E ((A n) t) * tr (stalkAt (twistAt 0 G) 0) n +
      (b ^ n) ^ 2 * tr (stalkAt D 0) n +
      (b ^ n) ^ 2 * chi E ((A n) t) * tr (stalkAt (twistAt t D) t) n := by
  have hu := map_ne_zero_of_mem_nonZeroDivisors _ (A n).injective
    (mem_nonZeroDivisors_iff_ne_zero.mpr ht)
  have h₁ := h.inside.forward n hn
  have h₂ := congrFun (h.outside.forward n hn) ((A n) t)
  rw [Pi.add_apply] at h₂
  rw [← canonical_mask D t hn] at h₁
  rw [← canonical_mask G 0 hn, map_zero] at h₂
  have he := C_boundary (extension_card h.inside.mod4 hn) hu _ _ _ _ _ _ _ _ h₁ h₂
  rw [rational P, rational (twistAt t D), ← map_zero (A n), rational (twistAt 0 G),
    rational D] at he
  exact he

variable [DecidableEq K]

theorem at_zero (ht : t ≠ 0) (n : ℕ) :
    b ^ n * chi E t ^ n * tr (stalkAt (twistAt 0 G) 0) n = low ι (stalkAt D 0) n := by
  have he := (h.inside.flip.finite 0).low_trace n
  rw [other_low (Ne.symm ht), zero_sub, chi_neg h.inside.mod4] at he
  rw [mul_comm _ (chi E t ^ n), mul_assoc, ← he, ← mul_assoc, ← sq, pow_right_comm,
    chi_sq ht, one_pow, one_mul]

theorem at_point (ht : t ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    low ι (stalkAt P t) n = chi E t ^ n * low ι (stalkAt (twistAt t D) t) n := by
  rw [(h.outside.finite t).low_trace, h.inside.right.mask_swap ht hn, sub_zero,
    (h.inside.flip.finite t).low_trace, mul_left_comm]

theorem formula (hd : SimplePure ι D) (ht : t ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    signed ι D n ((A n) t) = tr (stalkAt P t) n +
      (b ^ n) ^ 2 * chi E t ^ n * tr (stalkAt (twistAt t D) t) n := by
  have hi := h.inside.flip.infinity.low_trace n
  rw [hd.twice_low] at hi
  rw [signed, h.boundary ht hn, h.inside.right.twice_infty, hd.twice_infty, ← hi,
    chi_base hn Fact.out, h.at_zero ht, ends, extra, extra]
  ring

theorem split_value (hd : SimplePure ι D) (ht : t ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    signed ι D n ((A n) t) = b ^ n * tr (middle (twistAt t (twistAt 0 G))) n +
      chi E t ^ n * extra K ι (stalkAt (twistAt t D) t) n := by
  rw [h.formula hd ht hn, extra, mul_add (chi E t ^ n), ← h.at_point ht hn,
    (h.outside.finite t).low_trace, (h.outside.finite t).eqn n hn]
  ring

end Double

end

end Paley.Arithmetic.MellinByConference.Curve
