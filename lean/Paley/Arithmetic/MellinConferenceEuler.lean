/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceCongruence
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
import Mathlib.Tactic

/-!
The punctured Euler characteristic and the local rank change

Remove the chosen point and infinity. The quadratic twist leaves the
Euler characteristic of this restriction unchanged. Read it from the
parabolic cohomology and the two removed stalks.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

local notation "E" => PadicAlgCl 2
attribute [local instance] extensionFintype extensionDecidableEq

section Puncture
variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]

local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

open Filter Topology

open QuadraticGauss TameCurveBound

local notation "A" n:max => algebraMap K (galoisExtension K n)

local notation "G" => gmScheme K

omit [Finite K] [Fact (ringChar K ≠ 2)] in
def torusIn (K : Type) [Field K] : gmScheme K ⟶ affineLine K := (gmOpen K).ι

instance : (torusIn K).IsOver pt := by unfold torusIn; infer_instance
instance : IsOpenImmersion (torusIn K) := by unfold torusIn; infer_instance

/-- The restriction to the punctured line with coordinate x - a. -/
def puncture (D : W) (a : K) : WeilSheaf K 2 G :=
  (upperStar (torusIn K)).obj (shift a D).directImage

theorem puncture_trace (D : W) (a : K) (n : ℕ) (x : (L n)ˣ) :
    (puncture D a).traceFunction n (gmPoint K n x) =
      values D n (x.val + (A n) a) := by
  have he : (AffineSpace.fieldPointsEquiv K (L n)).symm x.val =
      (torusIn K).mapFieldPoints _ (gmPoint K n x) := gm_line_point n x
  rw [puncture, traceFunction_upperStar, ← values_shift, values, affineLineTraceFunction, he]

theorem puncture_parity (D : W) (a : K) (n : ℕ) (hn : n ≠ 0)
    (x : (G ↘ pt).fieldPoints (L n)) (y : (G).finitePoints)
    (hy : x.val.base (IsLocalRing.closedPoint _) = y.val)
    (he : Even (n / (G ↘ pt).degreeOver y.val)) :
    (puncture (twistAt a D) a).traceFunction n x = (puncture D a).traceFunction n x := by
  have hc := NecklaceSealing.kummer_even (𝟙 G) x y hy he
  have hi : Scheme.Hom.mapFieldPoints (𝟙 G) (L n) x = x := Subtype.ext (Category.comp_id _)
  rw [traceFunction_quadraticKummerPullback _ _ hn, hi] at hc
  let t := gmPointsEquiv K (L n) x
  have hx : gmPoint K n t = x := (gmPointsEquiv K (L n)).symm_apply_apply x
  rw [← hx, puncture_trace, puncture_trace, values_twistAt _ _ hn (by simp),
    add_sub_cancel_right]
  exact (congrArg (· * values D n (t.val + (A n) a)) hc).trans (one_mul _)

theorem Normal.puncture {D : W} {r : ℝ} (h : Normal D r) (hr : 0 ≤ r)
    (hd : D.sheaf.IsIrreducibleLisse) (a : K) : Slope (puncture D a) r := by
  have hs := normal_of_lisse (D := shift a D) hr hd h.lisse
  rw [Curve.puncture]
  exact hs.line.pull (torusIn K)

end Puncture

section Arithmetic
variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
variable {D P : LisseOnDenseOpen K 2}
local notation "W" => LisseOnDenseOpen K 2
local notation "Y" => affineLine K
local notation "L" n:max => galoisExtension K n
local notation "pt" => Spec (CommRingCat.of K)
local notation "A" n:max => algebraMap K (galoisExtension K n)
local notation "q" => Fintype.card K
variable {ι : E →+* ℂ}
open QuadraticGauss TameCurveBound

theorem puncture_sum (D : W) (a : K) {n : ℕ} (hn : n ≠ 0) :
    altTrace (puncture D a) n + tr (stalkAt D a) n = ∑ x, values D n x := by
  let e := gmPointsEquiv K (L n)
  let := Fintype.ofEquiv _ e.symm
  have hp : altTrace (puncture D a) n = ∑ x : (L n)ˣ, values (shift a D) n x.val := by
    rw [altTrace_pos _ hn, finsum_eq_sum_of_fintype]
    symm
    refine Fintype.sum_equiv e.symm _ _ fun x ↦ ?_
    exact (values_shift a D n x.val).trans (puncture_trace D a n x).symm
  have ht : (∑ x, values (shift a D) n x) = ∑ x, values D n x := by
    exact Fintype.sum_equiv (Equiv.addRight ((A n) a)) _ _ (values_shift a D n)
  rw [hp, ← ht, sum_split (values (shift a D) n), add_comm, values_shift, zero_add, rational]

/-- The power sums giving minus the trace on the punctured curve. -/
def mass (D : W) (a : K) (n : ℕ) : E :=
  tr (middle D) n + tr (atInfinity D) n + tr (stalkAt D a) n

def middleRank (D : W) : ℕ := Module.finrank E (middle D).carrier

def infRank (D : W) : ℕ := Module.finrank E (atInfinity D).carrier

theorem mass_zero (D : W) (a : K) :
    mass D a 0 = ↑(middleRank D + infRank D + lineRank D a) := by
  simp only [mass, tr, pow_zero, LinearMap.trace_one, Nat.cast_add]
  rfl

theorem Drop.mass_puncture {z : K} (h : Drop D z) (hd : D.sheaf.IsIrreducibleLisse)
    (a : K) {n : ℕ} (hn : n ≠ 0) : mass D a n = -altTrace (puncture D a) n := by
  unfold mass
  linear_combination puncture_sum D a hn + h.sum hd hn

theorem Normal.stalk {r : ℝ} (h : Normal D r) (a : K) :
    Radius (stalkAt D a) r := by
  have hd := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
    ((AffineSpace.fieldPointsEquiv K (L 1)).symm ((A 1) a)))
  have hu := h.line (linePoint a)
  change (Y ↘ pt).degreeOver (linePoint a).val = 1 at hd
  rw [hd, pow_one] at hu
  exact hu

theorem Drop.mass_recurrent {z : K} (h : Drop D z) (hd : D.sheaf.IsIrreducibleLisse)
    {u : Eˣ} (hs : Normal D ‖(u : E)‖) (a : K) :
    Recurrent (fun n ↦ (u : E)⁻¹ ^ n * mass D a n) := by
  have hm := h.radius_middle hd (norm_pos_iff.mpr u.ne_zero) hs.lisse
  simp only [mass, mul_add]
  exact (hm.recurrent.add hs.infinity.recurrent).add (hs.stalk a).recurrent

/-- Masking at a rational point preserves minus the Euler characteristic off
that point and infinity. One other finite rank drop suffices. -/
theorem Drop.euler {x a : K} (h : Drop D x) (hx : x ≠ a)
    (hd : D.sheaf.IsIrreducibleLisse) :
    middleRank (twistAt a D) + infRank (twistAt a D) + lineRank (twistAt a D) a =
      middleRank D + infRank D + lineRank D a := by
  obtain ⟨u, hu⟩ := exists_normal hd
  have ht := simple_twistAt hd a
  have hb := hu.atRoot (norm_nonneg _) hd a
  have h' := h.mask hx
  have he := (h.mass_recurrent hd hu a).sub (h'.mass_recurrent ht hb a)
  have hl := trace_congruent (hb.puncture (norm_nonneg _) ht a)
    (hu.puncture (norm_nonneg _) hd a) (puncture_parity D a)
  have hz := he.eq_zero fun m k hk ↦ by
    have hn : 2 ^ m * k ≠ 0 := by positivity
    rw [h.mass_puncture hd _ hn, h'.mass_puncture ht _ hn, ← mul_sub, neg_sub_neg]
    exact hl m k hk
  simp only [pow_zero, one_mul, mass_zero, sub_eq_zero, Nat.cast_inj] at hz
  exact hz.symm

theorem infRank_eq (hd : SimplePure ι D) (a : K) :
    infRank (twistAt a D) = infRank D.kummerTwist := by
  have h := hd.infinity a 0
  simp only [tr, pow_zero, LinearMap.trace_one, Nat.cast_inj] at h
  exact h

/-- Change of rank is the same at every finite rational point. -/
theorem Exact.rank_change (h : Exact ι D P) (h' : Exact ι P D)
    (hq : q % 4 = 1) (hd : SimplePure ι D) (ht : Two D) (a : K) :
    lineRank P a + infRank D.kummerTwist = lineRank D a + infRank P.kummerTwist := by
  obtain ⟨x, hx, hz⟩ := ht.other a
  have he := hz.euler hx hd.simple
  rw [infRank_eq hd] at he
  have hp : lineRank P a = middleRank (twistAt a D) + lineRank (twistAt a D) a :=
    (h.at_finite hq hd ht a).rank
  have hi : infRank P.kummerTwist = middleRank D + infRank D :=
    (h.at_infty h' hq hd hz).rank
  omega

end Arithmetic
end

end Paley.Arithmetic.MellinByConference.Curve
