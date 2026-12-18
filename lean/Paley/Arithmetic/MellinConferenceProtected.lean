/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceSplitting
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.WeilSheaf.ExtensionByZeroAdjunction
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import all Paley.Arithmetic.MellinConferenceFourier
import Mathlib.Tactic

/-!
Existence of exact quadratic convolution from two rank drops

The forward obstruction forces full rank everywhere, and the reverse obstruction
allows a rank drop at only one closed point. Inversion preserves nonzero finite
rank drops. This gives both correction formulas in every rank.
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
variable {ψ : AddChar K E}

local notation "A" n:max => algebraMap K (galoisExtension K n)

theorem rational (D : W) (x : K) (n : ℕ) :
    values D n ((A n) x) = tr (D.directImage.stalk (linePoint x)) n := by
  have hd := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
    ((AffineSpace.fieldPointsEquiv K (L 1)).symm ((A 1) x)))
  rw [values, affineLineTraceFunction, traceFunction_eq_trace, point_eq, hd, Nat.div_one]
  rfl

theorem rational_rank (D : W) (x : K) :
    values D 0 ((A 0) x) = (lineRank D x : E) := by
  rw [rational, tr, pow_zero, LinearMap.trace_one]
  rfl

omit [Fact (ringChar K ≠ 2)] in
theorem linePoint_injective : Function.Injective (linePoint (k₀ := K)) := by
  classical
  have hu (a c : K) : (linePoint a).val ∈ (puncturedAffineLineOpen K {c} : Set Y) ↔ a ≠ c := by
    let T := L 1
    let z := (AffineSpace.fieldPointsEquiv K T).symm (algebraMap K T a)
    change z.val (IsLocalRing.closedPoint T) ∈ puncturedAffineLineOpen K {c} ↔ _
    rw [Subsingleton.elim (IsLocalRing.closedPoint T) (default : Spec (.of T)),
      mem_puncturedAffineLineOpen_iff]
    simp [z, (algebraMap K T).injective.eq_iff]
  intro x y he
  by_contra hn
  have h := (hu x y).mpr hn
  rw [he, hu] at h
  exact h rfl

theorem lineRank_mask {a x : K} (hx : x ≠ a) (D : W) :
    lineRank (twistAt a D) x = lineRank D x := by
  classical
  have hu (n : ℕ) (hn : n ≠ 0) :
      values (twistAt a D) (2 * n) ((A (2 * n)) x) = values D (2 * n) ((A (2 * n)) x) := by
    have hm := mul_ne_zero two_ne_zero hn
    rw [values_twistAt _ _ hm ((A (2 * n)).injective.ne hx), ← map_sub,
      chi_base hm Fact.out, pow_mul, chi_sq (sub_ne_zero.mpr hx), one_pow, one_mul]
  have e := ((rational_series (twistAt a D).directImage x).dilate 2).eq_zero
    ((rational_series D.directImage x).dilate 2) hu
  change values (twistAt a D) 0 ((A 0) x) = values D 0 ((A 0) x) at e
  rw [rational_rank, rational_rank] at e
  exact Nat.cast_injective e

theorem lineRank_twist {x : K} (hx : x ≠ 0) (D : W) :
    lineRank D.kummerTwist x = lineRank D x := by
  classical
  have hu (n : ℕ) (hn : n ≠ 0) :
      values D.kummerTwist (2 * n) ((A (2 * n)) x) = values D (2 * n) ((A (2 * n)) x) := by
    have hm := mul_ne_zero two_ne_zero hn
    rw [values_twist _ hm (map_ne_zero_of_mem_nonZeroDivisors _ (A (2 * n)).injective
      (mem_nonZeroDivisors_iff_ne_zero.mpr hx)), chi_base hm Fact.out, pow_mul,
      chi_sq hx, one_pow, one_mul]
  have e := ((rational_series D.kummerTwist.directImage x).dilate 2).eq_zero
    ((rational_series D.directImage x).dilate 2) hu
  change values D.kummerTwist 0 ((A 0) x) = values D 0 ((A 0) x) at e
  rw [rational_rank, rational_rank] at e
  exact Nat.cast_injective e

theorem lineRank_invert {x : K} (hx : x ≠ 0) (D : W) :
    lineRank (invert D) x = lineRank D x⁻¹ := by
  apply Nat.cast_injective (R := E)
  rw [← rational_rank, ← rational_rank, values_inv _ _ (by simpa), map_inv₀]

theorem lineRank_swap {x : K} (hx : x ≠ 0) (D : W) :
    lineRank (swap D) x = lineRank D x⁻¹ := by
  rw [swap, lineRank_invert hx, lineRank_twist (inv_ne_zero hx)]

theorem lineRank_reflect (x : K) (D : W) :
    lineRank (reflect D) x = lineRank D (1 - x) := by
  apply Nat.cast_injective (R := E)
  rw [← rational_rank, ← rational_rank, values_reflect, map_sub, map_one]

/-- The finite points with a rank drop. -/
def Drop (D : W) (x : K) : Prop := lineRank D x < rk D

def Two (D : W) : Prop := ∃ x y : K, x ≠ y ∧ Drop D x ∧ Drop D y

def Protected (D : W) : Prop := ∃ x y : K, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ Drop D x ∧ Drop D y

theorem Drop.swap {x : K} (h : Drop D x) (hx : x ≠ 0) : Drop (swap D) x⁻¹ := by
  rw [Drop, rk_swap, lineRank_swap (inv_ne_zero hx), inv_inv]
  exact h

theorem Drop.mask {x a : K} (h : Drop D x) (hx : x ≠ a) : Drop (twistAt a D) x := by
  rw [Drop, rk_twistAt, lineRank_mask hx]
  exact h

theorem Protected.two (h : Protected D) : Two D := by
  obtain ⟨x, y, -, -, hxy, hx, hy⟩ := h
  exact ⟨x, y, hxy, hx, hy⟩

theorem Protected.swap (h : Protected D) : Protected (swap D) := by
  obtain ⟨x, y, hx, hy, hxy, dx, dy⟩ := h
  exact ⟨x⁻¹, y⁻¹, inv_ne_zero hx, inv_ne_zero hy, inv_injective.ne hxy,
    dx.swap hx, dy.swap hy⟩

theorem Drop.forward {x : K} (h : Drop D x) (hψ : ψ ≠ 1)
    (hd : D.sheaf.IsIrreducibleLisse) : ∃ P, D.IsFourierPartner ψ P := by
  rcases partner_or_point hψ hd with hv | ⟨z, hz⟩
  · exact hv
  exact False.elim (h.ne (full_of_fourier_supported D hψ hz (linePoint x)))

theorem Drop.noCoinvariants {x : K} (h : Drop D x) (hd : D.sheaf.IsIrreducibleLisse) :
    Subsingleton (D.sheaf.geometricCoinvariants D.lisse).carrier := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  obtain ⟨P, hp⟩ := h.forward hψ hd
  exact NecklaceTwistedOrigin.coinvariants hp

theorem Two.contradiction (h : Two D) (z : (Y).finitePoints)
    (he : ∀ w : (Y).finitePoints, w ≠ z →
      Module.finrank E (D.directImage.stalk w).carrier = rk D) : False := by
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  by_cases hu : linePoint x = z
  · exact hy.ne (he _ (hu ▸ linePoint_injective.ne hxy.symm))
  exact hx.ne (he _ hu)

omit [Fintype K] in
private theorem inverse_formula [Finite K] {D P : W}
    (hp : D.IsFourierPartner ψ P) {n : ℕ} (hn : n ≠ 0)
    (x : L n) :
    FiniteField.fourierTransform ψ⁻¹ (values P.kummerTwist n) x =
      values P.kummerTwist n 0 - quadGaussSum (ψ.compTrace (L n))⁻¹ *
        ∑ y, chi E (x - y) * values D n y := by
  let f := fun t : L n ↦ chi E t * FiniteField.fourierTransform ψ (values D n) t
  have h : FiniteField.fourierTransform ψ⁻¹ (values P.kummerTwist n) x =
      values P.kummerTwist n 0 - FiniteField.fourierTransform ψ⁻¹ f x := by
    have ht (t : (L n)ˣ) : values P.kummerTwist n t.val = -f t.val := by
      rw [values_twist P hn t.ne_zero]
      unfold f values
      rw [KatzMC.affineLineTraceFunction_fourierPartner hp hn, mul_neg]
    have h0 : f 0 = 0 := by simp [f]
    unfold FiniteField.fourierTransform
    rw [sum_split, sum_split (fun t ↦ f t * ψ⁻¹ (Algebra.trace K (L n) (t * x)))]
    simp only [ht, h0, zero_mul, map_zero, AddChar.map_zero_eq_one, mul_one, zero_add, neg_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [h]
  unfold f chi
  rw [fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out]
  simp only [mul_comm (values D n _)]

theorem Two.backward (h : Two D) (hq : q % 4 = 1) (hψ : ψ ≠ 1)
    (hd : D.sheaf.IsIrreducibleLisse) (hp : D.IsFourierPartner ψ P) :
    ∃ G, P.kummerTwist.IsFourierPartner ψ⁻¹ G := by
  have hi := KatzMC.isIrreducibleLisse_kummerTwist_sheaf P
    (KatzMC.isIrreducibleLisse_fourierPartner hψ hd hp)
  rcases partner_or_point (inv_ne_one.mpr hψ) hi with hv | ⟨z, hz⟩
  · exact hv
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨g, hg⟩ := gauss_data ι hq hψ
  exfalso
  apply h.contradiction z
  apply full_of_conference_supported D hq (b := fun n ↦ (halfTwist K 2 ι : E) ^ n)
    (c := fun n ↦ -((halfTwist K 2 ι : E) ^ n) * (values P.kummerTwist n 0 / g n))
    (fun _ hn ↦ half_pow_sq ι hn)
  intro n hn x hx
  have ht : FiniteField.fourierTransform ψ⁻¹ (values P.kummerTwist n) x = 0 := hz n hn x hx
  rw [inverse_formula hp hn, ← hg.eqn n hn, sub_eq_zero] at ht
  have hgn : g n ≠ 0 := by simpa using hg.ne hq hn 1
  simp only [Pi.sub_apply, H, ht, mul_div_cancel_left₀ _ hgn, sub_self]

theorem Two.conference (h : Two D) (hq : q % 4 = 1) (hd : SimplePure ι D) :
    ∃ G, SimplePure ι G ∧
      (D.sheaf.IsGeometricallyIrreducible → G.sheaf.IsGeometricallyIrreducible) ∧
      Conference ι D G := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  have h' := h
  obtain ⟨x, _, _, hx, _⟩ := h
  obtain ⟨P, hp⟩ := hx.forward hψ hd.simple
  obtain ⟨B, hb⟩ := h'.backward hq hψ hd.simple hp
  obtain ⟨G, hs, hw, hg, he⟩ := of_partners ι hq hψ hd.simple hd.pure hp hb
  exact ⟨G, ⟨hs, hw⟩, hg, he⟩

/-- Two nonzero finite rank drops suffice. The input may be arithmetic simple or
have rank one. The transform preserves geometric simplicity when it holds. -/
theorem Protected.exact_pair (h : Protected D) (hq : q % 4 = 1) (hd : SimplePure ι D) :
    ∃ G, SimplePure ι G ∧
      (D.sheaf.IsGeometricallyIrreducible → G.sheaf.IsGeometricallyIrreducible) ∧
      Exact ι D G ∧ Exact ι G D := by
  obtain ⟨G, hg, hi, he⟩ := h.two.conference hq hd
  obtain ⟨T, ht, _, ht'⟩ := h.swap.two.conference hq hd.swap
  exact ⟨G, hg, hi, he.exact_pair hq hd hg ht ht'⟩

end

end Paley.Arithmetic.MellinByConference.Curve
