/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferencePunctures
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
Rank change over every finite extension from the two conference identities.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2

open TameCurveBound

theorem Recurrent.dilate {f : ℕ → E} (h : Recurrent f) (d : ℕ) :
    Recurrent fun n ↦ f (d * n) := Series.dilate h d

theorem Radius.sequence {X : FrobeniusModule.{1} E} {u : Eˣ} (h : Radius X ‖(u : E)‖)
    {b : Eˣ} (hb : ‖(b : E)‖ = 1) (d : ℕ) :
    Recurrent fun n ↦ ((u : E) ^ d)⁻¹ ^ n * ((b : E)⁻¹ ^ (d * n) * tr X (d * n)) := by
  have hh : Radius X ‖((u * b : Eˣ) : E)‖ := by rwa [Units.val_mul, norm_mul, hb, mul_one]
  simpa only [Units.val_mul, mul_inv, mul_pow, ← mul_assoc, inv_pow,
    pow_mul (u : E)] using hh.recurrent.dilate d

theorem Slope.rational {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    {D : LisseOnDenseOpen K 2} {r : ℝ} (h : Slope D.directImage r) (a : K) :
    Radius (stalkAt D a) r := by
  have hd := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
    ((AffineSpace.fieldPointsEquiv K (galoisExtension K 1)).symm
      (algebraMap K (galoisExtension K 1) a)))
  have hu := h (linePoint a)
  change (affineLine K ↘ Spec (.of K)).degreeOver (linePoint a).val = 1 at hd
  rw [hd, pow_one] at hu
  exact hu

namespace Extension
variable {k L : Type} [Field k] [Field L] [Algebra k L] [Fintype k] [Fintype L]
  [Fact (ringChar k ≠ 2)] [Fact (ringChar L ≠ 2)]

open Limits
local notation:max "Y" k:max => affineLine k
local notation:max "W" k:max => LisseOnDenseOpen k 2
local notation:max "A" k:max n:max => galoisExtension k n

variable {D P : LisseOnDenseOpen k 2} {ι : E →+* ℂ}

local notation "d" => Module.finrank k L
local notation "b" => (halfTwist k 2 ι : E)
local notation "q" => Fintype.card k

theorem plain (h : Exact ι D P) (h' : Exact ι P D) (hq : q % 4 = 1)
    (c : Chart L D) (a : L) {n : ℕ} (hn : n ≠ 0) :
    b⁻¹ ^ (d * n) * tr (atInfinity P.kummerTwist) (d * n) + tr (stalkAt c.datum a) n =
      -altTrace (puncture c.datum a) n := by
  obtain ⟨w⟩ := levels k L hn (m := d * n) rfl
  have he : ∑ x, values c.datum n x = ∑ x, values D (d * n) x :=
    (Fintype.sum_equiv w.e.toEquiv _ _ fun x ↦ (c.values_eq w x).symm).symm
  have hp := puncture_sum c.datum a hn
  rw [he] at hp
  rw [h.infinity_sum h' hq (mul_ne_zero Module.finrank_pos.ne' hn),
    neg_mul, mul_neg, inv_pow, inv_mul_cancel_left₀ (by simp)]
  linear_combination hp

theorem masked (h : Exact ι D P) (hq : q % 4 = 1)
    (c : Chart L D) (c' : Chart L P) (a : L) {n : ℕ} (hn : n ≠ 0) :
    b⁻¹ ^ (d * n) * tr (stalkAt c'.datum a) n + tr (atInfinity D.kummerTwist) (d * n) =
      -altTrace (puncture (twistAt a c.datum) a) n := by
  obtain ⟨w⟩ := levels k L hn (m := d * n) rfl
  let t := w.e.symm (algebraMap L (A L n) a)
  have ht : w.e t = algebraMap L (A L n) a := w.e.apply_symm_apply _
  have hn' : d * n ≠ 0 := mul_ne_zero Module.finrank_pos.ne' hn
  have he : altTrace (puncture (twistAt a c.datum) a) n =
      ∑ x, chi E (t - x) * values D (d * n) x := by
    rw [masked_sum _ _ hn]
    symm
    refine Fintype.sum_equiv w.e.toEquiv _ _ fun x ↦ ?_
    change chi E (t - x) * _ = chi E (w.e x - _) * values c.datum n (w.e x)
    rw [c.values_eq w, ← ht, ← map_sub, chi_sub (extension_card hq hn') t x]
    exact congrArg (· * values D (d * n) x) (sign_equiv w.e (x - t)).symm
  have hp : tr (stalkAt c'.datum a) n = values P (d * n) t :=
    (rational c'.datum a n).symm.trans (ht ▸ c'.values_eq w t)
  have ht' := congrFun (h _ hn') t
  rw [Pi.add_apply, H, ← he] at ht'
  rw [hp, inv_pow, ← inv_mul_cancel_left₀
    (pow_ne_zero (d * n) (halfTwist k 2 ι).ne_zero) (tr (atInfinity D.kummerTwist) _),
    ← mul_add, ← ht', neg_mul, mul_neg, inv_mul_cancel_left₀ (by simp)]

theorem rank_change (h : Exact ι D P) (h' : Exact ι P D) (hq : q % 4 = 1)
    (hd : D.sheaf.IsIrreducibleLisse) (hp : P.sheaf.IsIrreducibleLisse)
    (c : Chart L D) (c' : Chart L P) (a : L) :
    lineRank c'.datum a + infRank D.kummerTwist =
      lineRank c.datum a + infRank P.kummerTwist := by
  obtain ⟨u, hu, hv⟩ := h.normal h' hd hp
  have hu' : Slope c.datum.directImage ‖((u ^ d : Eˣ) : E)‖ := by
    rw [Units.val_pow_eq_pow_val, norm_pow]
    exact c.line hu.line
  have hv' : Slope c'.datum.directImage ‖((u ^ d : Eˣ) : E)‖ := by
    rw [Units.val_pow_eq_pow_val, norm_pow]
    exact c'.line hv.line
  have hb : ‖(((halfTwist k 2 ι) ^ d : Eˣ) : E)‖ = 1 := by
    rw [Units.val_pow_eq_pow_val, norm_pow, norm_half, one_pow]
  have h₁ := (hv.twist (norm_nonneg _) hp).infinity.sequence (norm_half k ι) d
  have h₂ := (hu'.rational a).recurrent
  have h₃ := (hv'.rational a).sequence hb 1
  have h₄ := (hu.twist (norm_nonneg _) hd).infinity.recurrent.dilate d
  simp only [Units.val_pow_eq_pow_val, one_mul, pow_one, ← inv_pow, ← pow_mul] at h₂ h₃
  have hf := (h₁.add h₂).sub (h₃.add h₄)
  have he := hf.eq_zero fun m t ht ↦ by
    have hn : 2 ^ m * t ≠ 0 := by positivity
    simp only [inv_pow, ← pow_mul, ← mul_add, ← mul_sub]
    rw [show (b ^ (d * (2 ^ m * t)))⁻¹ = b⁻¹ ^ (d * (2 ^ m * t)) by rw [inv_pow],
      plain h h' hq c a hn, masked h hq c c' a hn, neg_sub_neg]
    simpa only [Units.val_pow_eq_pow_val, inv_pow, ← pow_mul] using hu'.congruent a m t ht
  simp only [mul_zero, pow_zero, one_mul, tr, LinearMap.trace_one, sub_eq_zero,
    ← Nat.cast_add, Nat.cast_inj] at he
  exact he.symm.trans (add_comm _ _)

end Extension

section Lift

variable {K : Type} [Field K] [Finite K]

local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

local notation "A" n:max => algebraMap K (galoisExtension K n)
open Extension

theorem closed_lift (z : (Y).finitePoints) {n : ℕ} (hn : n ≠ 0)
    (hd : (Y ↘ pt).degreeOver z.val ∣ n) :
    ∃ a : L n, (AffineSpace.map PUnit
      (Spec.map (CommRingCat.ofHom (A n)))).base (linePoint a).val = z.val := by
  let := Fintype.ofFinite K
  obtain ⟨u, hu⟩ := (Y ↘ pt).exists_fieldPoints_base_eq_of_degreeOver_dvd hn z.property hd
  obtain ⟨w⟩ := levels K (L n) one_ne_zero (m := n)
    (by rw [finrank_galoisExtension _ _ hn, mul_one])
  let x := AffineSpace.fieldPointsEquiv K (L n) u
  obtain ⟨a, ha⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (finrank_galoisExtension (L n) 1 one_ne_zero)).2 (w.e x)
  refine ⟨a, ?_⟩
  have he := w.point x
  rw [← ha, show (AffineSpace.fieldPointsEquiv K (L n)).symm x = u from
    (AffineSpace.fieldPointsEquiv K (L n)).symm_apply_apply _] at he
  exact he.trans hu

end Lift

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]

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

open Extension

theorem Exact.closed (h : Exact ι D P) (h' : Exact ι P D) (hq : q % 4 = 1)
    (hd : D.sheaf.IsIrreducibleLisse) (hp : P.sheaf.IsIrreducibleLisse)
    (z : (Y).finitePoints) :
    Module.finrank E (P.directImage.stalk z).carrier + infRank D.kummerTwist =
      Module.finrank E (D.directImage.stalk z).carrier + infRank P.kummerTwist := by
  let n := (Y ↘ pt).degreeOver z.val
  have hn : n ≠ 0 := (Y ↘ pt).degreeOver_ne_zero z.property
  have : Fact (ringChar (L n) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  obtain ⟨a, ha⟩ := closed_lift z hn (dvd_refl n)
  obtain ⟨c⟩ := exists_chart (L n) D
  obtain ⟨c'⟩ := exists_chart (L n) P
  rw [← c.rank_stalk _ _ ha, ← c'.rank_stalk _ _ ha]
  exact Extension.rank_change h h' hq hd hp c c' a

theorem Exact.rank (h : Exact ι D P) (h' : Exact ι P D) (hq : q % 4 = 1)
    (hd : D.sheaf.IsIrreducibleLisse) (hp : P.sheaf.IsIrreducibleLisse) :
    rk P + infRank D.kummerTwist = rk D + infRank P.kummerTwist := by
  obtain ⟨x, -, hx⟩ := exists_full D ∅
  obtain ⟨y, -, hy⟩ := exists_full P ∅
  apply le_antisymm
  · rw [← hy, h.closed h' hq hd hp]
    exact Nat.add_le_add_right (rk_le D y) _
  rw [← hx, ← h.closed h' hq hd hp]
  exact Nat.add_le_add_right (rk_le P x) _

theorem Exact.drop (h : Exact ι D P) (h' : Exact ι P D) (hq : q % 4 = 1)
    (hd : D.sheaf.IsIrreducibleLisse) (hp : P.sheaf.IsIrreducibleLisse)
    {x : K} (hx : Drop D x) : Drop P x := by
  have he : lineRank P x + infRank D.kummerTwist =
      lineRank D x + infRank P.kummerTwist := h.closed h' hq hd hp (linePoint x)
  have hr := h.rank h' hq hd hp
  unfold Drop at *
  omega

end

end Paley.Arithmetic.MellinByConference.Curve
