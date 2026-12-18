/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceGerms
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import Mathlib.Tactic

/-!
Affine changes of coordinates and the canonical quadratic masks

At infinity the masks at different roots have the same trace.
A ratio of two such masks is regular in the other chart at zero.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

variable {ι : E →+* ℂ}

section Affine

omit [Fact (ringChar K ≠ 2)] [Finite K]

local instance shift_iso (a : K) : IsIso (affineLine.translation K a) :=
  (affineLine.translationIso K a).isIso_hom

local instance scale_iso (u : Kˣ) : IsIso (affineLine.smul K u.val) :=
  ⟨⟨affineLine.smul K (↑(u⁻¹) : K),
    by rw [← affineLine.smul_mul, Units.mul_inv, affineLine.smul_one],
    by rw [← affineLine.smul_mul, Units.inv_mul, affineLine.smul_one]⟩⟩

theorem shift_points (a : K) (n : ℕ) (x : (Y ↘ pt).fieldPoints (L n)) :
    AffineSpace.fieldPointsEquiv K (L n) ((affineLine.translation K a).mapFieldPoints _ x) =
      AffineSpace.fieldPointsEquiv K (L n) x + algebraMap K (L n) a :=
  affineLine.pointCoord_comp_translation x.val x.property a

theorem scale_points (u : Kˣ) (n : ℕ) (x : (Y ↘ pt).fieldPoints (L n)) :
    AffineSpace.fieldPointsEquiv K (L n) ((affineLine.smul K u.val).mapFieldPoints _ x) =
      algebraMap K (L n) u.val * AffineSpace.fieldPointsEquiv K (L n) x :=
  affineLine.pointCoord_comp_smul x.val x.property u.val

end Affine

attribute [local instance] shift_iso scale_iso

def shift (a : K) (P : W) : W := rechart P (P.j ≫ affineLine.translation K (-a))

def scale (u : Kˣ) (P : W) : W := rechart P (P.j ≫ affineLine.smul K (u⁻¹).val)

theorem values_shift (a : K) (P : W) (n : ℕ) (x : L n) :
    values (shift a P) n x = values P n (x + algebraMap K (L n) a) := by
  let t := (AffineSpace.fieldPointsEquiv K (L n)).symm (x + algebraMap K (L n) a)
  have he : (AffineSpace.fieldPointsEquiv K (L n)).symm x =
      (affineLine.translation K (-a)).mapFieldPoints (L n) t := by
    apply (Equiv.symm_apply_eq _).mpr
    rw [shift_points, map_neg]
    simp [t]
  rw [values, affineLineTraceFunction, he]
  exact restrict_composite (f := P.j) (i := affineLine.translation K (-a)) rfl P.sheaf n t

theorem values_scale (u : Kˣ) (P : W) (n : ℕ) (x : L n) :
    values (scale u P) n x = values P n (algebraMap K (L n) u.val * x) := by
  let t := (AffineSpace.fieldPointsEquiv K (L n)).symm (algebraMap K (L n) u.val * x)
  have he : (AffineSpace.fieldPointsEquiv K (L n)).symm x =
      (affineLine.smul K (u⁻¹).val).mapFieldPoints (L n) t := by
    apply (Equiv.symm_apply_eq _).mpr
    rw [scale_points]
    unfold t
    rw [Equiv.apply_symm_apply, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  rw [values, affineLineTraceFunction, he]
  exact restrict_composite (f := P.j) (i := affineLine.smul K (u⁻¹).val) rfl P.sheaf n t

def reflect (P : W) : W := scale (-1) (shift 1 P)

theorem values_reflect (P : W) (n : ℕ) (x : L n) :
    values (reflect P) n x = values P n (1 - x) := by
  simp only [reflect, values_scale, values_shift, Units.val_neg, Units.val_one, map_neg,
    map_one, neg_one_mul, sub_eq_neg_add]

/-- Canonical multiplication by the quadratic character of x minus a. -/
def twistAt (a : K) (P : W) : W := shift (-a) (shift a P).kummerTwist

theorem simple_twistAt {P : W} (hp : P.sheaf.IsIrreducibleLisse) (a : K) :
    (twistAt a P).sheaf.IsIrreducibleLisse :=
  KatzMC.isIrreducibleLisse_kummerTwist_sheaf (shift a P) hp

theorem pure_twistAt {P : W} {w : ℝ} (hp : P.sheaf.IsPunctuallyPureOfWeight ι w) (a : K) :
    (twistAt a P).sheaf.IsPunctuallyPureOfWeight ι w :=
  KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf (shift a P) hp

theorem geometric_twistAt {P : W} (hp : P.sheaf.IsGeometricallyIrreducible) (a : K) :
    (twistAt a P).sheaf.IsGeometricallyIrreducible :=
  isGeometricallyIrreducible_kummerTwist_sheaf (D := shift a P) hp

theorem values_twist (P : W) {n : ℕ} (hn : n ≠ 0) {x : L n} (hx : x ≠ 0) :
    values P.kummerTwist n x = chi E x * values P n x := by
  let := Fintype.ofFinite K
  exact twist_nonzero P hn (Units.mk0 _ hx)

theorem values_twistAt (a : K) (P : W) {n : ℕ} (hn : n ≠ 0) {x : L n}
    (hx : x ≠ algebraMap K (L n) a) :
    values (twistAt a P) n x = chi E (x - algebraMap K (L n) a) * values P n x := by
  rw [twistAt, values_shift, map_neg, ← sub_eq_add_neg,
    values_twist _ hn (sub_ne_zero.mpr hx), values_shift, sub_add_cancel]

/-- Multiplication by the quadratic character of 1 + u x. -/
def tilt (u : Kˣ) (P : W) : W := scale u (twistAt (-1) (scale u⁻¹ P))

theorem simple_scale {P : W} (hp : P.sheaf.IsIrreducibleLisse) (u : Kˣ) :
    (scale u P).sheaf.IsIrreducibleLisse := hp

theorem pure_scale {P : W} {w : ℝ} (hp : P.sheaf.IsPunctuallyPureOfWeight ι w) (u : Kˣ) :
    (scale u P).sheaf.IsPunctuallyPureOfWeight ι w := hp

theorem simple_tilt {P : W} (hp : P.sheaf.IsIrreducibleLisse) (u : Kˣ) :
    (tilt u P).sheaf.IsIrreducibleLisse :=
  simple_scale (simple_twistAt (simple_scale hp u⁻¹) (-1)) u

theorem pure_tilt {P : W} {w : ℝ} (hp : P.sheaf.IsPunctuallyPureOfWeight ι w) (u : Kˣ) :
    (tilt u P).sheaf.IsPunctuallyPureOfWeight ι w :=
  pure_scale (pure_twistAt (pure_scale hp u⁻¹) (-1)) u

theorem values_tilt (u : Kˣ) (P : W) {n : ℕ} (hn : n ≠ 0) {x : L n}
    (hx : 1 + algebraMap K (L n) u.val * x ≠ 0) :
    values (tilt u P) n x = chi E (1 + algebraMap K (L n) u.val * x) * values P n x := by
  rw [tilt, values_scale, values_twistAt _ _ hn, values_scale, ← mul_assoc, ← map_mul,
    Units.inv_mul, map_one, one_mul, map_neg, map_one, sub_neg_eq_add, add_comm]
  rw [map_neg, map_one, ne_eq, ← sub_eq_zero, sub_neg_eq_add, add_comm]
  exact hx

theorem values_tilt_zero (u : Kˣ) (P : W) {n : ℕ} (hn : n ≠ 0) :
    values (tilt u P) n 0 = values P n 0 := by
  rw [values_tilt _ _ hn (by simp)]
  simp [chi]

theorem values_inv (P : W) (n : ℕ) {x : L n} (hx : x ≠ 0) :
    values (invert P) n x = values P n x⁻¹ :=
  values_invert P n (Units.mk0 _ hx)

open Filter

/-- These hypotheses suffice for recovery from the generic trace. -/
structure SimplePure (ι : E →+* ℂ) (P : W) : Prop where
  simple : P.sheaf.IsIrreducibleLisse
  pure : P.sheaf.IsPunctuallyPureOfWeight ι 0

namespace SimplePure

variable {P : LisseOnDenseOpen K 2} (h : SimplePure ι P)
include h

theorem inv : SimplePure ι (invert P) := ⟨simple_invert h.simple, pure_invert h.pure⟩

theorem twist : SimplePure ι P.kummerTwist :=
  ⟨KatzMC.isIrreducibleLisse_kummerTwist_sheaf P h.simple,
    KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P h.pure⟩

theorem atRoot (a : K) : SimplePure ι (twistAt a P) :=
  ⟨simple_twistAt h.simple a, pure_twistAt h.pure a⟩

theorem tilted (u : Kˣ) : SimplePure ι (tilt u P) :=
  ⟨simple_tilt h.simple u, pure_tilt h.pure u⟩

theorem same {D : W} (hd : SimplePure ι D)
    (he : Sparse (K := K) fun n x ↦ values P n x - values D n x) :
    values P = values D ∧ ∀ n, tr (atInfinity P) n = tr (atInfinity D) n :=
  values_of_sparse h.simple hd.simple h.pure hd.pure he

theorem at_zero :
    values (twistAt 0 P) = values P.kummerTwist ∧
      ∀ n, tr (atInfinity (twistAt 0 P)) n = tr (atInfinity P.kummerTwist) n := by
  apply (h.atRoot 0).same h.twist
  refine ⟨1, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨{0}, by simp, fun x hx ↦ ?_⟩
  have hx' : x ≠ 0 := by simpa using hx
  rw [values_twistAt _ _ hn.ne' (by simpa), map_zero, sub_zero, values_twist P hn.ne' hx',
    sub_self]

theorem double (a : K) :
    values (twistAt a (twistAt a P)) = values P ∧
      ∀ n, tr (atInfinity (twistAt a (twistAt a P))) n = tr (atInfinity P) n := by
  apply ((h.atRoot a).atRoot a).same h
  refine ⟨1, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨{algebraMap K (L n) a}, by simp, fun x hx ↦ ?_⟩
  have hx' : x ≠ algebraMap K (L n) a := by simpa using hx
  rw [values_twistAt _ _ hn.ne' hx', values_twistAt _ _ hn.ne' hx', ← mul_assoc, ← sq,
    chi_sq (sub_ne_zero.mpr hx'), one_mul, sub_self]

theorem commute (a b : K) :
    values (twistAt a (twistAt b P)) = values (twistAt b (twistAt a P)) ∧
      ∀ n, tr (atInfinity (twistAt a (twistAt b P))) n =
        tr (atInfinity (twistAt b (twistAt a P))) n := by
  apply ((h.atRoot b).atRoot a).same ((h.atRoot a).atRoot b)
  refine ⟨2, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨{algebraMap K (L n) a, algebraMap K (L n) b},
    by grw [Finset.card_insert_le]; simp, fun x hx ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  rw [values_twistAt _ _ hn.ne' hx.1, values_twistAt _ _ hn.ne' hx.2,
    values_twistAt _ _ hn.ne' hx.2, values_twistAt _ _ hn.ne' hx.1, mul_left_comm, sub_self]

theorem inv_twist (u : Kˣ) :
    values (invert (twistAt u.val P)) = values (tilt (-u) (invert P.kummerTwist)) := by
  refine (((h.atRoot u.val).inv).same (h.twist.inv.tilted (-u)) ?_).1
  refine ⟨2, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  let a := algebraMap K (L n) u.val
  refine ⟨{0, a⁻¹}, by grw [Finset.card_insert_le]; simp, fun x hx ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have hv : x⁻¹ ≠ a := fun h ↦ hx.2 (by rw [← h, inv_inv])
  have he : x⁻¹ - a = (1 + algebraMap K (L n) (-u).val * x) * x⁻¹ := by
    rw [Units.val_neg, map_neg, add_mul, mul_assoc, mul_inv_cancel₀ hx.1, mul_one, one_mul]
    exact sub_eq_add_neg _ _
  have hz := left_ne_zero_of_mul (he ▸ sub_ne_zero.mpr hv :
    (1 + algebraMap K (L n) (-u).val * x) * x⁻¹ ≠ 0)
  rw [values_inv _ _ hx.1, values_twistAt _ _ hn.ne' hv, values_tilt _ _ hn.ne' hz,
    values_inv _ _ hx.1, values_twist _ hn.ne' (inv_ne_zero hx.1), he, chi_mul, mul_assoc,
    sub_self]

theorem infinity (a : K) (n : ℕ) :
    tr (atInfinity (twistAt a P)) n = tr (atInfinity P.kummerTwist) n := by
  by_cases ha : a = 0
  · subst a
    exact h.at_zero.2 n
  let u := Units.mk0 a ha
  have he (m : ℕ) (hm : m ≠ 0) :
      tr (atInfinity (twistAt a P)) m = tr (atInfinity P.kummerTwist) m := by
    rw [← invert_zero, ← invert_zero, show a = u.val from rfl, h.inv_twist u,
      values_tilt_zero _ _ hm]
  by_cases hn : n = 0
  · subst n
    exact (Series.trace _ (R := ⊤) (fun _ _ ↦ trivial)).eq_zero
      (Series.trace _ (fun _ _ ↦ trivial)) he
  exact he n hn

end SimplePure

end

end Paley.Arithmetic.MellinByConference.Curve
