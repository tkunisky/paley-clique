/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceExtension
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
The two conference partners have the same 2-adic slope.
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

open IsUltrametricDist

theorem norm_chi {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (x : F) : ‖chi E x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg norm (chi_sq (R := E) hx)
  rw [norm_pow, norm_one] at h
  nlinarith

theorem norm_half (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ) :
    ‖(halfTwist K 2 ι : E)‖ = 1 := by
  have h := congrArg norm (half_sq (K := K) ι)
  rw [norm_mul, ← Nat.card_eq_fintype_card, norm_card, mul_one, norm_pow, norm_one] at h
  nlinarith [norm_nonneg (halfTwist K 2 ι : E)]

theorem Normal.twist {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
    {D : LisseOnDenseOpen K 2} {r : ℝ} (h : Normal D r) (hr : 0 ≤ r)
    (hd : D.sheaf.IsIrreducibleLisse) : Normal D.kummerTwist r :=
  normal_of_lisse hr (KatzMC.isIrreducibleLisse_kummerTwist_sheaf D hd) (h.lisse.twist hr)

theorem Normal.trace_bound {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
    {D : LisseOnDenseOpen K 2} {r : ℝ} (h : Normal D r) (hr : 0 ≤ r) (n : ℕ)
    (x : galoisExtension K n) :
    ‖values D n x‖ ≤ r ^ n :=
  h.line.trace_bound hr n ((AffineSpace.fieldPointsEquiv K _).symm x)

theorem Exact.bounded {r : ℝ} (h : Exact ι D P)
    (hd : D.sheaf.IsIrreducibleLisse) (hr : 0 ≤ r) (hs : Normal D r)
    {n : ℕ} (hn : n ≠ 0) (x : L n) : ‖values P n x‖ ≤ r ^ n := by
  have he := congrFun (h n hn) x
  rw [Pi.add_apply] at he
  rw [eq_sub_of_add_eq he.symm]
  rw [sub_eq_add_neg]
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [H, norm_mul, norm_neg, norm_pow, norm_half, one_pow, one_mul]
    refine norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr _) fun y _ ↦ ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_chi _)).trans (hs.trace_bound hr n y)
  rw [norm_neg, norm_mul, norm_pow, norm_half, one_pow, one_mul]
  exact (hs.twist hr hd).infinity.trace_bound hr n

theorem Exact.slope_le {r s : ℝ} (h : Exact ι D P) (hr : 0 < r) (hs : 0 ≤ s)
    (hd : D.sheaf.IsIrreducibleLisse) (hp : P.sheaf.IsIrreducibleLisse)
    (hu : Normal D r) (hv : Normal P s) : s ≤ r := by
  obtain ⟨x, hx⟩ := P.sheaf.exists_nontrivial_stalk_of_not_isZero hp.2.1
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (P.sheaf.stalk x).frobeniusEnd
  let z := P.j.mapFinitePoints x
  obtain ⟨e⟩ := nonempty_equiv_stalk_directImage P.j P.sheaf x z rfl
  have he : (P.directImage.stalk z).frobeniusEnd.HasEigenvalue a := e.symm.hasEigenvalue ha
  let d := (Y ↘ pt).degreeOver z.val
  have hdz : d ≠ 0 := (Y ↘ pt).degreeOver_ne_zero z.property
  apply (pow_le_pow_iff_left₀ hs hr.le hdz).mp
  rw [← hv.line z a he]
  refine norm_of_trace (pow_pos hr d) ?_ a he
  intro n hn
  have hdn := mul_ne_zero hdz hn
  obtain ⟨y, hy⟩ := (Y ↘ pt).exists_fieldPoints_base_eq_of_degreeOver_dvd hdn z.property
    (dvd_mul_right d n)
  have hb := h.bounded hd hr.le hu hdn (AffineSpace.fieldPointsEquiv K _ y)
  rw [values, affineLineTraceFunction, Equiv.symm_apply_apply,
    traceFunction_eq_trace_frobeniusEnd_stalk_pow _ _ _ _ hy,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hdz), pow_mul] at hb
  exact hb

theorem Exact.normal (h : Exact ι D P) (h' : Exact ι P D)
    (hd : D.sheaf.IsIrreducibleLisse) (hp : P.sheaf.IsIrreducibleLisse) :
    ∃ u : Eˣ, Normal D ‖(u : E)‖ ∧ Normal P ‖(u : E)‖ := by
  obtain ⟨u, hu⟩ := exists_normal hd
  obtain ⟨v, hv⟩ := exists_normal hp
  have he := le_antisymm
    (h.slope_le (norm_pos_iff.mpr u.ne_zero) (norm_nonneg _) hd hp hu hv)
    (h'.slope_le (norm_pos_iff.mpr v.ne_zero) (norm_nonneg _) hp hd hv hu)
  exact ⟨u, hu, he ▸ hv⟩

end

end Paley.Arithmetic.MellinByConference.Curve
