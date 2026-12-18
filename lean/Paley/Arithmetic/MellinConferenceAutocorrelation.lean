/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceWindow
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

/-!
# Autocorrelation and the fourth Mellin moment
After cutting down to a dense open, the error in each correlation is bounded
independently of the extension degree and the dilation.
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

open Finset
namespace Correlation

open KatzMC
attribute [local instance] punctured_open punctured_qc

def dilation [DecidableEq K] (f : Kˣ → ℂ) (t : Kˣ) := ∑ x, f x * conj (f (x * t⁻¹))

omit [Fact (ringChar K ≠ 2)] in
theorem same_energy [DecidableEq K] (f : Kˣ → ℂ) :
    ∑ t, ‖MellinMultConv.conv f f t‖ ^ 2 = ∑ t, ‖dilation f t‖ ^ 2 := by
  classical
  let := Fintype.ofFinite (MulChar K ℂ)
  let g (x : Kˣ) := star (f x⁻¹)
  have he : dilation f = MellinMultConv.conv f g := by
    funext t
    simp only [dilation, MellinMultConv.conv, g, mul_inv_rev, inv_inv, Complex.star_def]
  have hg (η : MulChar K ℂ) : mellinTransform g η = star (mellinTransform f η) := by
    rw [mellinTransform, mellinTransform, star_sum]
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x ↦ ?_
    rw [Equiv.inv_apply, star_mul, ← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply',
      Units.val_inv_eq_inv_val, inv_inv, mul_comm]
  rw [he]
  apply mul_left_cancel₀ (show (Fintype.card (MulChar K ℂ) : ℝ) ≠ 0 by positivity)
  rw [← MellinMultConv.parseval, ← MellinMultConv.parseval]
  simp only [mellinTransform_conv, hg, norm_mul, norm_star]

omit [Fact (ringChar K ≠ 2)] in
theorem dilation_bound [DecidableEq K] (f : Kˣ → ℂ) {b : ℝ} (hb : ∀ x, ‖f x‖ ≤ b) (t : Kˣ) :
    ‖dilation f t‖ ≤ q * b ^ 2 := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ b ^ 2) (fun x _ ↦ ?_)).trans ?_)
  · rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (hb _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (hb x))
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Fintype.card_le_of_injective Units.val Units.val_injective)) (sq_nonneg _)

omit [Fact (ringChar K ≠ 2)] in
theorem dilation_diff [DecidableEq K] (f g : Kˣ → ℂ) {b : ℝ} (hf : ∀ x, ‖f x‖ ≤ b)
    (hg : ∀ x, ‖g x‖ ≤ b)
    {d : ℕ} {s : Finset Kˣ} (hs : s.card ≤ d) (he : ∀ x ∉ s, f x = g x) (t : Kˣ) :
    ‖dilation f t - dilation g t‖ ≤ (d + d : ℝ) * (b ^ 2 + b ^ 2) := by
  classical
  let u := s ∪ s.image (· * t)
  have hu : (u.card : ℝ) ≤ (d + d : ℝ) := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add hs (card_image_le.trans hs))
  have hv (a c : ℂ) (ha : ‖a‖ ≤ b) (hc : ‖c‖ ≤ b) : ‖a * conj c‖ ≤ b ^ 2 := by
    rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul ha hc (norm_nonneg _) ((norm_nonneg _).trans ha)
  rw [dilation, dilation, ← sum_sub_distrib, ← sum_subset (subset_univ u)]
  · refine (norm_sum_le _ _).trans
      ((sum_le_sum fun x _ ↦ (norm_sub_le _ _).trans
        (add_le_add (hv _ _ (hf x) (hf _)) (hv _ _ (hg x) (hg _)))).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  intro x _ hx
  have ha : x ∉ s := fun h ↦ hx (mem_union_left _ h)
  have hc : x * t⁻¹ ∉ s := fun h ↦ hx (mem_union_right _ (mem_image.mpr
    ⟨_, h, inv_mul_cancel_right x t⟩))
  rw [he _ ha, he _ hc, sub_self]

def corr (ι : E →+* ℂ) (D : W) (n : ℕ) := dilation (fun x ↦ ι (tor D n x))

def restricted (ι : E →+* ℂ) (D : W) (n : ℕ) :=
  dilation (fun x ↦ ι (sectionValue D n x))

theorem compare (hd : SimplePure ι D) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ∀ t, ‖corr ι D n t - restricted ι D n t‖ ≤ C := by
  obtain ⟨b, hb⟩ := uniform_values hd.pure
  obtain ⟨d, hu⟩ := section_equal D
  refine ⟨(d + d : ℝ) * (b ^ 2 + b ^ 2), fun n hn t ↦ ?_⟩
  obtain ⟨s, hs, he⟩ := hu n hn
  exact dilation_diff _ _ (fun x ↦ hb n x.val)
    (fun x ↦ (section_le D ι hn x).trans (hb n x.val)) hs
    (fun x hx ↦ congrArg ι (he x hx).symm) t

theorem corr_energy (ι : E →+* ℂ) (D : W) (n : ℕ) :
    energy ι D n = ∑ t, ‖corr ι D n t‖ ^ 2 :=
  same_energy (fun x ↦ ι (tor D n x))

def moved (a : Kˣ) {n : ℕ} (t : (L n)ˣ) :=
  algebraMap K (L n) a.val * (t⁻¹).val

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem moved_inj [Finite K] (a : Kˣ) (n : ℕ) : Function.Injective (moved a (n := n)) := by
  intro t u he
  have h0 : algebraMap K (L n) a.val ≠ 0 := (map_ne_zero_iff _ (algebraMap K (L n)).injective).mpr
    a.ne_zero
  exact inv_injective (Units.ext (mul_left_cancel₀ h0 he))

theorem good_points (D : W) (a : Kˣ) :
    ∃ d : ℕ, ∀ n : ℕ, ∃ s : Finset (L n)ˣ, s.card ≤ d ∧
      ∀ t ∉ s, fullAt D (locus (moved a t)) := by
  classical
  obtain ⟨d, hd⟩ := points_above (nonfull_finite D)
  refine ⟨d, fun n ↦ ?_⟩
  obtain ⟨s, hs, he⟩ := hd n
  refine ⟨univ.filter fun t ↦ moved a t ∈ s, (card_le_card_of_injOn (moved a)
    (fun _ h ↦ (mem_filter.mp h).2) (moved_inj a n).injOn).trans hs, fun t ht ↦ ?_⟩
  exact not_not.mp (he _ (by simpa using ht))

omit [Fact (ringChar K ≠ 2)] in
theorem rho_sq (K : Type) [Field K] :
    ((Nat.card K : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = Nat.card K := by
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

theorem energy_of_good (hd : SimplePure ι D) (a : Kˣ)
    {C : ℝ} (h : ∀ n : ℕ, n ≠ 0 → ∀ t : (L n)ˣ, fullAt D (locus (moved a t)) →
      ‖corr ι D n t‖ ≤ C * ρ ^ n) :
    EnergyBound ι D := by
  classical
  obtain ⟨d, hs⟩ := good_points D a
  obtain ⟨b, hb⟩ := uniform_values hd.pure
  refine ⟨C ^ 2 + d * (b ^ 2) ^ 2, fun n hn ↦ ?_⟩
  have hq : (Fintype.card (L n) : ℝ) = Q ^ n := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn, Nat.cast_pow]
  obtain ⟨s, hcard, he⟩ := hs n
  have hut : ((sᶜ : Finset (L n)ˣ).card : ℝ) ≤ Q ^ n := by
    rw [← hq]
    exact Nat.cast_le.mpr ((card_le_univ _).trans
      (Fintype.card_le_of_injective Units.val Units.val_injective))
  have hg : ∑ t ∈ sᶜ, ‖corr ι D n t‖ ^ 2 ≤ C ^ 2 * (Q ^ n) ^ 2 := by
    refine (sum_le_sum fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _)
      (h n hn t (he t (mem_compl.mp ht))) 2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hut (sq_nonneg _)).trans_eq ?_
    rw [mul_pow, pow_right_comm ρ n 2, rho_sq]
    ring
  have hu (t : (L n)ˣ) : ‖corr ι D n t‖ ≤ Q ^ n * b ^ 2 :=
    (dilation_bound (fun x : (L n)ˣ ↦ ι (tor D n x)) (fun x ↦ hb n x.val) t).trans_eq
      (congrArg (· * b ^ 2) hq)
  rw [corr_energy, ← sum_add_sum_compl s, add_mul, add_comm]
  refine add_le_add hg ((sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hu t) 2).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)).trans_eq ?_
  ring

end Correlation

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
