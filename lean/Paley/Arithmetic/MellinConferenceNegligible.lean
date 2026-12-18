/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferencePairing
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
Terms with negative weight and sparse terms of weight less than two vanish in the pairing.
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

theorem dot_bound (n : ℕ) (F : (L n)ˣ → E) {S : Finset (L n)ˣ}
    (h : ∀ x ∉ S, F x = 0) {a b : ℝ}
    (hf : ∀ x, ‖ι (F x)‖ ≤ a) (hg : ∀ x, ‖ι (tor G n x)‖ ≤ b) :
    ‖dot ι n F (tor G n)‖ ≤ S.card * (a * b) / Q ^ n := by
  rw [dot, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ Q ^ n),
    ← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx ↦ by simp [innerValue, h x hx])]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun x _ ↦ (innerValue_bound _ _ _).trans
    (mul_le_mul (hf x) (hg x) (norm_nonneg _) ((norm_nonneg _).trans (hf x)))

theorem dot_small (hg : SimplePure ι G) {F : ∀ n, (L n)ˣ → E} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0))
    (hf : ∀ n, n ≠ 0 → ∀ x, ‖ι (F n x)‖ ≤ a n) :
    Tendsto (fun n ↦ dot ι n (F n) (tor G n)) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := uniform_values hg.pure
  refine squeeze_zero_norm' ?_ (show Tendsto (fun n ↦ a n * b) atTop (𝓝 0) from
    by simpa only [zero_mul] using ha.mul_const b)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := dot_bound (G := G) n (F n) (S := Finset.univ) (by simp) (hf n hn.ne')
    (fun x ↦ hb n x.val)
  have hq : (Finset.univ : Finset (L n)ˣ).card ≤ Nat.card K ^ n := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← nat_card_galoisExtension K n hn.ne']
    exact Nat.card_le_card_of_injective Units.val Units.val_injective
  have hp : 0 < Q := by exact_mod_cast (Nat.card_pos : 0 < Nat.card K)
  refine h.trans ((div_le_iff₀ (pow_pos hp _)).mpr ?_)
  rw [mul_comm (a n * b)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq)
    (mul_nonneg ((norm_nonneg _).trans (hf n hn.ne' 1)) ((norm_nonneg _).trans (hb n 0)))

theorem dot_rare (hg : SimplePure ι G) {F : ∀ n, (L n)ˣ → E}
    {B : Set (T).finitePoints} (hb : B.Finite)
    (hz : ∀ n, n ≠ 0 → ∀ x, place x ∉ B → F n x = 0)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hlt : r < Q)
    (hf : ∀ n, n ≠ 0 → ∀ x, ‖ι (F n x)‖ ≤ a * r ^ n) :
    Tendsto (fun n ↦ dot ι n (F n) (tor G n)) atTop (𝓝 0) := by
  classical
  obtain ⟨b, he⟩ := uniform_values hg.pure
  have hb' : 0 ≤ b := (norm_nonneg _).trans (he 0 0)
  obtain ⟨N, hN⟩ := points_above (hb.image (torusIn K).mapFinitePoints)
  have hp : 0 < Q := by exact_mod_cast (Nat.card_pos : 0 < Nat.card K)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr hp.le)
    ((div_lt_one hp).mpr hlt)).const_mul (N * (a * b))
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨S, hs, hu⟩ := hN n
  let U : Finset (L n)ˣ := Finset.univ.filter fun x ↦ x.val ∈ S
  have hU : U.card ≤ N := (Finset.card_le_card_of_injOn Units.val
    (fun _ h ↦ (Finset.mem_filter.mp h).2) Units.val_injective.injOn).trans hs
  have he' (x : (L n)ˣ) (hx : x ∉ U) : F n x = 0 := by
    apply hz n hn.ne' x
    intro h
    exact hu _ (fun h' ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩))
      ⟨place x, h, place_locus _⟩
  refine (dot_bound (G := G) n (F n) he' (hf n hn.ne') (fun x ↦ he n x.val)).trans ?_
  rw [div_pow, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_assoc (N : ℝ), mul_right_comm a b]
  gcongr

omit [Fintype K] in
theorem value_estimate [Finite K] {D : LisseOnDenseOpen K 2} {w : ℝ}
    (hd : D.sheaf.IsPunctuallyPureOfWeight ι w) (n : ℕ) (x : L n) :
    ‖ι (values D n x)‖ ≤ rk D * (Q ^ (w / 2)) ^ n := by
  have h := D.directImage.norm_map_traceFunction_le (D.hasWeightsAtMost_directImage
    hd.hasWeightsAtMost) n ((AffineSpace.fieldPointsEquiv K (L n)).symm x)
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rk_le D (locus x))) (by positivity))

theorem dot_negative (hg : SimplePure ι G) {w : ℝ} (hw : w < 0)
    (hd : D.sheaf.IsPunctuallyPureOfWeight ι w) :
    Mean (fun n ↦ dot ι n (tor D n) (tor G n)) 0 := by
  have hq : 1 < Q := by exact_mod_cast Finite.one_lt_card
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ Q ^ (w / 2)) (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)))
      |>.const_mul (rk D : ℝ)
  rw [mul_zero] at ht
  exact (dot_small hg ht (fun n _ x ↦ value_estimate hd n x.val)).cesaro

theorem psum_decay {s : Multiset E} (h : SmallRoots ι s) :
    Tendsto (fun n ↦ ι (psum s n)) atTop (𝓝 0) := by
  induction s using Multiset.induction_on with
  | empty => simp [psum]
  | cons x s ih =>
    have hs : SmallRoots ι s :=
      ⟨fun hz ↦ h.1 (Multiset.mem_cons_of_mem hz),
        fun a ha ↦ h.2 a (Multiset.mem_cons_of_mem ha)⟩
    have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (h.2 x (Multiset.mem_cons_self _ _))
    simpa only [psum, Multiset.map_cons, Multiset.sum_cons, map_add, map_pow, add_zero] using
      ht.add (ih hs)

theorem dot_ends (hd : SimplePure ι D) (hg : SimplePure ι G) :
    Tendsto (fun n ↦ dot ι n (fun _ ↦ ends ι D n) (tor G n)) atTop (𝓝 0) := by
  have ht := (psum_decay (endRoots_small hd)).norm
  simp only [endRoots_trace, norm_zero] at ht
  exact dot_small hg ht (fun _ _ _ ↦ le_rfl)

theorem mean_of_error {f g : ℕ → ℝ} {a : ℝ} (hf : Mean f a)
    (he : Tendsto g atTop (𝓝 0)) {s : ℕ → ℝ} (h : ∀ n, n ≠ 0 → s n = f n + g n) :
    Mean s a := by
  refine hf.of_diff (he.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [h n hn.ne', add_sub_cancel_left]

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
