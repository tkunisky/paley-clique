/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceCorrelationChange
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
import all Paley.Arithmetic.MellinSealing

/-!
# Fourth moments for individual marked inputs
Test the leading term against the inverse of each of its own Frobenius eigenvalues.
Positivity of the multiplicity contradicts the vanishing mean at a regular dilation.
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

theorem positive_frequency {s : Multiset E} (hs : ∀ z ∈ s, ‖ι z‖ = 1) (hu : ‖ι u‖ = 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ((↑(u⁻¹) : E) ∈ s → 0 < c) ∧
      Mean (fun n ↦ (ι u ^ n * ι (psum s n)).re) c := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp, by simpa [psum] using mean_zero⟩
  | cons x s ih =>
    obtain ⟨c, hc, hp, hm⟩ := ih (fun z h ↦ hs z (Multiset.mem_cons_of_mem h))
    have hz : ‖ι u * ι x‖ ≤ 1 := by
      rw [norm_mul, hu, hs x (Multiset.mem_cons_self _ _), one_mul]
    have hh : Mean (fun n ↦ ((ι u * ι x) ^ n).re) (if ι u * ι x = 1 then 1 else 0) := by
      simpa only [Mean, one_mul, Complex.one_re] using MellinMultConv.mean_geometric 1 _ hz
    refine ⟨(if ι u * ι x = 1 then 1 else 0) + c, ?_, ?_, ?_⟩
    · split <;> linarith
    · intro h
      rcases Multiset.mem_cons.mp h with rfl | h
      · rw [← map_mul, Units.mul_inv, map_one, ite_eq_left rfl]
        linarith
      · have := hp h
        split <;> linarith
    simpa only [psum, Multiset.map_cons, Multiset.sum_cons, map_add, map_pow, mul_add,
      mul_pow, Complex.add_re] using mean_add hh hm

theorem zero_spectrum {s : Multiset E} (hs : ∀ z ∈ s, ‖ι z‖ = 1)
    (h : ∀ u : Eˣ, ‖ι u‖ = 1 → Mean (fun n ↦ (ι u ^ n * ι (psum s n)).re) 0) :
    s = 0 := by
  by_contra hn
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hn
  have hx' := hs x hx
  have hz : x ≠ 0 := by rintro rfl; simp at hx'
  let v := Units.mk0 x hz
  have hu : ‖ι (v⁻¹ : Eˣ)‖ = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv, show ‖ι v‖ = 1 from hx', inv_one]
  obtain ⟨c, -, hc, hm⟩ := positive_frequency (u := v⁻¹) hs hu
  have hp := hc (by rw [inv_inv]; exact hx)
  exact hp.ne' (tendsto_nhds_unique hm (h _ hu))

omit [Fintype K] in
theorem unit_spectrum [Finite K] {Z : WeilSheaf K 2 T} (hz : Z.IsPunctuallyPureOfWeight ι 0)
    {m : ℕ} (x : (L m)ˣ) : ∀ z ∈ spectrum Z x, ‖ι z‖ = 1 := by
  intro z h
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp h
  rw [map_pow, norm_pow, hz _ a (NecklaceTwistedOrigin.eigen ha), zero_div,
    Real.rpow_zero, one_pow]

theorem phase_error {p r : ℝ} (hq : 0 < p) {a b z : ℂ} (hz : ‖z‖ = 1)
    (h : ‖a - (p : ℂ) * b‖ ≤ r) :
    ‖(z * b).re - (z * a).re / p‖ ≤ r / p := by
  rw [norm_sub_rev, div_sub' hq.ne', norm_div, Real.norm_of_nonneg hq.le]
  refine div_le_div_of_nonneg_right ?_ hq.le
  have he : (z * a).re - p * (z * b).re = (z * (a - (p : ℂ) * b)).re := by
    rw [mul_sub, mul_left_comm z (p : ℂ), Complex.sub_re, Complex.re_ofReal_mul]
  rw [he, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hz, one_mul]; exact h)

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem small_error [Finite K] {m : ℕ} (hm : m ≠ 0) (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C * ρ ^ (m * n) / Q ^ (m * n)) atTop (𝓝 0) := by
  have hq : 1 < Q := by exact_mod_cast Finite.one_lt_card
  have hp : 0 < Q := by linarith
  have hs : ρ < Q := by nlinarith [rho_sq K]
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ ρ / Q by positivity) ((div_lt_one hp).mpr hs)
  have hm' : Tendsto (fun n ↦ m * n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hm))
      tendsto_id
  have ht := (he.comp hm').const_mul C
  rw [mul_zero] at ht
  simpa only [Function.comp_def, id, div_pow, mul_div_assoc] using ht

variable {Z : WeilSheaf K 2 (gmScheme K)} {C : ℝ}

theorem cancel (hd : SimplePure ι D) {a : Kˣ} (ha : Drop D a.val)
    (hz : Z.IsPunctuallyPureOfWeight ι 0)
    (hc : ∀ n : ℕ, n ≠ 0 → ∀ t : (L n)ˣ,
      ‖corr ι D n t - (Q : ℂ) ^ n * ι (Z.traceFunction n (gmPoint K n t))‖ ≤ C * ρ ^ n)
    {m : ℕ} (hm : m ≠ 0) (x : (L m)ˣ) (hx : fullAt D (locus (moved a x))) :
    spectrum Z x = 0 := by
  apply zero_spectrum (unit_spectrum hz x)
  intro v hv
  obtain ⟨f, hf, he⟩ := transported hd ha hm x hx hv
  apply hf.of_diff
  refine squeeze_zero_norm' ?_ (small_error (K := K) hm C)
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨y, hy, hf'⟩ := he n hn.ne'
  rw [spectrum_power Z x y hy, hf']
  have hq : 0 < Q := Nat.cast_pos.mpr Nat.card_pos
  refine phase_error (by positivity) (by rw [norm_pow, hv, one_pow]) ?_
  rw [Complex.ofReal_pow]
  exact hc _ (mul_ne_zero hm hn.ne') y

/-- One nonzero rational drop suffices for the fourth moment bound. -/
theorem bound (hd : SimplePure ι D) {a : Kˣ} (ha : Drop D a.val) : EnergyBound ι D := by
  obtain ⟨Z, hz, C, hc⟩ := model hd
  refine energy_of_good hd a (C := C) fun m hm x hx ↦ ?_
  have h := hc m hm x
  have he : Z.traceFunction m (gmPoint K m x) = 0 := by
    have he := congrArg (fun s ↦ psum s 1) (cancel hd ha hz hc hm x hx)
    change psum (spectrum Z x) 1 = psum 0 1 at he
    rw [spectrum, psum_dilate, mul_one, psum_roots] at he
    rw [traceFunction_eq_trace]
    exact he
  simpa only [he, map_zero, mul_zero, sub_zero] using h

theorem joint (hq : Fintype.card K % 4 = 1) :
    (Vertex.left (ι := ι) hq).Joint (Vertex.right hq) := by
  refine joint_of_energy hq fun x ↦ ?_
  obtain ⟨a, _, ha, _, _, hd, _⟩ := x.marked.protected
  exact bound x.pure (a := Units.mk0 a ha) hd

end Correlation

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
