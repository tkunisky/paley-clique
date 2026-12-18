/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceOrbits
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
import Mathlib.Tactic

/-!
Recovering the number of roots above a 2-adic norm threshold.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

open Filter Topology

local notation "E" => PadicAlgCl 2

/-- A power sum up to terms that tend to zero 2-adically.
The value at degree zero ignores precisely the latter terms. -/
def Projected (f : ℕ → E) (c : E) : Prop :=
  ∃ g : ℕ → E, Recurrent g ∧ g 0 = c ∧ Tendsto (fun n ↦ f n - g n) atTop (𝓝 0)

namespace Projected

variable {f g : ℕ → E} {c d : E}

theorem recurrent (hf : Recurrent f) : Projected f (f 0) :=
  ⟨f, hf, rfl, by simp⟩

theorem small (hf : Tendsto f atTop (𝓝 0)) : Projected f 0 :=
  ⟨_, Series.zero, rfl, by simp [hf]⟩

theorem add (hf : Projected f c) (hg : Projected g d) :
    Projected (fun n ↦ f n + g n) (c + d) := by
  obtain ⟨a, ha, rfl, ea⟩ := hf
  obtain ⟨b, hb, rfl, eb⟩ := hg
  refine ⟨_, ha.add hb, rfl, ?_⟩
  simpa only [zero_add, add_sub_add_comm] using ea.add eb

theorem sub (hf : Projected f c) (hg : Projected g d) :
    Projected (fun n ↦ f n - g n) (c - d) := by
  obtain ⟨a, ha, rfl, ea⟩ := hf
  obtain ⟨b, hb, rfl, eb⟩ := hg
  refine ⟨_, ha.sub hb, rfl, ?_⟩
  simpa only [sub_zero, sub_sub_sub_comm] using ea.sub eb

theorem scale (hf : Projected f c) (w : E) :
    Projected (fun n ↦ w * f n) (w * c) := by
  obtain ⟨a, ha, rfl, ea⟩ := hf
  refine ⟨_, Series.scale ha w, rfl, ?_⟩
  simpa only [mul_zero, mul_sub] using ea.const_mul w

theorem zero (hf : Projected f c)
    (h : ∀ m k : ℕ, k ≠ 0 → ((2 : E) ^ (m + 1))⁻¹ * f (2 ^ (m + 1) * k) ∈ ball) :
    c = 0 := by
  obtain ⟨a, ha, rfl, ea⟩ := hf
  have hs : Series ball a := ha
  have hh (m : ℕ) : ‖a 0‖ ≤ ‖(2 : E)‖ ^ m := by
    have hp := pow_pos (norm_pos_iff.mpr (two_ne_zero (α := E))) m
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ea.norm.eventually
      (gt_mem_nhds (show ‖(0 : E)‖ < ‖(2 : E)‖ ^ m by simp)))
    let M := N + m
    have he (k : ℕ) (hk : k ≠ 0) :
        ((2 : E) ^ m)⁻¹ * a (2 ^ (M + 1) * k) ∈ ball := by
      let n := 2 ^ (M + 1) * k
      have hn : N ≤ n := le_trans (show N ≤ 2 ^ (M + 1) by
        have := Nat.lt_two_pow_self (n := M + 1)
        omega) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk))
      have ha : ((2 : E) ^ m)⁻¹ * (f n - a n) ∈ ball := by
        change ‖_‖ ≤ (1 : ℝ)
        rw [norm_mul, norm_inv, norm_pow, inv_mul_le_iff₀ hp, mul_one]
        exact (hN n hn).le
      have hf : ((2 : E) ^ m)⁻¹ * f n ∈ ball := by
        have hu := ball.mul_mem (ball.pow_mem (natCast_mem ball 2) (N + 1)) (h M k hk)
        rw [Nat.cast_ofNat, show (2 : E) ^ (M + 1) = 2 ^ (N + 1) * 2 ^ m by
            rw [← pow_add, show M + 1 = (N + 1) + m by omega], mul_inv,
          ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : E) ^ (N + 1) ≠ 0),
          one_mul] at hu
        exact hu
      simpa only [mul_sub, sub_sub_cancel] using ball.sub_mem hf ha
    have hb := ((hs.dilate (2 ^ (M + 1))).scale (((2 : E) ^ m)⁻¹)).at_zero ball.toAddSubgroup
      (fun _ hx _ hy ↦ ball.mul_mem hx hy) he
    change ‖((2 : E) ^ m)⁻¹ * a (_ * 0)‖ ≤ 1 at hb
    rwa [mul_zero, norm_mul, norm_inv, norm_pow, inv_mul_le_iff₀ hp, mul_one] at hb
  by_contra hn
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hn) two_norm
  exact hm.not_ge (hh m)

end Projected

open Classical in
def countHigh (r : ℝ) (s : Multiset E) : ℕ := (s.filter fun x ↦ r ≤ ‖x‖).card

theorem countHigh_add (r : ℝ) (s t : Multiset E) :
    countHigh r (s + t) = countHigh r s + countHigh r t := by
  classical
  simp [countHigh]

theorem countHigh_le (r : ℝ) {s t : Multiset E} (h : s ≤ t) :
    countHigh r s ≤ countHigh r t := by
  obtain ⟨z, rfl⟩ := exists_add_of_le h
  rw [countHigh_add]
  exact Nat.le_add_right _ _

theorem countHigh_all (r : ℝ) {s : Multiset E} (h : ∀ x ∈ s, r ≤ ‖x‖) :
    countHigh r s = s.card := by
  classical
  rw [countHigh, Multiset.filter_eq_self.mpr h]

theorem countHigh_zero (r : ℝ) {s : Multiset E} (h : ∀ x ∈ s, ¬ r ≤ ‖x‖) :
    countHigh r s = 0 := by
  classical
  rw [countHigh, Multiset.filter_eq_nil.mpr h, Multiset.card_zero]

theorem projected_power (u : Eˣ) (x : E) :
    Projected (fun n : ℕ ↦ (u : E)⁻¹ ^ n * x ^ n)
      (countHigh ‖(u : E)‖ {x}) := by
  have hu := norm_pos_iff.mpr u.ne_zero
  simp only [← mul_pow]
  by_cases h : ‖(u : E)‖ ≤ ‖x‖
  · rw [countHigh_all _ (fun z hz ↦ (Multiset.mem_singleton.mp hz).symm ▸ h),
      Multiset.card_singleton, Nat.cast_one]
    have h₀ := norm_pos_iff.mp (hu.trans_le h)
    have hi : ((u : E)⁻¹ * x)⁻¹ ∈ ball := by
      change ‖_‖ ≤ (1 : ℝ)
      rw [norm_inv, norm_mul, norm_inv, inv_le_one₀ (by positivity),
        le_inv_mul_iff₀ hu, mul_one]
      exact h
    simpa only [one_mul, pow_zero] using Projected.recurrent
      (f := fun n ↦ 1 * ((u : E)⁻¹ * x) ^ n)
      (Series.term 1 (mul_ne_zero (inv_ne_zero u.ne_zero) h₀) hi)
  rw [countHigh_zero _ (fun z hz ↦ (Multiset.mem_singleton.mp hz).symm ▸ h), Nat.cast_zero]
  refine Projected.small (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_)
  rwa [norm_mul, norm_inv, inv_mul_lt_iff₀ hu, mul_one, ← not_le]

theorem projected_sum (u : Eˣ) (s : Multiset E) :
    Projected (fun n ↦ (u : E)⁻¹ ^ n * psum s n) (countHigh ‖(u : E)‖ s) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [psum, Multiset.map_zero, Multiset.sum_zero, mul_zero, countHigh,
      Multiset.filter_zero, Multiset.card_zero, Nat.cast_zero]
    exact Projected.small tendsto_const_nhds
  | cons x s ih =>
    rw [← Multiset.singleton_add, countHigh_add, Nat.cast_add]
    simp only [psum_add, show ∀ n, psum {x} n = x ^ n from fun n ↦ by simp [psum], mul_add]
    exact (projected_power u x).add ih

theorem projected_adjustment (u b : Eˣ) (hb : ‖(b : E)‖ = 1) (s : Multiset E) :
    Projected (fun n ↦ (u : E)⁻¹ ^ n * ((1 - 3 * ((b : E) ^ n) ^ 2) * psum s n))
      (-(2 : E) * countHigh ‖(u : E)‖ s) := by
  have he := (projected_sum u s).sub ((projected_sum (u * (b ^ 2)⁻¹) s).scale 3)
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    norm_mul, norm_inv, norm_pow, hb, one_pow, inv_one, mul_one, mul_inv, inv_inv,
    mul_pow, pow_right_comm (b : E) 2] at he
  convert he using 1
  · ext n
    ring
  ring

theorem countHigh_power (r : ℝ) (hr : 0 ≤ r) (s : Multiset E) {n : ℕ} (hn : n ≠ 0) :
    countHigh (r ^ n) (s.map (· ^ n)) = countHigh r s := by
  classical
  simp only [countHigh, Multiset.filter_map, Function.comp_def, norm_pow,
    Multiset.card_map]
  congr 1
  refine Multiset.filter_congr ?_
  intro x _
  exact pow_le_pow_iff_left₀ hr (norm_nonneg _) hn

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
