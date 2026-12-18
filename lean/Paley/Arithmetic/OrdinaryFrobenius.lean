/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryExactSpectrum
public import Paley.Arithmetic.MellinConferenceSpectrum
import Mathlib.Tactic

/-!
# The two weight shifts on a tensor product with a unipotent block

If the two outer lines have weights minus one and one, the second contributes
only for strictly negative weights of the input. Duality excludes any missing
negative-weight eigenvalues.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section
local notation "E" => PadicAlgCl 2

open MellinByConference.Curve

variable {ι : E →+* ℂ} {A T D : FrobeniusModule.{1} E} {a b : E}

theorem spectrum_smul (A : FrobeniusModule.{1} E) (ha : a ≠ 0) :
    (a • A.frobeniusEnd).charpoly.roots = (rootsOf A).map (a * ·) := by
  have hn : 0 ∉ (a • A.frobeniusEnd).charpoly.roots := by
    apply LinearMap.zero_notMem_roots_charpoly
    rw [LinearMap.det_smul]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha)).mul
      (LinearEquiv.isUnit_det' A.frobenius)
  apply psum_ext hn (scaled_ne_zero ha (roots_nonzero A))
  intro n _
  rw [psum_mul]
  unfold psum rootsOf
  rw [← LinearMap.trace_pow_eq_sum_pow_roots_charpoly,
    ← LinearMap.trace_pow_eq_sum_pow_roots_charpoly, smul_pow, map_smul, smul_eq_mul]

def Bounded (ι : E →+* ℂ) (T : FrobeniusModule.{1} E) := ∀ z ∈ rootsOf T, ‖ι z‖ ≤ 1

theorem filter_image (ha : ‖ι a‖ < 1) (ht : Bounded ι T) (hd : Bounded ι D)
    {s t : Multiset E} (hs : s ≤ (rootsOf T).map (a * ·))
    (he : rootsOf A = s + t) (hu : t ≤ (rootsOf D).map (·⁻¹)) :
    lower ι (rootsOf A) = s := by
  rw [he, lower, Multiset.filter_add]
  have ep : ∀ z ∈ s, ‖ι z‖ < 1 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hs hz)
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ht _ hx)).trans_lt ha
  have en : ∀ z ∈ t, ¬ ‖ι z‖ < 1 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hu hz)
    have h : x ≠ 0 := fun e ↦ roots_nonzero D (e ▸ hx)
    rw [map_inv₀, norm_inv, not_lt, one_le_inv₀ (norm_pos_iff.mpr ((map_ne_zero ι).mpr h))]
    exact hd _ hx
  rw [Multiset.filter_eq_self.mpr ep, Multiset.filter_eq_nil.mpr en, add_zero]

/-- The spectral consequence of the local invariant sequence. -/
theorem ordinary_spectrum (ha : a ≠ 0) (hb : b ≠ 0) (hw : ‖ι a‖ < 1)
    (ht : Bounded ι T) (hd : Bounded ι D)
    (u : A.carrier →ₗ[E] T.carrier) (p : T.carrier →ₗ[E] A.carrier)
    (d : A.carrier →ₗ[E] Module.Dual E D.carrier)
    (hi : Function.Injective u) (hk : p.ker = u.range) (hl : d.ker = p.range)
    (eu : ∀ x, T.frobenius (u x) = b • u (A.frobenius x))
    (ep : ∀ y, a • p (T.frobenius y) = A.frobenius (p y))
    (ed : ∀ x z, d (A.frobenius x) (D.frobenius z) = d x z) :
    rootsOf T = (rootsOf A).map (b * ·) + (lower ι (rootsOf A)).map (a⁻¹ * ·) := by
  have e₁ (x) : u ((a * b) • A.frobeniusEnd x) = (a • T.frobeniusEnd) (u x) := by
    change u ((a * b) • A.frobenius x) = a • T.frobenius (u x)
    rw [eu, map_smul, mul_smul]
  have e₂ (y) : p ((a • T.frobeniusEnd) y) = A.frobeniusEnd (p y) := by
    rw [LinearMap.smul_apply, map_smul]
    exact ep y
  have e₃ (x) : d (A.frobeniusEnd x) = D.frobenius.symm.toLinearMap.dualMap (d x) := by
    ext z
    obtain ⟨w, rfl⟩ := D.frobenius.surjective z
    rw [LinearMap.dualMap_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact ed x w
  obtain ⟨s, t, h₁, h₂, h₃⟩ := roots_span _ _ _ u p d hi hk hl _ e₁ e₂ e₃
  rw [spectrum_smul _ ha, spectrum_smul _ (mul_ne_zero ha hb)] at h₁
  rw [LinearMap.charpoly_roots_dualMap_symm] at h₃
  have hs : s ≤ (rootsOf T).map (a * ·) := by rw [h₁]; exact Multiset.le_add_left _ _
  rw [filter_image hw ht hd hs h₂ h₃]
  apply Multiset.map_injective (f := (a * ·)) (mul_right_injective₀ ha)
  simp only [Multiset.map_add, Multiset.map_map, Function.comp_def,
    mul_inv_cancel_left₀ ha, ← mul_assoc, Multiset.map_id']
  exact h₁

end

end Paley.Arithmetic.Ordinary
