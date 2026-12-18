/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryInertiaValuation
public import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.Tactic

/-!
# Quadratic characters on subgroups of inertia

A character with open kernel factors through a finite Galois group on its image.
A normal basis then produces a nonzero vector with the prescribed action.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section

open Topology Filter

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- An additive character with values in the group of order two. -/
structure Binary (G : Type*) [Group G] [TopologicalSpace G] where
  val : G → ZMod 2
  mul : ∀ g h, val (g * h) = val g + val h
  small : ∀ᶠ g in 𝓝 (1 : G), val g = 0

theorem Binary.one (d : Binary G) : d.val 1 = 0 := by
  simpa using (d.mul 1 1).symm

/-- Detect all binary characters with any single element detected by one of them. -/
def OneSign (G : Type*) [Group G] [TopologicalSpace G] :=
  ∀ (d e : Binary G) (g : G), d.val g ≠ 0 → e.val g = 0 → ∀ h, e.val h = 0

section NormalBasis

variable {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

omit [TopologicalSpace G] in
theorem sign_in_field (f : G →* Gal(L/F)) (d : G → ZMod 2)
    (hd : ∀ g h, d (g * h) = d g + d h) (he : ∀ g, f g = 1 → d g = 0) :
    ∃ x : L, x ≠ 0 ∧ ∀ g, f g x = if d g = 0 then x else -x := by
  classical
  obtain ⟨x, hx⟩ := exists_linearIndependent_algEquiv_apply F L
  let H := f.range
  let r : G →* H := f.rangeRestrict
  choose t ht using f.rangeRestrict_surjective
  let c (a : H) : F := if d (t a) = 0 then 1 else -1
  let _ : Fintype H := Fintype.ofFinite _
  let y := ∑ a : H, c a • a.val x
  have hd' (a b : G) (h : f a = f b) : d a = d b := by
    have e := he (a * b⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])
    have e' := he (b * b⁻¹) (by rw [mul_inv_cancel, map_one])
    rw [hd] at e e'
    exact add_right_cancel (e.trans e'.symm)
  have ec (g : G) (a : H) : c (r g * a) = if d g = 0 then c a else -c a := by
    have e : f (t (r g * a)) = f (g * t a) := by
      change (r (t _)).val = (r _).val
      simp only [map_mul, r, ht]
    unfold c
    rw [hd' _ _ e, hd]
    generalize d g = b
    generalize d (t a) = k
    have z : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases z b with rfl | rfl <;> rcases z k with rfl | rfl <;>
      simp [show (1 : ZMod 2) + 1 = 0 by decide]
  refine ⟨y, ?_, fun g ↦ ?_⟩
  · intro h
    have hl := hx.comp (fun a : H ↦ a.val) Subtype.val_injective
    have hc := Fintype.linearIndependent_iff.mp hl c h 1
    simp only [c] at hc
    split at hc <;> simp at hc
  have hy : f g y = ∑ a : H, c a • (r g * a).val x := by
    simp only [y, map_sum, map_smul]
    rfl
  have hr : y = ∑ a : H, c (r g * a) • (r g * a).val x :=
    (Equiv.sum_comp (Equiv.mulLeft (r g)) (fun a : H ↦ c a • a.val x)).symm
  rw [hy]
  split <;> rename_i h <;> rw [hr] <;> simp [ec, h]

end NormalBasis

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Normal F Ω]
  {i : G →* Gal(Ω/F)}

theorem Binary.sign (hi : IsInducing i) (d : Binary G) :
    ∃ x : Ω, x ≠ 0 ∧ ∀ g, i g x = if d.val g = 0 then x else -x := by
  have h : {g | d.val g = 0} ∈ 𝓝 (1 : G) := d.small
  rw [hi.nhds_eq_comap, map_one, Filter.mem_comap] at h
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨L, hf, hn, hl⟩ := (krullTopology_mem_nhds_one_iff_of_normal F Ω s).mp hs
  let f := (AlgEquiv.restrictNormalHom L).comp i
  have he (g : G) (hg : f g = 1) : d.val g = 0 := by
    apply h
    apply hl
    apply (IntermediateField.mem_fixingSubgroup_iff L _).mpr
    intro t ht
    have ht' := AlgEquiv.restrictNormalHom_apply L (i g) ⟨t, ht⟩
    rw [show AlgEquiv.restrictNormalHom L (i g) = 1 from hg] at ht'
    exact ht'.symm
  obtain ⟨x, hx, ex⟩ := sign_in_field f d.val d.mul he
  refine ⟨x, fun e ↦ hx (Subtype.ext e), fun g ↦ ?_⟩
  rw [← AlgEquiv.restrictNormalHom_apply L (i g) x,
    show AlgEquiv.restrictNormalHom L (i g) = f g from rfl, ex]
  split <;> rfl

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
  [Algebra R Ω] [IsScalarTower R F Ω] [Algebra.IsSeparable F Ω]

local notation "D" => integralClosure R Ω

theorem oneSign_of_inertia {P : Ideal D} [P.IsPrime]
    (hp : ∃ r : R, r ≠ 0 ∧ algebraMap R D r ∈ P) (h₂ : (2 : D) ∉ P)
    (hi : IsInducing i) (hm : ∀ g, i g ∈ P.inertia Gal(Ω/F)) : OneSign G := by
  intro d e g hd he h
  by_contra hh
  obtain ⟨x, hx, ex⟩ := d.sign hi
  obtain ⟨y, hy, ey⟩ := e.sign hi
  obtain ⟨a, b, hab, hv⟩ := inertia_relation (F := F) hp h₂ hx hy
  rcases Int.even_or_odd a with ha | ha
  · have hb := hab.resolve_left (Int.not_odd_iff_even.mpr ha)
    apply hv (i h) (hm h)
    simp only [map_mul, map_zpow₀, ex, ey, hh, ↓reduceIte, hb.neg_zpow]
    split <;> simp [ha.neg_zpow]
  apply hv (i g) (hm g)
  simp only [map_mul, map_zpow₀, ex, ey, hd, he, ↓reduceIte, ha.neg_zpow, neg_mul]

/-- Every subgroup of an inertia group inherits the same restriction. -/
def SmallInertia (G : Type*) [Group G] [TopologicalSpace G] :=
  ∀ H : Subgroup G, OneSign H

theorem smallInertia {P : Ideal D} [P.IsPrime]
    (hp : ∃ r : R, r ≠ 0 ∧ algebraMap R D r ∈ P) (h₂ : (2 : D) ∉ P) :
    SmallInertia (P.inertia Gal(Ω/F)) := by
  intro H
  apply oneSign_of_inertia hp h₂ (i := (P.inertia Gal(Ω/F)).subtype.comp H.subtype)
  · exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
  intro g
  exact g.val.property

end

end Paley.Arithmetic.Ordinary
