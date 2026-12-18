/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryInvariantMaps
public import Paley.Arithmetic.OrdinaryFrobenius
import Mathlib.Tactic

/-!
# The local invariant sequence with Frobenius

The tensor product is represented as homomorphisms out of the rank-two block.
The line and the dual line give the two scalar factors.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section
local notation "E" => PadicAlgCl 2

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module E V]
  {ρ : Representation E G V}

variable {L : Type*} [AddCommGroup L] [Module E L] {χ : Representation E G L}
open Module

open MellinByConference.Curve
variable {ι : E →+* ℂ} {A T D : FrobeniusModule.{1} E} {a b : E}
variable {I : Subgroup G} {Φ : G}
local notation "R" => (ρ.comp I.subtype : Representation E I V)
local notation "C" => (χ.comp I.subtype : Representation E I L)

def At (ρ : Representation E G V) (I : Subgroup G) (Φ : G)
    (A : FrobeniusModule.{1} E) : Prop :=
  ∃ e : A.carrier ≃ₗ[E] Representation.invariants (ρ.comp I.subtype),
    ∀ v, (e (A.frobenius v)).val = ρ Φ (e v).val

theorem roots_one (A : FrobeniusModule.{1} E) (he : rootsOf A = {a}) :
    finrank E A.carrier = 1 ∧ a ≠ 0 ∧ ∃ z : A.carrier, z ≠ 0 ∧ A.frobenius z = a • z := by
  have hcard := congrArg Multiset.card he
  unfold rootsOf at hcard
  rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _),
    LinearMap.charpoly_natDegree] at hcard
  have ha : a ∈ rootsOf A := by rw [he]; simp
  refine ⟨?_, fun h ↦ roots_nonzero A (h ▸ ha), ?_⟩
  · simpa using hcard
  have hv := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    ((Polynomial.mem_roots A.frobeniusEnd.charpoly_monic.ne_zero).mp ha)
  obtain ⟨z, hz, hn⟩ := hv.exists_hasEigenvector
  exact ⟨z, hn, Module.End.mem_eigenspace_iff.mp hz⟩

theorem At.block [FiniteDimensional E L] {U W : FrobeniusModule.{1} E}
    (hχ : At χ I Φ U) (hχ' : At χ.dual I Φ W)
    (h₂ : finrank E L = 2) (hu : rootsOf U = {a}) (hw : rootsOf W = {b})
    (hab : a * b ≠ 1) :
    ∃ B : Block (χ.comp I.subtype), χ Φ B.u = a • B.u ∧ χ.dual Φ B.p = b • B.p := by
  obtain ⟨e, he⟩ := hχ
  obtain ⟨f, hf⟩ := hχ'
  obtain ⟨hr, -, x, hx, ex⟩ := roots_one U hu
  obtain ⟨-, -, y, hy, ey⟩ := roots_one W hw
  let u := (e x).val
  let p := (f y).val
  have hn : u ≠ 0 := fun h ↦ e.map_ne_zero_iff.mpr hx (Subtype.ext h)
  have hq : p ≠ 0 := fun h ↦ f.map_ne_zero_iff.mpr hy (Subtype.ext h)
  have eu : χ Φ u = a • u := by unfold u; rw [← he, ex, map_smul]; rfl
  have ep : χ.dual Φ p = b • p := by unfold p; rw [← hf, ey, map_smul]; rfl
  have hp : p u = 0 := by
    have h : (χ.dual Φ p) (χ Φ u) = p u := by
      change p (χ Φ⁻¹ (χ Φ u)) = _
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [ep, eu, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_comm b] at h
    by_contra hn'
    exact hab (mul_right_cancel₀ hn' (h.trans (one_mul _).symm))
  have hh : p ∈ Representation.invariants (Representation.dual (χ.comp I.subtype)) := (f y).property
  obtain ⟨B, hB, hP⟩ := block_exists (χ := χ.comp I.subtype) h₂
    (e.finrank_eq.symm.trans hr) hn (fun g ↦ (e x).property g) hq ((fixed_dual_iff _).mp hh) hp
  exact ⟨B, hB.symm ▸ eu, hP.symm ▸ ep⟩

theorem At.spectrum [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace I] [ZeroDimensionalSpace I] [FiniteDimensional E V]
    (hs : SmallInertia I) (hc : ContinuousAction (χ.comp I.subtype))
    (hr : ContinuousAction (ρ.comp I.subtype)) (B : Block (χ.comp I.subtype))
    (hu : χ Φ B.u = a • B.u) (hp : χ.dual Φ B.p = b • B.p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hw : ‖ι a‖ < 1)
    (hA : At ρ I Φ A) (hD : At ρ.dual I Φ D) (hT : At (χ.linHom ρ) I Φ T)
    (ht : Bounded ι T) (hd : Bounded ι D) :
    rootsOf T = (rootsOf A).map (b * ·) + (lower ι (rootsOf A)).map (a⁻¹ * ·) := by
  obtain ⟨e, he⟩ := hA
  obtain ⟨f, hf⟩ := hD
  change ∃ k : T.carrier ≃ₗ[E] (Representation.linHom C R).invariants, ∀ v,
    (k (T.frobenius v)).val = χ.linHom ρ Φ (k v).val at hT
  obtain ⟨k, hk⟩ := hT
  let u := k.symm.toLinearMap.comp ((B.inj R).comp e.toLinearMap)
  let p := e.symm.toLinearMap.comp ((B.proj R).comp k.toLinearMap)
  let d := f.toLinearMap.dualMap.comp ((dualPair R).comp e.toLinearMap)
  have hi : Function.Injective u := k.symm.injective.comp
    ((B.injective R).comp e.injective)
  have h₁ : p.ker = u.range := by
    ext w
    change e.symm (B.proj R (k w)) = 0 ↔ ∃ z, k.symm (B.inj R (e z)) = w
    rw [e.symm.map_eq_zero_iff, ← LinearMap.mem_ker, B.ker_proj]
    simp only [LinearMap.mem_range, LinearEquiv.symm_apply_eq]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨e.symm x, by rw [e.apply_symm_apply]; exact hx⟩,
      fun ⟨z, hz⟩ ↦ ⟨e z, hz⟩⟩
  have h₂ : d.ker = p.range := by
    ext x
    change d x = 0 ↔ ∃ w, e.symm (B.proj R (k w)) = x
    have hel : d x = 0 ↔ (dualPair R) (e x) = 0 := by
      constructor
      · intro h
        ext t
        obtain ⟨z, rfl⟩ := f.surjective t
        exact LinearMap.congr_fun h z
      intro h
      exact (congrArg f.toLinearMap.dualMap h).trans (map_zero _)
    rw [hel, ← LinearMap.mem_ker, B.ker_pair R hs hr hc]
    simp only [LinearMap.mem_range, LinearEquiv.symm_apply_eq]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨k.symm w, by rw [k.apply_symm_apply]; exact hw⟩,
      fun ⟨w, hw⟩ ↦ ⟨k w, hw⟩⟩
  refine ordinary_spectrum ha hb hw ht hd u p d hi h₁ h₂ ?_ ?_ ?_
  · intro x
    apply k.injective
    apply Subtype.ext
    have ku (x) : k (u x) = B.inj R (e x) := k.apply_symm_apply _
    rw [hk, map_smul, ku, ku]
    ext z
    change ρ Φ (B.p (χ Φ⁻¹ z) • (e x).val) = b • (B.p z • (e (A.frobenius x)).val)
    have ez : B.p (χ Φ⁻¹ z) = b * B.p z := LinearMap.congr_fun hp z
    rw [ez, he, map_smul, mul_smul]
  · intro w
    apply e.injective
    apply Subtype.ext
    have ep (w) : e (p w) = B.proj R (k w) := e.apply_symm_apply _
    rw [map_smul, he, ep, ep]
    change a • (k (T.frobenius w)).val B.u = ρ Φ ((k w).val B.u)
    rw [hk, Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ← map_smul, ← map_smul, ← map_smul, ← hu, ← mul_apply_eq_comp, ← map_mul,
      inv_mul_cancel, map_one, one_apply_eq_self]
  intro x z
  change (f (D.frobenius z)).val (e (A.frobenius x)).val = (f z).val (e x).val
  rw [he, hf]
  change (f z).val (ρ Φ⁻¹ (ρ Φ _)) = _
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

theorem At.bad [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace I] [ZeroDimensionalSpace I] [FiniteDimensional E V] [FiniteDimensional E L]
    {U W : FrobeniusModule.{1} E} (hs : SmallInertia I)
    (hc : ContinuousAction (χ.comp I.subtype)) (hr : ContinuousAction (ρ.comp I.subtype))
    (hχ : At χ I Φ U) (hχ' : At χ.dual I Φ W)
    (h₂ : finrank E L = 2) (hu : rootsOf U = {a}) (hw : rootsOf W = {a})
    (hl : ‖ι a‖ < 1) (hA : At ρ I Φ A) (hD : At ρ.dual I Φ D) (hT : At (χ.linHom ρ) I Φ T)
    (ht : Bounded ι T) (hd : Bounded ι D) :
    rootsOf T = (rootsOf A).map (a * ·) + (lower ι (rootsOf A)).map (a⁻¹ * ·) := by
  have ha := (roots_one U hu).2.1
  have hne : a * a ≠ 1 := by
    intro h
    have hx := (mul_le_of_le_one_right (norm_nonneg (ι a)) hl.le).trans_lt hl
    rw [← norm_mul, ← map_mul, h, map_one, norm_one] at hx
    exact lt_irrefl _ hx
  obtain ⟨B, hf, hg⟩ := hχ.block hχ' h₂ hu hw hne
  exact At.spectrum hs hc hr B hf hg ha ha hl hA hD hT ht hd

end

end Paley.Arithmetic.Ordinary
