/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryBlock
import Mathlib.Tactic

/-!
# The maps on inertia invariants for the tensor with a block

Write the tensor with the dual of a block as a space of homomorphisms.
Evaluate on the fixed vector to obtain the projection.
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

theorem fixed_hom_iff (f : L →ₗ[E] V) : f ∈ (χ.linHom ρ).invariants ↔
    ∀ g z, ρ g (f z) = f (χ g z) := by
  constructor
  · intro h g z
    have e := LinearMap.congr_fun (Representation.mem_invariants _ _ |>.mp h g) (χ g z)
    rwa [Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at e
  intro h
  apply (Representation.mem_invariants _ _).mpr
  intro g
  ext z
  rw [Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, h,
    ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

theorem fixed_dual_iff (p : Dual E V) :
    p ∈ ρ.dual.invariants ↔ ∀ g v, p (ρ g v) = p v := by
  constructor
  · intro h g v
    have e := LinearMap.congr_fun (Representation.mem_invariants _ _ |>.mp h g⁻¹) v
    change p (ρ g⁻¹⁻¹ v) = _ at e
    rwa [inv_inv] at e
  intro h
  apply (Representation.mem_invariants _ _).mpr
  intro g
  ext v
  exact h g⁻¹ v

def dualPair (ρ : Representation E G V) :
    ρ.invariants →ₗ[E] Module.Dual E ρ.dual.invariants :=
  ρ.dual.invariants.subtype.dualMap.comp ((Dual.eval E V).comp ρ.invariants.subtype)

namespace Block

variable (B : Block χ) (ρ : Representation E G V)

def inj : ρ.invariants →ₗ[E] (χ.linHom ρ).invariants where
  toFun x := ⟨B.p.smulRight x.val, by
    apply (fixed_hom_iff _).mpr
    intro g z
    rw [LinearMap.smulRight_apply, map_smul, LinearMap.smulRight_apply, B.cov,
      show ρ g x.val = x.val from x.property g]⟩
  map_add' x y := by
    apply Subtype.ext
    ext z
    simp [smul_add]
  map_smul' k x := by
    apply Subtype.ext
    ext z
    simp [smul_comm (B.p z) k]

def proj : (χ.linHom ρ).invariants →ₗ[E] ρ.invariants where
  toFun f := ⟨f.val B.u, by
    apply (Representation.mem_invariants _ _).mpr
    intro g
    rw [(fixed_hom_iff _).mp f.property, B.fix]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective : Function.Injective (B.inj ρ) := by
  intro x y h
  have e := LinearMap.congr_fun (congrArg Subtype.val h) B.v
  change B.p B.v • x.val = B.p B.v • y.val at e
  rw [B.pv, one_smul, one_smul] at e
  exact Subtype.ext e

theorem ker_proj : (B.proj ρ).ker = (B.inj ρ).range := by
  ext f
  constructor
  · intro h
    have hu : f.val B.u = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp h)
    have hf := (fixed_hom_iff _).mp f.property
    have hv : f.val B.v ∈ ρ.invariants := by
      apply (Representation.mem_invariants _ _).mpr
      intro g
      rw [hf, B.upper, map_add, map_smul, hu, smul_zero, add_zero]
    refine ⟨⟨_, hv⟩, ?_⟩
    apply Subtype.ext
    ext z
    change B.p z • f.val B.v = f.val z
    conv_rhs => rw [B.expand z, map_add, map_smul, map_smul, hu, smul_zero, zero_add]
  rintro ⟨x, rfl⟩
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change B.p B.u • x.val = 0
  rw [B.pu, zero_smul]

theorem shifted (f : (χ.linHom ρ).invariants) (g : G) :
    ρ g (f.val B.v) = f.val B.v + B.shift g • f.val B.u := by
  rw [(fixed_hom_iff _).mp f.property, B.upper, map_add, map_smul]

theorem onto (x : ρ.invariants) (w : V)
    (hw : ∀ g, ρ g w = w + B.shift g • x.val) : x ∈ (B.proj ρ).range := by
  let f := B.r.smulRight x.val + B.p.smulRight w
  have hf : f ∈ (χ.linHom ρ).invariants := by
    apply (fixed_hom_iff _).mpr
    intro g z
    simp only [f, LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul, hw,
      show ρ g x.val = x.val from x.property g, B.apply_r, B.cov, smul_add, add_smul, mul_smul]
    abel
  refine ⟨⟨f, hf⟩, ?_⟩
  apply Subtype.ext
  change f B.u = x.val
  simp [f, B.ru, B.pu]

theorem ker_pair [FiniteDimensional E V] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ZeroDimensionalSpace G] (hs : SmallInertia G) (hr : ContinuousAction ρ)
    (hc : ContinuousAction χ) : (dualPair ρ).ker = (B.proj ρ).range := by
  ext x
  constructor
  · intro h
    have he : ∀ p : Dual E V, (∀ t v, p (ρ t v) = p v) → p x.val = 0 := by
      intro p hp
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp h) ⟨p, (fixed_dual_iff _).mpr hp⟩
    obtain ⟨v, hv⟩ := hs.lift hr B.add_shift (hc B.r B.v) B.moves_shift x.val
      (fun g ↦ x.property g) he
    exact B.onto ρ x v hv
  rintro ⟨f, rfl⟩
  apply LinearMap.mem_ker.mpr
  ext p
  change p.val (f.val B.u) = 0
  obtain ⟨g, hg⟩ := B.moves_shift
  have h := (fixed_dual_iff _).mp p.property g (f.val B.v)
  rw [B.shifted, map_add, map_smul, add_eq_left] at h
  exact (smul_eq_zero.mp h).resolve_left hg

end Block

end

end Paley.Arithmetic.Ordinary
