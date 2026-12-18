/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryInertiaAverage
public import Mathlib.RepresentationTheory.Invariants
import Mathlib.Tactic

/-!
# Coordinates on a two-dimensional unipotent representation

An invariant vector and an invariant linear form determine the flag.
We need a nontrivial inertia action, but no choice of generator of tame inertia.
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

structure Block (χ : Representation E G L) where
  u : L
  v : L
  p : Dual E L
  r : Dual E L
  pu : p u = 0
  pv : p v = 1
  ru : r u = 1
  rv : r v = 0
  fix : ∀ g, χ g u = u
  cov : ∀ g z, p (χ g z) = p z
  expand : ∀ z, z = r z • u + p z • v
  moves : ∃ g, χ g v ≠ v

theorem block_exists [FiniteDimensional E L] (hr : finrank E L = 2)
    (hi : finrank E χ.invariants = 1)
    {u : L} (hu : u ≠ 0) (hf : ∀ g, χ g u = u)
    {p : Dual E L} (hp : p ≠ 0) (hc : ∀ g z, p (χ g z) = p z) (he : p u = 0) :
    ∃ B : Block χ, B.u = u ∧ B.p = p := by
  have hs := LinearMap.surjective_of_ne_zero hp
  obtain ⟨v, hv⟩ := hs 1
  obtain ⟨r', hr'⟩ := Projective.exists_dual_eq_one E hu
  let r := r' - r' v • p
  have h₁ : r u = 1 := by simp [r, he, hr']
  have h₀ : r v = 0 := by simp [r, hv]
  have hk : p.ker = E ∙ u := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr he
    have h := p.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self, hr] at h
    rw [finrank_span_singleton hu]
    omega
  have hex (z : L) : z = r z • u + p z • v := by
    have hz : z - p z • v ∈ p.ker := by simp [hv]
    rw [hk, Submodule.mem_span_singleton] at hz
    obtain ⟨c, h⟩ := hz
    have eh := congrArg r h
    simp only [map_smul, map_sub, h₁, h₀, smul_eq_mul, mul_one, mul_zero, sub_zero] at eh
    rw [← eh, h, sub_add_cancel]
  refine ⟨⟨u, v, p, r, he, hv, h₁, h₀, hf, hc, hex, ?_⟩, rfl, rfl⟩
  by_contra! h
  have ht : χ.invariants = ⊤ := by
    apply top_unique
    intro z _ g
    change χ g z = z
    conv_lhs => rw [hex z, map_add, map_smul, map_smul, hf, h]
    exact (hex z).symm
  rw [ht, finrank_top, hr] at hi
  contradiction

namespace Block

variable (B : Block χ)

def shift (g : G) := B.r (χ g B.v)

theorem upper (g : G) : χ g B.v = B.v + B.shift g • B.u := by
  simpa only [shift, B.cov, B.pv, one_smul, add_comm B.v] using B.expand (χ g B.v)

theorem moves_shift : ∃ g, B.shift g ≠ 0 := by
  obtain ⟨g, h⟩ := B.moves
  exact ⟨g, fun hg ↦ h (by rw [B.upper, hg, zero_smul, add_zero])⟩

theorem add_shift (g h : G) : B.shift (g * h) = B.shift g + B.shift h := by
  change B.r (χ (g * h) B.v) = _
  rw [map_mul, mul_apply_eq_comp, B.upper h, map_add, map_smul, B.fix,
    map_add, map_smul, B.ru, smul_eq_mul, mul_one]
  rfl

theorem apply_r (g : G) (z : L) : B.r (χ g z) = B.r z + B.p z * B.shift g := by
  conv_lhs => rw [B.expand z]
  rw [map_add, map_smul, B.fix, map_smul, map_add, map_smul, map_smul, B.ru,
    smul_eq_mul, mul_one, smul_eq_mul]
  rfl

theorem apply_p (g : G) (z : L) : B.p (χ g z) = B.p z := B.cov _ _

end Block

end

end Paley.Arithmetic.Ordinary
