/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryInertiaAverage
public import WeilConjectures.Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Tactic

/-!
# Eigenvalues in three successive maps

We use a sequence of equivariant maps which is exact at its two interior spaces.
The last map need not be onto. Its image contributes a submultiset of the
eigenvalues of its target.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section
local notation "E" => PadicAlgCl 2

variable {X Y Z : Type*} [AddCommGroup X] [Module E X] [FiniteDimensional E X]
  [AddCommGroup Y] [Module E Y] [FiniteDimensional E Y]
  [AddCommGroup Z] [Module E Z] [FiniteDimensional E Z]

theorem roots_split (f : Module.End E X) (U : Submodule E X) (hU : U ≤ U.comap f) :
    f.charpoly.roots = (f.restrict hU).charpoly.roots + (U.mapQ U f hU).charpoly.roots := by
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ f U hU,
    Polynomial.roots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero
      (LinearMap.charpoly_monic _).ne_zero)]

omit [FiniteDimensional E Y] in
theorem roots_split_map (f : Module.End E X) (g : Module.End E Y) (p : X →ₗ[E] Y)
    (he : ∀ x, p (f x) = g (p x)) :
    ∃ (hk : p.ker ≤ p.ker.comap f) (hr : p.range ≤ p.range.comap g),
    f.charpoly.roots = (f.restrict hk).charpoly.roots + (g.restrict hr).charpoly.roots := by
  have hk : p.ker ≤ p.ker.comap f := by
    intro x hx
    change p (f x) = 0
    rw [he, LinearMap.mem_ker.mp hx, map_zero]
  have hr : p.range ≤ p.range.comap g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, he x⟩
  refine ⟨hk, hr, ?_⟩
  have eq : (p.ker.mapQ p.ker f hk).charpoly = (g.restrict hr).charpoly := by
    refine LinearMap.charpoly_eq_of_comp_eq p.quotKerEquivRange ?_
    ext x
    exact he x
  rw [roots_split f p.ker hk, eq]

theorem roots_span (f : Module.End E X) (g : Module.End E Y) (h : Module.End E Z)
    (u : X →ₗ[E] Y) (p : Y →ₗ[E] X) (d : X →ₗ[E] Z)
    (hu : Function.Injective u) (hp : p.ker = u.range) (hd : d.ker = p.range)
    (a : E) (eu : ∀ x, u (a • f x) = g (u x))
    (ep : ∀ y, p (g y) = f (p y)) (ed : ∀ x, d (f x) = h (d x)) :
    ∃ s t : Multiset E, g.charpoly.roots = (a • f).charpoly.roots + s ∧
      f.charpoly.roots = s + t ∧ t ≤ h.charpoly.roots := by
  obtain ⟨hk, hr, eq⟩ := roots_split_map g f p ep
  obtain ⟨hk', hr', eq'⟩ := roots_split_map f h d ed
  refine ⟨(f.restrict hr).charpoly.roots, (h.restrict hr').charpoly.roots, ?_, ?_, ?_⟩
  · rw [eq]
    have he : (a • f).charpoly = (g.restrict hk).charpoly := by
      refine LinearMap.charpoly_eq_of_comp_eq
        ((LinearEquiv.ofInjective u hu).trans (LinearEquiv.ofEq _ _ hp.symm)) ?_
      ext x
      exact eu x
    rw [he]
  · rw [eq']
    have he : (f.restrict hk').charpoly = (f.restrict hr).charpoly := by
      refine LinearMap.charpoly_eq_of_comp_eq (LinearEquiv.ofEq _ _ hd) ?_
      ext x
      rfl
    rw [he]
  · rw [roots_split h d.range hr']
    exact Multiset.le_add_right _ _

end

end Paley.Arithmetic.Ordinary
