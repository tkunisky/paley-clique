/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConstituentBessel
public import Paley.Arithmetic.MellinConvSquareLocalMonodromySeal
public import Paley.Arithmetic.MellinDegreeFourAndOpen
public import Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinDegreeFourAndOpen
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceKatzSealing
import Mathlib.Tactic

/-!
# Orthogonality over the tower of finite fields

Both axes are the actual signed sums at the two quadratic lifts.
The averages use all multiplicative characters, with no omitted characters.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinConstituents.Tower

open Filter Topology Finset FiniteField NecklaceSealing MellinMultConv
open Paley.FreeProb.AmalgamatedCentering

noncomputable section

variable {K : Type} [Field K] [Fintype K]

attribute [local instance] extensionFintype extensionDecidableEq

local notation "q" => Fintype.card K
local notation "L" i:max => galoisExtension K (i + 1)

theorem card (hq : q % 4 = 1) (i : ℕ) : Fintype.card (L i) % 4 = 1 :=
  extension_card hq (Nat.succ_ne_zero i)

/-- A real average over all characters of the extension of degree one plus the index. -/
def mean (K : Type) [Field K] [Fintype K] (i : ℕ) :
    (MulChar (L i) ℂ → ℝ) →ₗ[ℝ] ℝ := by
  classical
  let _ := Fintype.ofFinite (MulChar (L i) ℂ)
  exact
    { toFun := fun f => (Fintype.card (MulChar (L i) ℂ) : ℝ)⁻¹ * ∑ η, f η
      map_add' := by intros; simp [Finset.sum_add_distrib, mul_add]
      map_smul' := by intros; simp [← Finset.mul_sum, mul_left_comm] }

theorem mean_pos (i : ℕ) (f : MulChar (L i) ℂ → ℝ) (hf : ∀ η, 0 ≤ f η) : 0 ≤ mean K i f := by
  classical
  let _ := Fintype.ofFinite (MulChar (L i) ℂ)
  simp only [mean, LinearMap.coe_mk, AddHom.coe_mk]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _)

def signed (hq : q % 4 = 1) (i : ℕ) (η : MulChar (L i) ℂ) : ℝ :=
  (mellinSignedSum (L i) (card hq i) η).re

def twist (K : Type) [Field K] [Fintype K] (i : ℕ) : MulChar (L i) ℂ :=
  MulChar.ringHomComp (quadraticChar (L i)) (Int.castRingHom ℂ)

def axis (hq : q % 4 = 1) (d : ℕ × ℕ) (i : ℕ) (η : MulChar (L i) ℂ) : ℝ :=
  chebUHalf d.1 (signed hq i η) * chebUHalf d.2 (signed hq i (η * twist K i))

theorem limit (hq : q % 4 = 1) (a b : ℕ) :
    Tendsto (fun i => mean K i (axis hq (a, b) i)) atTop
      (𝓝 (if a = 0 ∧ b = 0 then (1 : ℝ) else 0)) := by
  have ht : Tendsto (fun i => tower hq i (leftU a * rightU b)) atTop
      (𝓝 (if a = 0 ∧ b = 0 then (1 : ℝ) else 0)) := by
    by_cases h : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp only [left_zero, right_zero, one_mul, tower_one, and_self, ↓reduceIte]
      exact tendsto_const_nhds
    rw [ite_eq_right h]
    have : Fact (ringChar K ≠ 2) := ⟨Paley.Basic.ringChar_ne_two_of_card_mod_four hq⟩
    obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
    apply tower_zero ι
    by_cases hp : 3 ≤ a + b
    · exact marginalSpectrum_lt_one_unconditional ι hq a b 0 hp
    intro z hz
    refine (marginalSpectrum_through_cubic_axis ι hq a b 0 (by omega)
      (Or.inl (by omega)) z hz).trans_lt ?_
    rw [div_lt_one (by positivity), Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1), one_pow]
    exact_mod_cast Fintype.one_lt_card (α := K)
  refine (ht.comp (tendsto_add_atTop_nat 1)).congr ?_
  intro i
  simp only [Function.comp_apply, tower, dite_eq_right (Nat.succ_ne_zero i)]
  rfl

private theorem product (hq : q % 4 = 1) (a b c d i : ℕ) :
    axis hq (a, b) i * axis hq (c, d) i =
      ∑ j ∈ range (min a c + 1), ∑ k ∈ range (min b d + 1),
        axis hq (a + c - 2 * j, b + d - 2 * k) i := by
  funext η
  simp only [Pi.mul_apply, axis, Finset.sum_apply]
  rw [mul_mul_mul_comm, chebUHalf_mul_eq_sum, chebUHalf_mul_eq_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem zero_term (a c : ℕ) :
    (∑ j ∈ range (min a c + 1), if a + c - 2 * j = 0 then (1 : ℝ) else 0) =
      if a = c then 1 else 0 := by
  by_cases h : a = c
  · subst c
    simp only [min_self, ↓reduceIte]
    rw [sum_eq_single a]
    · simp [show a + a - 2 * a = 0 by omega]
    · intro j hj hne
      rw [mem_range] at hj
      exact ite_eq_right (by omega)
    · simp
  rw [ite_eq_right h]
  exact sum_eq_zero fun j hj => by
    rw [mem_range] at hj
    exact ite_eq_right (by omega)

/-- Joint orthonormality with respect to the full character average. -/
theorem ortho (hq : q % 4 = 1) (u v : ℕ × ℕ) :
    Tendsto (fun i => mean K i (axis hq u i * axis hq v i)) atTop
      (𝓝 (if u = v then (1 : ℝ) else 0)) := by
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  simp only [product, map_sum]
  have ht := tendsto_finsetSum (range (min a c + 1)) fun j _ =>
    tendsto_finsetSum (range (min b d + 1)) fun k _ =>
      limit hq (a + c - 2 * j) (b + d - 2 * k)
  convert ht using 2
  simp only [Prod.mk.injEq]
  have aux (j : ℕ) :
      (∑ k ∈ range (min b d + 1),
        if a + c - 2 * j = 0 ∧ b + d - 2 * k = 0 then (1 : ℝ) else 0) =
      if a + c - 2 * j = 0 ∧ b = d then 1 else 0 := by
    by_cases he : a + c - 2 * j = 0
    · simpa [he] using zero_term b d
    · simp [he]
  simp_rw [aux]
  by_cases he : b = d
  · simpa [he] using (zero_term a c).symm
  · simp [he]

/-- The tower of the actual signed Legendre sums, including both lifts. -/
def samples (hq : q % 4 = 1) : Samples (fun n => MulChar (L n) ℂ) where
  avg := mean K
  positive := mean_pos
  basis := axis hq
  ortho := ortho hq

theorem coefficients (hq : q % 4 = 1)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (Y : ∀ n, MulChar (L n) ℂ → ℝ) {C : ℝ}
    (hb : ∀ᶠ n in l, mean K n (Y n * Y n) ≤ C)
    (d : ℕ → ℕ × ℕ) (hd : Function.Injective d)
    (c : ℕ → ℤ) (hc : ∀ i, Tendsto (fun n => mean K n (axis hq (d i) n * Y n)) l
      (𝓝 (c i : ℝ))) :
    ∃ N, ∀ i ≥ N, c i = 0 := by
  obtain ⟨M, hM⟩ := exists_int_gt C
  refine Action.finite_support (C := M) fun n => ?_
  have h := ((samples hq).bessel d hd hl Y hb (fun i => c i) hc (range n)).trans hM.le
  exact_mod_cast h

end

end Paley.Arithmetic.MellinConstituents.Tower
