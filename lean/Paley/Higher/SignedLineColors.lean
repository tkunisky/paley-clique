/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedLinePositions

import Mathlib.Tactic

/-!
# Averaging over the 24 labelings of a four-regular tree

The branch test distinguishes an incoming color.
The line test distinguishes an ordered pair of colors.
Averaging supplies their multiplicities without assuming permutation
symmetry of any matrix in the certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

abbrev Label := Equiv.Perm Color

def first : Axis → Color := ![0,1,0,2,1,0]
def second : Axis → Color := ![2,3,1,3,2,3]

def pairAxis (i j : Color) : Axis :=
  !![0,2,0,5; 2,0,4,1; 0,4,0,3; 5,1,3,0] i j

theorem first_ne (a : Axis) : first a ≠ second a := by revert a; decide

theorem pair_axis (a : Axis) : pairAxis (first a) (second a) = a := by revert a; decide

theorem along_iff (a : Axis) (i : Color) : Along a i ↔ i = first a ∨ i = second a := by
  revert a i; decide +kernel

theorem along_pair {i j : Color} (h : i ≠ j) (k : Color) :
    Along (pairAxis i j) k ↔ k = i ∨ k = j := by
  revert i j k; decide +kernel

theorem axis_ext {a b : Axis} (h : ∀ i, Along a i ↔ Along b i) : a = b := by
  simp only [along_iff] at h
  revert a b; decide +kernel

def relabel (σ : Label) (a : Axis) := pairAxis (σ (first a)) (σ (second a))

theorem relabel_along (σ : Label) (a : Axis) (i : Color) :
    Along (relabel σ a) (σ i) ↔ Along a i := by
  rw [relabel, along_pair (σ.injective.ne (first_ne a)), along_iff]
  simp

theorem relabel_pair (σ : Label) {i j : Color} (h : i ≠ j) :
    relabel σ (pairAxis i j) = pairAxis (σ i) (σ j) := by
  apply axis_ext
  intro k
  obtain ⟨k, rfl⟩ := σ.surjective k
  rw [relabel_along, along_pair h, along_pair (σ.injective.ne h)]
  simp

theorem relabel_mul (σ τ : Label) (a : Axis) :
    relabel (σ * τ) a = relabel σ (relabel τ a) := by
  unfold relabel at *
  exact (relabel_pair σ (τ.injective.ne (first_ne a))).symm

def onLines (σ : Label) : Equiv.Perm Axis where
  toFun := relabel σ
  invFun := relabel σ⁻¹
  left_inv a := by rw [← relabel_mul, inv_mul_cancel]; exact pair_axis a
  right_inv a := by rw [← relabel_mul, mul_inv_cancel]; exact pair_axis a

def axis (σ : Label) := pairAxis (σ 0) (σ 1)

theorem axis_along (σ : Label) (i : Color) :
    Along (axis σ) (σ i) ↔ i = 0 ∨ i = 1 := by
  rw [axis, along_pair (σ.injective.ne (by decide : (0 : Color) ≠ 1))]
  simp

theorem axis_mul (σ τ : Label) : axis (σ * τ) = relabel σ (axis τ) :=
  (relabel_pair σ (τ.injective.ne (by decide : (0 : Color) ≠ 1))).symm

theorem axis_surjective (a : Axis) : ∃ σ, axis σ = a := by
  refine ⟨Equiv.swap (first a) 0 * Equiv.swap 1 (Equiv.swap (first a) 0 (second a)), ?_⟩
  revert a; decide +kernel

theorem labels_card : Fintype.card Label = 24 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

theorem label_sum {M : Type*} [AddCommMonoid M] (τ : Label) (f : Label → M) :
    ∑ σ : Label, f (σ * τ) = ∑ σ, f σ :=
  Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ => rfl

theorem scalar_sum (a : ℝ) : ∑ _ : Label, a = 24 * a := by
  simp [labels_card]

theorem sum_branch (f : Color → ℝ) :
    4 * ∑ σ : Label, f (σ 0) = 24 * ∑ i, f i := by
  have he (i : Color) : ∑ σ : Label, f (σ i) = ∑ σ : Label, f (σ 0) := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using
      label_sum (Equiv.swap (0 : Color) i) (fun σ => f (σ 0))
  calc
    _ = ∑ i, ∑ σ : Label, f (σ i) := by simp_rw [he]; simp
    _ = ∑ _σ : Label, ∑ i, f i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun σ _ => Equiv.sum_comp σ f)
    _ = _ := scalar_sum _

theorem sum_axis (f : Axis → ℝ) :
    6 * ∑ σ : Label, f (axis σ) = 24 * ∑ a, f a := by
  have he (a : Axis) : ∑ σ : Label, f (relabel σ a) = ∑ σ : Label, f (axis σ) := by
    obtain ⟨τ, rfl⟩ := axis_surjective a
    simpa only [axis_mul] using label_sum τ (fun σ => f (axis σ))
  calc
    _ = ∑ a, ∑ σ : Label, f (relabel σ a) := by simp_rw [he]; simp
    _ = ∑ _σ : Label, ∑ a, f a := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun σ _ => Equiv.sum_comp (onLines σ) f)
    _ = _ := scalar_sum _

def site (k : ℕ) (σ : Label) : Position :=
  if k = 2 then .inl (some (axis σ)) else if k = 3 then .inr (σ 0) else .inl none

theorem sum_positions (f : Position → ℝ) :
    ∑ σ : Label, (f (site 4 σ) + 4 * f (site 3 σ) + 6 * f (site 2 σ)) =
      24 * ∑ p, f p := by
  simp only [site, show ¬ (4 : ℕ) = 2 from by decide, show ¬ (4 : ℕ) = 3 from by decide,
    show ¬ (3 : ℕ) = 2 from by decide, ite_false, ite_true, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [scalar_sum, sum_branch (fun i => f (.inr i)), sum_axis (fun a => f (.inl (some a))),
    Fintype.sum_sum_type, Fintype.sum_option]
  ring

end

end Paley.Higher.SignedLines
