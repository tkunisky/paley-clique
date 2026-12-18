/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConstituentGrid
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# From diagonal support to a uniform Bessel bound

Suppose the matrix coefficients satisfy detailed balance with positive weights.
If the diagonal coefficients at a vertex vanish past a cutoff, the Gram matrix
of Chebyshev polynomials at that vertex vanishes outside a band.
Split the degrees into residue classes and use orthogonality in each class.
Integrality in both orientations gives a bound independent of the other vertex.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinConstituents.Action

noncomputable section

open Finset

variable {I : Type*} (A : Action I)

private theorem cheb_add (n : ℕ) (f g : I → ℤ) :
    A.cheb n (f + g) = A.cheb n f + A.cheb n g := by
  rw [← sub_eq_iff_eq_add, ← A.cheb_sub, add_sub_cancel_right]

private theorem act_mul (a : ℤ) (f : I → ℤ) :
    A.act (fun z ↦ f z * a) = fun z ↦ A.act f z * a := by
  funext z
  exact List.sum_map_mul_right ..

private theorem cheb_mul (n : ℕ) (a : ℤ) (f : I → ℤ) :
    A.cheb n (fun z ↦ f z * a) = fun z ↦ A.cheb n f z * a := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => exact A.act_mul _ _
  | more n ih ih' =>
    rw [cheb, cheb, ih, ih', A.act_mul]
    funext z
    simp only [Pi.sub_apply, sub_mul]

private theorem cheb_expand (i : ℕ) (x : I) (s : Finset I) (f : I → ℤ) :
    A.cheb i (fun t ↦ ∑ z ∈ s, point z t * f z) x =
      ∑ z ∈ s, A.cheb i (point z) x * f z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : A.cheb i 0 = 0 := by rw [← sub_self (0 : I → ℤ), A.cheb_sub, sub_self, sub_self]
    simp only [sum_empty]
    exact congrFun e x
  | @insert z s hz ih =>
    simp only [sum_insert hz]
    rw [show (fun t ↦ point z t * f z + ∑ u ∈ s, point u t * f u) =
      (fun t ↦ point z t * f z) + (fun t ↦ ∑ u ∈ s, point u t * f u) from rfl,
      A.cheb_add, A.cheb_mul, Pi.add_apply, ih]

private theorem cheb_local (x : I) (n : ℕ) :
    ∃ s : Finset I, ∀ f g : I → ℤ, (∀ z ∈ s, f z = g z) →
      A.cheb n f x = A.cheb n g x := by
  classical
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact ⟨{x}, fun _ _ h ↦ h x (mem_singleton_self _)⟩
  | one =>
    refine ⟨(A.step x).toFinset, fun _ _ h ↦ congrArg List.sum (List.map_congr_left ?_)⟩
    exact fun z hz ↦ h z (List.mem_toFinset.mpr hz)
  | more n ih ih' =>
    obtain ⟨s, hs⟩ := ih x
    choose u hu using ih'
    refine ⟨s ∪ (A.step x).toFinset.biUnion u, fun f g h ↦ ?_⟩
    rw [cheb, cheb, Pi.sub_apply, Pi.sub_apply,
      hs f g (fun z hz ↦ h z (mem_union_left _ hz))]
    refine congrArg (· - _) (congrArg List.sum (List.map_congr_left fun t ht ↦ ?_))
    exact hu t f g fun z hz ↦ h z
      (mem_union_right _ (mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, hz⟩))

private theorem support (x y : I) (d : Finset ℕ) :
    ∃ s : Finset I, y ∈ s ∧ ∀ i ∈ d, ∀ f : I → ℤ,
      A.cheb i f x = ∑ z ∈ s, A.cheb i (point z) x * f z := by
  classical
  choose r hr using A.cheb_local x
  let s := insert y (d.biUnion r)
  refine ⟨s, mem_insert_self _ _, fun i hi f ↦ ?_⟩
  rw [← A.cheb_expand]
  refine hr i _ _ fun z hz ↦ ?_
  have h : z ∈ s := mem_insert_of_mem (mem_biUnion.mpr ⟨i, hi, hz⟩)
  simp [point, h]

/-- Balance can have nonconstant weights. -/
def Balanced (w : I → ℝ) : Prop :=
  ∀ x y i, w x * A.cheb i (point x) y = w y * A.cheb i (point y) x

variable {A} {w : I → ℝ}

private theorem signs {a b : ℤ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : u * a = v * b) : |a| ≤ a * b := by
  rcases lt_trichotomy a 0 with h | h | h
  · have hb : (b : ℝ) < 0 :=
      neg_of_mul_neg_right
        (he ▸ mul_neg_of_pos_of_neg hu (show (a : ℝ) < 0 by exact_mod_cast h)) hv.le
    have : b < 0 := by exact_mod_cast hb
    rw [abs_of_neg h]
    nlinarith [show b ≤ -1 by omega]
  · simp [h]
  have hb : (0 : ℝ) < b :=
    pos_of_mul_pos_right (he ▸ mul_pos hu (Int.cast_pos.mpr h)) hv.le
  have : 0 < b := Int.cast_pos.mp hb
  rw [abs_of_pos h]
  nlinarith [show 1 ≤ b by omega]

private theorem Balanced.cross (h : A.Balanced w) (hw : ∀ t, 0 < w t)
    (x y z : I) (d : Finset ℕ) :
    0 ≤ (∑ i ∈ d, A.cheb i (point x) y * A.cheb i (point z) x) *
      (∑ i ∈ d, A.cheb i (point y) x * A.cheb i (point x) z) := by
  refine (abs_nonneg _).trans (signs (hw z) (hw y) ?_)
  simp only [Int.cast_sum, Int.cast_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, h z x i, ← mul_assoc, mul_comm _ (w x), h x y i, mul_assoc]

private theorem Balanced.projection (h : A.Balanced w) (hw : ∀ t, 0 < w t)
    (x y : I) (d : Finset ℕ) (C : ℤ)
    (ho : ∀ i ∈ d, ∀ j ∈ d, i ≠ j → A.cheb i (A.cheb j (point x)) x = 0)
    (hd : ∀ i, A.cheb i (A.cheb i (point x)) x ≤ C) :
    ∑ i ∈ d, (A.cheb i (point x) y) ^ 2 ≤ C ^ 2 := by
  let a (i : ℕ) := A.cheb i (point x) y
  let b (i : ℕ) := A.cheb i (point y) x
  let v (z : I) := ∑ i ∈ d, a i * A.cheb i (point z) x
  let u (z : I) := ∑ j ∈ d, b j * A.cheb j (point x) z
  let t := ∑ i ∈ d, a i * b i
  have hab (i : ℕ) : |a i| ≤ a i * b i := signs (hw x) (hw y) (h x y i)
  have hp (i : ℕ) : 0 ≤ a i * b i := (abs_nonneg _).trans (hab i)
  have hv : v y = t := rfl
  have hu : u y = t := sum_congr rfl fun j _ ↦ mul_comm _ _
  obtain ⟨s, hy, hs⟩ := A.support x y d
  have he (i : ℕ) (hi : i ∈ d) :
      ∑ z ∈ s, A.cheb i (point z) x * u z =
        b i * A.cheb i (A.cheb i (point x)) x := by
    unfold u
    simp only [mul_sum]
    rw [sum_comm, sum_eq_single_of_mem i hi]
    · rw [hs i hi, mul_sum]
      exact sum_congr rfl fun z _ ↦ mul_left_comm _ _ _
    intro j hj hne
    have eq := ho i hi j hj hne.symm
    rw [hs i hi] at eq
    rw [← mul_zero (b j), ← eq, mul_sum]
    exact sum_congr rfl fun z _ ↦ mul_left_comm _ _ _
  have ht : t * t ≤ t * C := calc
    _ = v y * u y := by rw [hv, hu]
    _ ≤ ∑ z ∈ s, v z * u z :=
      single_le_sum (f := fun z ↦ v z * u z) (fun z _ ↦ h.cross hw x y z d) hy
    _ = ∑ i ∈ d, a i * (b i * A.cheb i (A.cheb i (point x)) x) := by
      unfold v
      simp only [sum_mul, mul_assoc]
      rw [sum_comm]
      exact sum_congr rfl fun i hi ↦ by rw [← mul_sum, he i hi]
    _ ≤ t * C := by
      unfold t
      rw [sum_mul]
      refine sum_le_sum fun i _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hd i) (hp i)
  have ht2 : t * t ≤ C ^ 2 := by nlinarith [sq_nonneg (t - C)]
  apply le_trans _ ht2
  conv_rhs => lhs; unfold t
  rw [sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  have hle : a i * b i ≤ t := single_le_sum (f := fun j ↦ a j * b j) (fun j _ ↦ hp j) hi
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hab i) 2).trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hle (hp i))

private theorem gram_band (x : I) {N : ℕ}
    (ht : ∀ n ≥ N, A.cheb n (point x) x = 0)
    (i j : ℕ) (h : i + N ≤ j ∨ j + N ≤ i) :
    A.cheb i (A.cheb j (point x)) x = 0 := by
  induction i generalizing j with
  | zero => exact ht j (by omega)
  | succ i ih =>
    cases j with
    | zero => exact ht _ (by omega)
    | succ j =>
      rw [A.cheb_prod_succ, Pi.add_apply, ht _ (by omega), ih _ (by omega), add_zero]

private theorem gram_diag (x : I) {N : ℕ}
    (ht : ∀ n ≥ N, A.cheb n (point x) x = 0) :
    ∃ C : ℤ, ∀ i, A.cheb i (A.cheb i (point x)) x ≤ C := by
  obtain ⟨m, -, hm⟩ := (range (N + 1)).exists_max_image
    (fun i ↦ A.cheb i (A.cheb i (point x)) x) ⟨N, mem_range.mpr (by omega)⟩
  refine ⟨A.cheb m (A.cheb m (point x)) x, fun i ↦ ?_⟩
  induction i with
  | zero => exact hm 0 (mem_range.mpr (by omega))
  | succ i ih =>
    by_cases hi : i + 1 ≤ N
    · exact hm _ (mem_range.mpr (by omega))
    rw [A.cheb_prod_succ, Pi.add_apply, ht _ (by omega), zero_add]
    exact ih

/-- Finite diagonal support suffices. No uniformity in the cutoff is required. -/
theorem Balanced.bessel (h : A.Balanced w) (hw : ∀ t, 0 < w t)
    (cut : ∀ x, ∃ N, ∀ n ≥ N, A.cheb n (point x) x = 0) : A.Bessel := by
  intro x
  obtain ⟨N, ht⟩ := cut x
  obtain ⟨C, hc⟩ := gram_diag x ht
  have hn : 0 < N := by
    by_contra! hN
    have h0 := ht 0 hN
    simp [cheb] at h0
  refine ⟨(N : ℤ) * C ^ 2, fun y n ↦ ?_⟩
  have maps : ∀ k ∈ range n, k % N ∈ range N :=
    fun k _ ↦ mem_range.mpr (Nat.mod_lt k hn)
  rw [← sum_fiberwise_of_maps_to (g := fun k ↦ k % N) maps]
  have he : ∑ _r ∈ range N, C ^ 2 = (N : ℤ) * C ^ 2 := by simp
  rw [← he]
  refine sum_le_sum fun r _ ↦ h.projection hw x y _ C ?_ hc
  intro i hi j hj hne
  have hm : i ≡ j [MOD N] := ((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2).symm
  apply gram_band x ht
  by_contra! he
  exact hne (hm.eq_of_abs_lt (abs_lt.mpr (by omega)))

end

end Paley.Arithmetic.MellinConstituents.Action
