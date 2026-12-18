/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConstituentRays
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Green functions from integral Chebyshev moments

Bessel's inequality gives a uniform bound for each row of coefficients.
Integrality gives finite support in the degree, so the Green function is a finite sum
at each vertex.
The minimum principle gives positivity, even for virtual Chebyshev coefficients.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinConstituents.Action

variable {I : Type*} (A : Action I)

open Finset

/-- Indicator of a single simple object. -/
noncomputable def point (x y : I) : ℤ := by
  classical
  exact if y = x then 1 else 0

@[simp] theorem point_self (x : I) : point x x = 1 := by simp [point]

@[simp] theorem point_ne {x y : I} (h : y ≠ x) : point x y = 0 := by simp [point, h]

/-- A bound for each fixed input, uniform in the output and in the cutoff. -/
def Bessel : Prop :=
  ∀ x : I, ∃ C : ℤ, ∀ (y : I) (n : ℕ), ∑ j ∈ range n, (A.cheb j (point x) y) ^ 2 ≤ C

theorem finite_support {a : ℕ → ℤ} {C : ℤ}
    (h : ∀ n, ∑ j ∈ range n, (a j) ^ 2 ≤ C) :
    ∃ N, ∀ n ≥ N, a n = 0 := by
  let b (n : ℕ) := ∑ j ∈ range n, (a j) ^ 2
  have hm : Monotone b := monotone_nat_of_le_succ fun n => by
    simp only [b, sum_range_succ]
    exact le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨_, ⟨N, rfl⟩, hu⟩ := Int.exists_greatest_of_bdd (P := fun z => z ∈ Set.range b)
    ⟨C, by rintro _ ⟨n, rfl⟩; exact h n⟩ ⟨_, 0, rfl⟩
  refine ⟨N, fun n hn => ?_⟩
  have he := (hu _ (Set.mem_range_self (n + 1))).trans (hm hn)
  simp only [b, sum_range_succ] at he
  nlinarith

theorem Bessel.cut {A : Action I} (h : A.Bessel) (x y : I) :
    ∃ N, ∀ n ≥ N, A.cheb n (point x) y = 0 :=
  let ⟨_, hc⟩ := h x
  finite_support (hc y)

/-- The value of the series at the endpoint of the spectrum. -/
noncomputable def greenSum (h : A.Bessel) (x y : I) : ℤ :=
  ∑ j ∈ range (h.cut x y).choose, A.cheb j (point x) y

theorem greenSum_eq (h : A.Bessel) (x y : I) (N : ℕ) (hn : (h.cut x y).choose ≤ N) :
    A.greenSum h x y = ∑ j ∈ range N, A.cheb j (point x) y := by
  refine sum_subset (range_mono hn) fun j _ hj => ?_
  exact (h.cut x y).choose_spec j (by simpa using hj)

theorem greenSum_bdd (h : A.Bessel) (x : I) : ∃ C : ℤ, ∀ y, -C ≤ A.greenSum h x y := by
  obtain ⟨C, hc⟩ := h x
  refine ⟨C, fun y => ?_⟩
  let N := (h.cut x y).choose
  refine (neg_le_neg (hc y N)).trans ?_
  rw [← sum_neg_distrib]
  refine sum_le_sum fun j _ => ?_
  generalize A.cheb j (point x) y = t
  by_cases ht : 0 ≤ t
  · nlinarith
  have h' : t ≤ -1 := by omega
  nlinarith

private theorem act_range (N : ℕ) (f : ℕ → I → ℤ) :
    A.act (fun y => ∑ j ∈ range N, f j y) = fun y => ∑ j ∈ range N, A.act (f j) y := by
  induction N with
  | zero => funext y; simp [act]
  | succ n ih =>
    have he : (fun y => ∑ j ∈ range (n + 1), f j y) =
        (fun y => ∑ j ∈ range n, f j y) + f n := by
      funext y
      exact sum_range_succ _ _
    rw [he, A.act_add, ih]
    funext y
    exact (sum_range_succ _ _).symm

private theorem act_sum (f : I → ℤ) (x : I) (n : ℕ) :
    (∑ j ∈ range (n + 1), A.act (A.cheb j f) x) + f x + A.cheb n f x =
      2 * (∑ j ∈ range (n + 1), A.cheb j f x) + A.cheb (n + 1) f x := by
  induction n with
  | zero => simp [cheb]; ring
  | succ n ih =>
    rw [sum_range_succ _ (n + 1), sum_range_succ (fun j => A.cheb j f x) (n + 1),
      show A.cheb (n + 1 + 1) f x = A.act (A.cheb (n + 1) f) x - A.cheb n f x from rfl]
    linarith

theorem greenSum_eqn (h : A.Bessel) (x y : I) :
    A.act (A.greenSum h x) y + point x y = 2 * A.greenSum h x y := by
  classical
  let f (z : I) := (h.cut x z).choose
  let s := insert y (A.step y).toFinset
  let n := s.sup f
  have hn : f y ≤ n := le_sup (f := f) (mem_insert_self _ _)
  have he : A.act (A.greenSum h x) y =
      A.act (fun z => ∑ j ∈ range (n + 1), A.cheb j (point x) z) y := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    exact A.greenSum_eq h x z _ (Nat.le_succ_of_le
      (le_sup (f := f) (mem_insert_of_mem (List.mem_toFinset.mpr hz))))
  rw [he, A.act_range (n + 1) (fun j => A.cheb j (point x)),
    A.greenSum_eq h x y _ (Nat.le_succ_of_le hn)]
  have hs := A.act_sum (point x) y n
  rw [(h.cut x y).choose_spec n hn, (h.cut x y).choose_spec _ (Nat.le_succ_of_le hn),
    add_zero, add_zero] at hs
  exact hs

/-- A bounded negative numerator and a positive integral denominator give an attained
minimum among the negative ratios. -/
private theorem minimum {g : I → ℤ} {C : ℤ} (hb : ∀ y, -C ≤ g y)
    {b : I} (hn : g b < 0) :
    ∃ y, g y < 0 ∧ ∀ z, g y * A.dim z ≤ g z * A.dim y := by
  classical
  let s := (Icc (-C) (-1)).filter (fun t => ∃ z, g z = t)
  have hm : ∀ t ∈ s, ∃ k, ∃ y, g y = t ∧ A.dim y = k := by
    intro t ht
    obtain ⟨y, hy⟩ := (mem_filter.mp ht).2
    exact ⟨_, y, hy, rfl⟩
  have hmem : ∀ z, g z < 0 → g z ∈ s := by
    intro z hz
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hb z, by omega⟩, z, rfl⟩
  let d (t : ℤ) := if ht : t ∈ s then Nat.find (hm t ht) else 1
  have spec : ∀ t ∈ s, ∃ y, g y = t ∧ A.dim y = d t := by
    intro t ht
    rw [show d t = _ from dite_eq_left ht]
    exact Nat.find_spec (hm t ht)
  obtain ⟨t, ht, hmin⟩ := s.exists_min_image (fun t => (t : ℚ) / d t) ⟨_, hmem b hn⟩
  obtain ⟨y, hyt, hyd⟩ := spec t ht
  have hy : g y < 0 := hyt ▸ by have := (mem_Icc.mp (mem_filter.mp ht).1).2; omega
  refine ⟨y, hy, fun z => ?_⟩
  by_cases hz : g z < 0
  · have h := hmem z hz
    have hle : d (g z) ≤ A.dim z := by
      rw [show d (g z) = _ from dite_eq_left h]
      exact Nat.find_min' (hm _ h) ⟨z, rfl, rfl⟩
    obtain ⟨u, _, hu⟩ := spec _ h
    have hdp : 0 < d (g z) := hu ▸ A.pos u
    have hd : 0 < d t := hyd ▸ A.pos y
    have cmp := (div_le_div_iff₀ (by positivity : (0 : ℚ) < d t)
      (by positivity : (0 : ℚ) < d (g z))).mp (hmin _ h)
    have cmp' : t * (d (g z) : ℤ) ≤ g z * d t := by exact_mod_cast cmp
    rw [hyt, hyd]
    exact (mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr hle) (by omega : t ≤ 0)).trans cmp'
  exact (mul_nonpos_of_nonpos_of_nonneg hy.le (by positivity)).trans
    (mul_nonneg (le_of_not_gt hz) (by positivity))

private theorem sum_zero_nonneg {f : I → ℤ} (hf : ∀ z, 0 ≤ f z) {l : List I}
    (hs : (l.map f).sum ≤ 0) : (l.map f).sum = 0 ∧ ∀ z ∈ l, f z = 0 := by
  have h : ∀ t : List I, 0 ≤ (t.map f).sum := by
    intro t
    induction t with
    | nil => simp
    | cons z t ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (hf _) ih
  refine ⟨le_antisymm hs (h _), ?_⟩
  intro z hz
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hz
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hs
  have := h u
  have := h v
  have := hf z
  omega

private theorem act_cmul (c : ℤ) (f : I → ℤ) (x : I) :
    A.act (fun z => c * f z) x = c * A.act f x :=
  List.sum_map_mul_left ..

private theorem act_dim (x : I) : A.act (fun z => (A.dim z : ℤ)) x = 2 * A.dim x := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (A.twice x)
  simpa [Nat.cast_list_sum, List.map_map, Function.comp_def, act] using h

private theorem act_local {f : I → ℤ} {y : I} (hf : ∀ z ∈ A.step y, f z = 0) :
    A.act f y = 0 := by
  rw [act, List.map_congr_left (g := fun _ => (0 : ℤ)) hf]
  simp

theorem greenSum_nonneg (h : A.Bessel) (x b : I) : 0 ≤ A.greenSum h x b := by
  by_contra! hb
  obtain ⟨C, hc⟩ := A.greenSum_bdd h x
  obtain ⟨y, hy, hmin⟩ := A.minimum hc hb
  let g := A.greenSum h x
  let f : I → ℤ := (fun z => (A.dim y : ℤ) * g z) - (fun z => g y * A.dim z)
  have hf : ∀ z, 0 ≤ f z := by
    intro z
    simp only [f, Pi.sub_apply, sub_nonneg, g]
    rw [mul_comm (A.dim y : ℤ)]
    exact hmin _
  have hrel : ∀ z, f z = 0 → z ≠ x ∧ ∀ w ∈ A.step z, f w = 0 := by
    intro z hz
    have eq : A.act f z + A.dim y * point x z = 0 := by
      unfold f
      rw [A.act_sub, Pi.sub_apply, A.act_cmul, A.act_cmul, A.act_dim]
      have hg : A.act g z + point x z = 2 * g z := A.greenSum_eqn h x z
      change (A.dim y : ℤ) * g z - g y * A.dim z = 0 at hz
      linear_combination 2 * hz + (A.dim y : ℤ) * hg
    have hp : 0 ≤ (A.dim y : ℤ) * point x z := by
      by_cases he : z = x
      · rw [he, point_self]; positivity
      · rw [point_ne he]; simp
    obtain ⟨he, hne⟩ := sum_zero_nonneg hf (l := A.step z)
      (by change A.act f z ≤ 0; omega)
    change A.act f z = 0 at he
    refine ⟨fun e => ?_, hne⟩
    rw [e, point_self, mul_one] at eq
    rw [e] at he
    have := A.pos y
    omega
  have hzero : ∀ n z, f z = 0 → A.cheb n (point x) z = 0 := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => exact fun z hz => point_ne (hrel z hz).1
    | one =>
      intro z hz
      exact A.act_local fun w hw => point_ne (hrel w ((hrel z hz).2 w hw)).1
    | more n ih ih' =>
      intro z hz
      rw [cheb, Pi.sub_apply, ih z hz, sub_zero]
      exact A.act_local fun w hw => ih' w ((hrel z hz).2 w hw)
  have hfy : f y = 0 := by simp [f, mul_comm]
  have he : A.greenSum h x y = 0 := sum_eq_zero (fun j _ => hzero j y hfy)
  omega

/-- A Bessel estimate for the integral Chebyshev coefficients suffices for transience. -/
theorem Bessel.transient {A : Action I} (h : A.Bessel) : A.Transient := by
  intro x
  let v (y : I) := (A.greenSum h x y).toNat
  have hv : ∀ y, (v y : ℤ) = A.greenSum h x y :=
    fun y => Int.toNat_of_nonneg (A.greenSum_nonneg h x y)
  have he (y : I) : (((A.step y).map v).sum : ℤ) + point x y = 2 * (v y : ℤ) := by
    simp only [Nat.cast_list_sum, List.map_map, Function.comp_def, hv]
    exact A.greenSum_eqn h x y
  refine ⟨v, ?_, ?_⟩
  · have := he x
    rw [point_self] at this
    exact_mod_cast this
  · intro y hy
    have := he y
    rw [point_ne hy, add_zero] at this
    exact_mod_cast this

end Paley.Arithmetic.MellinConstituents.Action
