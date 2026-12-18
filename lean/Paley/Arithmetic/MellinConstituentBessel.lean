/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConstituentGrid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer moments obtained from limiting orthonormal systems

Only the pairwise inner products need to converge.
The measures and the functions may vary with the field.
Each pair of vertices may use its own cofinal filter of extension degrees.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinConstituents

noncomputable section

open Filter Topology Finset

variable {I : Type*} {S : ℕ → Type*}

/-- An asymptotically orthonormal family with two indices. -/
structure Samples (S : ℕ → Type*) where
  avg : ∀ n, (S n → ℝ) →ₗ[ℝ] ℝ
  positive : ∀ n f, (∀ x, 0 ≤ f x) → 0 ≤ avg n f
  basis : ℕ × ℕ → ∀ n, S n → ℝ
  ortho : ∀ i j, Tendsto (fun n => avg n (basis i n * basis j n)) atTop
    (𝓝 (if i = j then (1 : ℝ) else 0))

namespace Samples

variable (P : Samples S)

private theorem sum_pair (n : ℕ) (v : ℕ → S n → ℝ) (c : ℕ → ℝ)
    (s : Finset ℕ) (f : S n → ℝ) :
    P.avg n ((∑ i ∈ s, c i • v i) * f) =
      ∑ i ∈ s, c i * P.avg n (v i * f) := by
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]

private theorem projected_pair (d : ℕ → ℕ × ℕ) (hd : Function.Injective d)
    (c : ℕ → ℝ) (s : Finset ℕ) {j : ℕ} (hj : j ∈ s) :
    Tendsto (fun n => P.avg n ((∑ i ∈ s, c i • P.basis (d i) n) * P.basis (d j) n))
      atTop (𝓝 (c j)) := by
  simp_rw [P.sum_pair]
  have h := tendsto_finsetSum s fun i _ => (P.ortho (d i) (d j)).const_mul (c i)
  simpa [hd.eq_iff, mul_ite, hj] using h

/-- Bessel's inequality for a bounded sequence of functions with convergent coefficients. -/
theorem bessel (d : ℕ → ℕ × ℕ) (hd : Function.Injective d)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (Y : ∀ n, S n → ℝ) {C : ℝ} (hb : ∀ᶠ n in l, P.avg n (Y n * Y n) ≤ C)
    (c : ℕ → ℝ) (hc : ∀ i, Tendsto (fun n => P.avg n (P.basis (d i) n * Y n)) l (𝓝 (c i)))
    (s : Finset ℕ) : ∑ i ∈ s, (c i) ^ 2 ≤ C := by
  let Z (n : ℕ) := ∑ i ∈ s, c i • P.basis (d i) n
  have hy : Tendsto (fun n => P.avg n (Z n * Y n)) l (𝓝 (∑ i ∈ s, (c i) ^ 2)) := by
    simp only [Z, P.sum_pair, sq]
    exact tendsto_finsetSum s fun i _ => (hc i).const_mul _
  have hz : Tendsto (fun n => P.avg n (Z n * Z n)) l (𝓝 (∑ i ∈ s, (c i) ^ 2)) := by
    simp_rw [show ∀ n, P.avg n (Z n * Z n) = ∑ i ∈ s, c i * P.avg n (Z n * P.basis (d i) n)
      from fun n => by
        rw [show P.avg n (Z n * Z n) = _ from
          P.sum_pair n (fun i => P.basis (d i) n) c s (Z n)]
        exact sum_congr rfl fun i _ => by rw [mul_comm (P.basis (d i) n)]]
    simp_rw [sq]
    exact (tendsto_finsetSum s fun i hi =>
      (P.projected_pair d hd c s hi).const_mul _).mono_left hl
  have he : ∀ᶠ n in l, P.avg n (Z n * Y n) + P.avg n (Z n * Y n) - P.avg n (Z n * Z n) ≤ C := by
    filter_upwards [hb] with n hn
    have hp := P.positive n ((Y n - Z n) * (Y n - Z n))
      (fun x => mul_self_nonneg ((Y n - Z n) x))
    rw [sub_mul, mul_sub, mul_sub, mul_comm (Y n) (Z n), map_sub, map_sub, map_sub] at hp
    linarith
  simpa using le_of_tendsto ((hy.add hy).sub hz) he

open Action

/-- A common integral realization of the mixed coefficients.
The square norm of the test function is uniformly bounded for a fixed input. -/
def Realizes (A B : Action I) : Prop :=
  ∀ x : I, ∃ C : ℝ, ∀ y : I, ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
    ∃ Y : ∀ n, S n → ℝ, (∀ᶠ n in l, P.avg n (Y n * Y n) ≤ C) ∧
      ∀ i j, Tendsto (fun n => P.avg n (P.basis (i, j) n * Y n)) l
        (𝓝 (A.cheb i (B.cheb j (point x)) y : ℝ))

variable {P} {A B : Action I}

/-- Restrict to any injective list of bidegrees. -/
theorem Realizes.bound (h : P.Realizes A B) (x : I) :
    ∃ C : ℤ, ∀ (y : I) (d : ℕ → ℕ × ℕ), Function.Injective d → ∀ n,
      ∑ k ∈ range n, (A.cheb (d k).1 (B.cheb (d k).2 (point x)) y) ^ 2 ≤ C := by
  obtain ⟨C, hC⟩ := h x
  obtain ⟨N, hN⟩ := exists_int_gt C
  refine ⟨N, fun y d hd n => ?_⟩
  obtain ⟨l, hl, hu, Y, hb, hc⟩ := hC y
  have he := (P.bessel d hd hu Y hb
    (fun i => (A.cheb (d i).1 (B.cheb (d i).2 (point x)) y : ℝ))
    (fun i => hc _ _) (range n)).trans hN.le
  exact_mod_cast he

theorem Realizes.joint (h : P.Realizes A B)
    (comm : ∀ f, A.act (B.act f) = B.act (A.act f)) : A.Joint B where
  left x := by
    obtain ⟨C, hc⟩ := h.bound x
    exact ⟨C, fun y n => hc y (fun i => (i, 0)) (fun _ _ e => (Prod.mk.inj e).1) n⟩
  right x := by
    obtain ⟨C, hc⟩ := h.bound x
    exact ⟨C, fun y n => hc y (fun i => (0, i)) (fun _ _ e => (Prod.mk.inj e).2) n⟩
  commute := comm
  apart x := by
    obtain ⟨C, hc⟩ := h.bound x
    exact finite_support (hc x (fun i => (i, i)) (fun _ _ e => (Prod.mk.inj e).1))

theorem Realizes.product_criterion (h : P.Realizes A B)
    (comm : ∀ f, A.act (B.act f) = B.act (A.act f)) {x : I}
    (ha : ∀ e n, A.Endpoint e → 0 < n → ¬ ∀ f : I → ℤ, A.cheb n f e = f x)
    (hb : ∀ e n, B.Endpoint e → 0 < n → ¬ ∀ f : I → ℤ, B.cheb n f e = f x)
    (m n : ℕ) :
    ∃ y, ∀ f : I → ℤ, A.cheb m (B.cheb n f) x = f y :=
  (h.joint comm).product_criterion ha hb m n

end Samples

end

end Paley.Arithmetic.MellinConstituents
