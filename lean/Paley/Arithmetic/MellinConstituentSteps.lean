/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConstituentBand
public import Paley.Arithmetic.MellinConstituentBessel
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the two generator identities to the product rule

The coefficient of a simple object can carry the squared norm of that object.
Symmetry and integrality make the Bessel bound uniform even when the norms vary.
A bound for each diagonal test function suffices.
Taking Cesàro means of the finite samples allows one to work with arithmetic traces.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinConstituents.Samples

open Filter Topology Finset Action

noncomputable section

variable {I : Type*} {S : ℕ → Type*} (P : Samples S)

/-- Put all the samples of index below the cutoff into one sample. -/
def cesaro : Samples (fun N => Σ i : Fin N, S i.val) where
  avg N :=
    { toFun := fun f => (N : ℝ)⁻¹ * ∑ i : Fin N, P.avg i.val (fun y => f ⟨i, y⟩)
      map_add' := by
        intro f g
        simp only [Pi.add_apply]
        simp_rw [show ∀ i : Fin N, (fun y => f ⟨i, y⟩ + g ⟨i, y⟩) =
          (fun y => f ⟨i, y⟩) + (fun y => g ⟨i, y⟩) from fun _ => rfl]
        simp only [map_add, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro a f
        simp only [Pi.smul_apply]
        simp_rw [show ∀ i : Fin N, (fun y => a • f ⟨i, y⟩) = a • (fun y => f ⟨i, y⟩)
          from fun _ => rfl]
        simp only [map_smul, RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm] }
  positive N f hf :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => P.positive i.val _ fun y => hf ⟨i, y⟩)
  basis a _ y := P.basis a y.1.val y.2
  ortho i j := by
    have h := (P.ortho i j).cesaro
    refine h.congr (fun N => ?_)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ← Fin.sum_univ_eq_sum_range]
    rfl

/-- Expand a family of tests on the disjoint union of the samples. -/
def stack (f : ∀ n, S n → ℝ) (N : ℕ) (x : Σ i : Fin N, S i.val) : ℝ := f x.1.val x.2

theorem cesaro_avg (f : ∀ n, S n → ℝ) (N : ℕ) :
    P.cesaro.avg N (stack f N) = (N : ℝ)⁻¹ * ∑ i ∈ range N, P.avg i (f i) := by
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

/-- At positive degree this is the recurrence for the product with the generator.
The initial step has only one term. -/
def next (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 1
  | n + 1 => u (n + 2) + u n

/-- Weak identities for multiplication by each of the two generators.
The function attached to a pair represents the real part of a product with a conjugate. -/
structure Rules (A B : Action I) where
  weight : I → ℝ
  pos : ∀ x, 0 < weight x
  test : I → I → ∀ n, S n → ℝ
  symm : ∀ x y, test x y = test y x
  base : ∀ x y, Tendsto (fun n => P.avg n (P.basis (0, 0) n * test x y n)) atTop
    (𝓝 (weight x * (point x y : ℝ)))
  left : ∀ x y i j, Tendsto (fun n =>
    next (fun k => P.avg n (P.basis (k, j) n * test x y n)) i -
      ((A.step y).map fun z => P.avg n (P.basis (i, j) n * test x z n)).sum) atTop (𝓝 0)
  right : ∀ x y i j, Tendsto (fun n =>
    next (fun k => P.avg n (P.basis (i, k) n * test x y n)) j -
      ((B.step y).map fun z => P.avg n (P.basis (i, j) n * test x z n)).sum) atTop (𝓝 0)

/-- The uniform estimate is an optional stronger hypothesis. -/
structure Steps (A B : Action I) extends P.Rules A B where
  bound : ∀ x, ∃ C : ℝ, 0 < C ∧ ∀ y, ∀ᶠ n in atTop,
    P.avg n (test x y n * test x y n) ≤ C * weight y

private theorem list_limit {u : I → ℕ → ℝ} {v : I → ℤ} {c : ℝ}
    (h : ∀ i, Tendsto (u i) atTop (𝓝 (c * (v i : ℝ)))) (s : List I) :
    Tendsto (fun n => (s.map fun i => u i n).sum) atTop (𝓝 (c * ((s.map v).sum : ℤ))) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add]
    exact (h i).add ih

private theorem recurse (A : Action I) (u : ℕ → I → ℕ → ℝ) (v : I → ℤ) (c : ℝ)
    (hzero : ∀ y, Tendsto (u 0 y) atTop (𝓝 (c * v y)))
    (hs : ∀ y i, Tendsto (fun n => next (fun k => u k y n) i -
      ((A.step y).map fun z => u i z n).sum) atTop (𝓝 0))
    (k : ℕ) (y : I) : Tendsto (u k y) atTop (𝓝 (c * A.cheb k v y)) := by
  induction k using Nat.twoStepInduction generalizing y with
  | zero => exact hzero y
  | one =>
    have e := (hs y 0).add (list_limit hzero (A.step y))
    simpa only [cheb, act, next, sub_add_cancel, zero_add] using e
  | more i ih ih' =>
    have e := ((hs y (i + 1)).add (list_limit ih' (A.step y))).sub (ih y)
    rw [cheb, Pi.sub_apply, Int.cast_sub, mul_sub]
    simpa only [act, next, sub_add_cancel, add_sub_cancel_right, zero_add] using e

namespace Rules

variable {P} {A B : Action I} (h : P.Rules A B)

theorem moment (x y : I) (i j : ℕ) :
    Tendsto (fun n => P.avg n (P.basis (i, j) n * h.test x y n)) atTop
      (𝓝 (h.weight x * A.cheb i (B.cheb j (point x)) y)) := by
  refine recurse A (fun k z n => P.avg n (P.basis (k, j) n * h.test x z n))
    _ _ ?_ (fun z k => h.left x z k j) i y
  exact fun z => recurse B (fun k w n => P.avg n (P.basis (0, k) n * h.test x w n))
    _ _ (h.base x) (fun w k => h.right x w 0 k) j z

theorem moment_rev (x y : I) (i j : ℕ) :
    Tendsto (fun n => P.avg n (P.basis (i, j) n * h.test x y n)) atTop
      (𝓝 (h.weight x * B.cheb j (A.cheb i (point x)) y)) := by
  refine recurse B (fun k z n => P.avg n (P.basis (i, k) n * h.test x z n))
    _ _ ?_ (fun z k => h.right x z i k) j y
  exact fun z => recurse A (fun k w n => P.avg n (P.basis (k, 0) n * h.test x w n))
    _ _ (h.base x) (fun w k => h.left x w k 0) i z

theorem balance (x y : I) (i j : ℕ) :
    h.weight x * A.cheb i (B.cheb j (point x)) y =
      h.weight y * A.cheb i (B.cheb j (point y)) x := by
  have he := h.moment x y i j
  rw [h.symm] at he
  exact tendsto_nhds_unique he (h.moment y x i j)

include h in
theorem commute_point (x y : I) :
    A.act (B.act (point x)) y = B.act (A.act (point x)) y := by
  have he := tendsto_nhds_unique (h.moment x y 1 1) (h.moment_rev x y 1 1)
  have e := mul_left_cancel₀ (h.pos x).ne' he
  simpa only [cheb, Int.cast_inj] using e

private theorem flat (A B : Action I) (f : I → ℤ) (y : I) :
    A.act (B.act f) y = (((A.step y).flatMap B.step).map f).sum := by
  rw [act]
  induction A.step y with
  | nil => rfl
  | cons z s ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons,
      List.map_append, List.sum_append, ih]; rfl

private theorem counts [DecidableEq I] (x : I) (s : List I) :
    (s.map (point x)).sum = (s.count x : ℤ) := by
  induction s with
  | nil => simp
  | cons z s ih =>
    by_cases he : z = x
    · simp [he, ih, add_comm]
    · simp [he, ih]

include h in
theorem commute (f : I → ℤ) : A.act (B.act f) = B.act (A.act f) := by
  classical
  funext y
  rw [flat, flat]
  suffices ((A.step y).flatMap B.step).Perm ((B.step y).flatMap A.step) from
    (this.map f).sum_eq
  apply List.perm_iff_count.mpr
  intro x
  have he := h.commute_point x y
  rw [flat, flat, counts, counts] at he
  exact_mod_cast he

/-- Only the diagonal tests need a second moment estimate. -/
def Diagonal : Prop :=
  ∀ x, ∃ C : ℝ, ∀ᶠ n in atTop, P.avg n (h.test x x n * h.test x x n) ≤ C

theorem cut (hb : h.Diagonal) (x : I) (d : ℕ → ℕ × ℕ) (hd : Function.Injective d) :
    ∃ N, ∀ n ≥ N, A.cheb (d n).1 (B.cheb (d n).2 (point x)) x = 0 := by
  obtain ⟨C, hc⟩ := hb x
  obtain ⟨M, hm⟩ := exists_int_gt (C / h.weight x ^ 2)
  apply finite_support (C := M)
  intro n
  have he := P.bessel d hd le_rfl (h.test x x) hc
    (fun i ↦ h.weight x * A.cheb (d i).1 (B.cheb (d i).2 (point x)) x)
    (fun i ↦ h.moment x x _ _) (range n)
  simp only [mul_pow, ← mul_sum] at he
  have hw := h.pos x
  rw [mul_comm] at he
  have ht := ((le_div_iff₀ (by positivity : 0 < h.weight x ^ 2)).mpr he).trans hm.le
  exact_mod_cast ht

theorem joint_of_diagonal (hb : h.Diagonal) : A.Joint B where
  left := Balanced.bessel (A := A) (w := h.weight)
    (fun x y i ↦ h.balance x y i 0) h.pos
    (fun x ↦ h.cut hb x (fun i ↦ (i, 0)) (fun _ _ e ↦ (Prod.mk.inj e).1))
  right := Balanced.bessel (A := B) (w := h.weight)
    (fun x y i ↦ h.balance x y 0 i) h.pos
    (fun x ↦ h.cut hb x (fun i ↦ (0, i)) (fun _ _ e ↦ (Prod.mk.inj e).2))
  commute := h.commute
  apart x := h.cut hb x (fun i ↦ (i, i)) (fun _ _ e ↦ (Prod.mk.inj e).1)

end Rules

namespace Steps

variable {P} {A B : Action I} (h : P.Steps A B)

private theorem one_coeff (x y : I) {C : ℝ}
    (hb : ∀ᶠ n in atTop, P.avg n (h.test x y n * h.test x y n) ≤ C)
    (i j : ℕ) : (h.weight x * A.cheb i (B.cheb j (point x)) y) ^ 2 ≤ C := by
  have he := P.bessel (fun k => (i + k, j))
    (fun _ _ e => Nat.add_left_cancel (Prod.mk.inj e).1) le_rfl (h.test x y) hb
    (fun k => h.weight x * A.cheb (i + k) (B.cheb j (point x)) y)
    (fun k => h.moment x y (i + k) j) {0}
  simpa only [sum_singleton, add_zero] using he

private theorem vanishes (x y : I) {C : ℝ}
    (hb : ∀ᶠ n in atTop, P.avg n (h.test x y n * h.test x y n) ≤ C * h.weight y)
    (hy : C < h.weight y) (i j : ℕ) :
    A.cheb i (B.cheb j (point x)) y = 0 := by
  have he := h.one_coeff x y hb i j
  rw [h.balance x y i j, mul_pow] at he
  have hny := h.pos y
  have hz : A.cheb i (B.cheb j (point y)) x = 0 := by
    by_contra hn
    have h1 : 1 ≤ (A.cheb i (B.cheb j (point y)) x : ℝ) ^ 2 := by
      have hw : (A.cheb i (B.cheb j (point y)) x) ^ 2 ≥ 1 := by
        have h0 := sq_pos_of_ne_zero hn
        omega
      exact_mod_cast hw
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (h.weight y))]
  have hrev := h.balance x y i j
  rw [hz, Int.cast_zero, mul_zero, mul_eq_zero, Int.cast_eq_zero] at hrev
  exact hrev.resolve_left (h.pos x).ne'

include h in
theorem realizes : P.Realizes A B := by
  intro x
  obtain ⟨C, hC, hb⟩ := h.bound x
  refine ⟨(h.weight x)⁻¹ * ((h.weight x)⁻¹ * (C * C)), fun y =>
    ⟨atTop, inferInstance, le_rfl, ?_⟩⟩
  have hx := h.pos x
  by_cases hy : h.weight y ≤ C
  · refine ⟨fun n => (h.weight x)⁻¹ • h.test x y n, ?_, fun i j => ?_⟩
    · filter_upwards [hb y] with n hn
      simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hn.trans (mul_le_mul_of_nonneg_left hy hC.le)
    · simpa only [mul_smul_comm, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hx.ne']
        using (h.moment x y i j).const_mul (h.weight x)⁻¹
  · refine ⟨fun _ => 0, ?_, fun i j => ?_⟩
    · filter_upwards with n
      rw [mul_zero, map_zero]
      positivity
    · simp [h.vanishes x y (hb y) (lt_of_not_ge hy) i j]

include h in
theorem joint : A.Joint B := h.realizes.joint h.commute

end Steps

end

end Paley.Arithmetic.MellinConstituents.Samples
