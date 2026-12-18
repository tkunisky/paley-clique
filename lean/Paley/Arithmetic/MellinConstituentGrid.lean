/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConstituentMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A joint product rule for two commuting actions

If one action were to take an endpoint of the other into the interior of a ray,
commutation and the degree bounds would force an identification of even degrees.
The joint moment bound rules this out.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinConstituents.Action

variable {I : Type*} (A B : Action I)

theorem endpoint_of_act {x : I} (h : A.Transient) (hx : A.act 1 x = 1) :
    A.Endpoint x := by
  by_contra he
  obtain ⟨z, _, hr, _⟩ := A.lower_of_not_endpoint h he
  rw [act, (hr.map _).sum_eq] at hx
  simp at hx

theorem degree_two (h : A.Transient) {x : I} (hx : ¬ A.Endpoint x) : A.act 1 x = 2 := by
  obtain ⟨z, _, hr, _⟩ := A.lower_of_not_endpoint h hx
  rw [act, (hr.map _).sum_eq]
  simp

theorem degree_range (h : A.Transient) (x : I) : 1 ≤ A.act 1 x ∧ A.act 1 x ≤ 2 := by
  by_cases hx : A.Endpoint x
  · rw [A.act_endpoint h hx]
    norm_num
  · rw [A.degree_two h hx]
    norm_num

theorem act_ge_of_mem (h : A.Transient) {x y : I} (hy : y ∈ A.step x)
    (f : I → ℤ) (hf : ∀ z, 1 ≤ f z) (hx : ¬ A.Endpoint x) :
    f y + 1 ≤ A.act f x := by
  obtain ⟨z, _, hr, _⟩ := A.lower_of_not_endpoint h hx
  rw [act, (hr.map _).sum_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have he := hr.mem_iff.mp hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he <;> rw [he] <;> linarith [hf z, hf (A.up h x)]

theorem step_nonendpoint (h : A.Transient) (x : I) : ¬ A.Endpoint (A.up h x) := by
  intro he
  have ec := A.act_endpoint h he 1
  rw [A.act_up] at ec
  simp at ec

theorem cheb_sub (n : ℕ) (f g : I → ℤ) : A.cheb n (f - g) = A.cheb n f - A.cheb n g := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => exact A.act_sub f g
  | more n ih ih' =>
    rw [cheb, cheb, cheb, ih, ih', A.act_sub]
    funext x
    simp only [Pi.sub_apply]
    ring

/-- The first step in the Clebsch–Gordan identity. -/
theorem cheb_prod_succ (m n : ℕ) (f : I → ℤ) :
    A.cheb (m + 1) (A.cheb (n + 1) f) =
      A.cheb (m + n + 2) f + A.cheb m (A.cheb n f) := by
  induction m generalizing n with
  | zero =>
    change A.act (A.cheb (n + 1) f) = A.cheb (0 + n + 2) f + A.cheb n f
    rw [zero_add, cheb, sub_add_cancel]
  | succ m ih =>
    have a : A.cheb (m + 1 + 1) (A.cheb (n + 1) f) =
        A.act (A.cheb (m + 1) (A.cheb (n + 1) f)) - A.cheb m (A.cheb (n + 1) f) := rfl
    have b : A.act (A.cheb (n + 1) f) = A.cheb (n + 2) f + A.cheb n f := by
      rw [show A.cheb (n + 2) f = A.act (A.cheb (n + 1) f) - A.cheb n f from rfl,
        sub_add_cancel]
    have add (k : ℕ) (v w : I → ℤ) : A.cheb k (v + w) = A.cheb k v + A.cheb k w := by
      rw [← sub_eq_iff_eq_add, ← A.cheb_sub, add_sub_cancel_right]
    rw [a, ← A.cheb_act, b, add, ih (n + 1), show m + (n + 1) + 2 = m + 1 + n + 2 by omega]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

theorem cheb_diag (h : A.Transient) {x : I} (hx : A.Endpoint x) (n : ℕ) :
    A.cheb n (A.cheb n (point x)) x = 1 := by
  induction n with
  | zero => exact point_self x
  | succ n ih =>
    have hn : A.ray h x (n + n + 2) ≠ x := by
      intro e
      have d := A.ray_strictMono h x (show 0 < n + n + 2 by omega)
      simp only [A.ray_zero, e, lt_self_iff_false] at d
    rw [A.cheb_prod_succ, Pi.add_apply, ih, A.cheb_endpoint h hx, point_ne hn, zero_add]

/-- Commuting actions with separate Bessel estimates and sparse joint diagonal. -/
structure Joint : Prop where
  left : A.Bessel
  right : B.Bessel
  commute : ∀ f, A.act (B.act f) = B.act (A.act f)
  apart : ∀ x : I, ∃ N, ∀ n ≥ N, A.cheb n (B.cheb n (point x)) x = 0

namespace Joint

variable {A B} (p : A.Joint B)

include p

theorem commute_cheb_act (n : ℕ) (f : I → ℤ) :
    A.cheb n (B.act f) = B.act (A.cheb n f) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => exact p.commute f
  | more n ih ih' => rw [cheb, cheb, ih, ih', B.act_sub, p.commute]

theorem commute_cheb (n m : ℕ) (f : I → ℤ) :
    A.cheb n (B.cheb m f) = B.cheb m (A.cheb n f) := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => exact p.commute_cheb_act _ _
  | more m ih ih' => rw [cheb, cheb, A.cheb_sub, p.commute_cheb_act, ih', ih]

theorem symm : B.Joint A where
  left := p.right
  right := p.left
  commute f := (p.commute f).symm
  apart x := by
    obtain ⟨N, h⟩ := p.apart x
    exact ⟨N, fun n hn => by rw [← p.commute_cheb]; exact h n hn⟩

private theorem other_endpoint {x y : I} (hx : A.Endpoint x) (hy : y ∈ B.step x)
    (hn : ¬ A.Endpoint y) : B.Endpoint x := by
  by_contra h
  have a := p.left.transient
  have b := p.right.transient
  have he := B.act_ge_of_mem b hy (A.act 1) (fun z => (A.degree_range a z).1) h
  rw [← p.commute, A.act_endpoint a hx, A.degree_two a hn] at he
  linarith [(B.degree_range b (A.up a x)).2]

private theorem predecessor_endpoint {x y : I} (hx : A.Endpoint x) (hy : y ∈ B.step x)
    (hn : ¬ A.Endpoint y) :
    ∃ z, A.Endpoint z ∧ A.up p.left.transient z = y := by
  have a := p.left.transient
  have b := p.right.transient
  have hb := p.other_endpoint hx hy hn
  obtain ⟨z, _, e, he⟩ := A.lower_of_not_endpoint a hn
  refine ⟨z, ?_, he⟩
  have yu : B.up b x = y := by
    rw [B.endpoint_step b hb, List.mem_singleton] at hy
    exact hy.symm
  have h := congrFun (p.commute_cheb_act 2 1) x
  rw [A.cheb_endpoint a hx, B.act_endpoint b hb, yu] at h
  have hh : A.cheb 2 1 y = A.act (A.act 1) y - 1 := rfl
  rw [hh, show A.act (A.act 1) y = ((A.step y).map (A.act 1)).sum from rfl, (e.map _).sum_eq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [A.degree_two a (A.step_nonendpoint a y)] at h
  exact A.endpoint_of_act a (by linarith [(B.degree_range b (A.ray a x 2)).2,
    (A.degree_range a z).1])

private theorem swap_step {x y z : I} (hx : A.Endpoint x) (hy : y ∈ B.step x)
    (hn : ¬ A.Endpoint y) (hz : A.Endpoint z) (he : A.up p.left.transient z = y) :
    ∀ f, B.act f x = A.act f z ∧ B.act f z = A.act f x := by
  have a := p.left.transient
  have b := p.right.transient
  have hb := p.other_endpoint hx hy hn
  have yu : B.up b x = y := by
    rw [B.endpoint_step b hb, List.mem_singleton] at hy
    exact hy.symm
  have hm : z ∈ B.step (A.up a x) := by
    have eq := congrFun (p.commute (point z)) x
    rw [A.act_endpoint a hx, B.act_endpoint b hb, yu, ← he, A.act_up, point_self] at eq
    by_contra h
    have en : A.up a (A.up a z) ≠ z := by
      have d := A.up_dim a (A.up a z)
      have d' := A.up_dim a z
      intro e
      rw [e] at d
      omega
    have zero : B.act (point z) (A.up a x) = 0 := by
      have hh : ∀ w ∈ B.step (A.up a x), point z w = 0 := by
        intro w hw
        exact point_ne (by rintro rfl; contradiction)
      rw [act, List.map_congr_left (g := fun _ => (0 : ℤ)) hh]
      simp
    rw [point_ne en, zero] at eq
    omega
  have hc := p.other_endpoint hz (B.back hm) (A.step_nonendpoint a x)
  have hu := B.back hm
  rw [B.endpoint_step b hc, List.mem_singleton] at hu
  intro f
  rw [B.act_endpoint b hb, B.act_endpoint b hc, A.act_endpoint a hx, A.act_endpoint a hz,
    yu, he, hu]
  exact ⟨rfl, rfl⟩

private theorem even_identification {x z : I}
    (hs : ∀ f, B.act f x = A.act f z ∧ B.act f z = A.act f x) (n : ℕ) (f : I → ℤ) :
    B.cheb (2 * n) f x = A.cheb (2 * n) f x ∧
      B.cheb (2 * n + 1) f z = A.cheb (2 * n + 1) f x := by
  induction n generalizing f with
  | zero => exact ⟨rfl, (hs f).2⟩
  | succ n ih =>
    rw [Nat.mul_succ]
    have h (v : I → ℤ) : B.cheb (2 * n + 2) v x = A.cheb (2 * n + 2) v x := by
      rw [cheb, cheb, Pi.sub_apply, Pi.sub_apply, (hs _).1, ← p.symm.commute_cheb_act,
        (ih _).2, A.cheb_act, (ih _).1]
    refine ⟨h _, ?_⟩
    rw [show 2 * n + 2 + 1 = 2 * n + 1 + 2 by omega, cheb]
    conv_rhs => rw [cheb]
    rw [Pi.sub_apply, Pi.sub_apply, (hs _).2, ← p.symm.commute_cheb_act,
      h, A.cheb_act, (ih _).2]

/-- Neighbors under the other generator stay on the boundary. -/
theorem preserves_endpoint {x y : I} (hx : A.Endpoint x) (hy : y ∈ B.step x) : A.Endpoint y := by
  by_contra hn
  obtain ⟨z, hz, he⟩ := p.predecessor_endpoint hx hy hn
  have hs := p.swap_step hx hy hn hz he
  obtain ⟨N, h⟩ := p.apart x
  have eq := h (2 * N) (by omega)
  rw [p.commute_cheb, (p.even_identification hs N _).1, A.cheb_diag p.left.transient hx] at eq
  omega

theorem preserves_ray {x : I} (hx : A.Endpoint x) (n : ℕ) :
    A.Endpoint (B.ray p.right.transient x n) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [B.ray_succ]
    exact p.preserves_endpoint ih (B.up_mem _ _)

/-- At a joint endpoint every bidegree acts by a single simple constituent. -/
theorem simple {x : I} (hx : A.Endpoint x) (hx' : B.Endpoint x) (m n : ℕ) (f : I → ℤ) :
    A.cheb m (B.cheb n f) x =
      f (A.ray p.left.transient (B.ray p.right.transient x n) m) := by
  rw [p.commute_cheb, B.cheb_endpoint p.right.transient hx',
    A.cheb_endpoint p.left.transient (p.preserves_ray hx n)]

/-- A simultaneous choice of cofactor with no action in either coordinate. -/
theorem cofactor (x : I) :
    ∃ e m n, A.Endpoint e ∧ B.Endpoint e ∧
      ∀ f : I → ℤ, A.cheb m (B.cheb n f) e = f x := by
  obtain ⟨y, m, hy, hm⟩ := A.exists_ray p.left.transient x
  obtain ⟨e, n, he, hn⟩ := B.exists_ray p.right.transient y
  have ha : A.Endpoint e := by
    rw [← hn] at hy
    clear hn
    induction n with
    | zero => exact hy
    | succ n ih =>
      apply ih
      rw [B.ray_succ] at hy
      exact p.preserves_endpoint hy (B.back (B.up_mem _ _))
  exact ⟨e, m, n, ha, he, fun f => by rw [p.simple ha he, hn, hm]⟩

/-- It suffices to exclude an old nonconstant factor on each of the axes. -/
theorem product_criterion {x : I}
    (ha : ∀ e n, A.Endpoint e → 0 < n → ¬ ∀ f : I → ℤ, A.cheb n f e = f x)
    (hb : ∀ e n, B.Endpoint e → 0 < n → ¬ ∀ f : I → ℤ, B.cheb n f e = f x)
    (m n : ℕ) :
    ∃ y, ∀ f : I → ℤ, A.cheb m (B.cheb n f) x = f y := by
  have helper (C : Action I) (h : C.Bessel)
      (h' : ∀ e n, C.Endpoint e → 0 < n → ¬ ∀ f : I → ℤ, C.cheb n f e = f x) :
      C.Endpoint x := by
    obtain ⟨e, j, he, hj⟩ := C.exists_ray h.transient x
    cases j with
    | zero => exact (show e = x from hj) ▸ he
    | succ j => exact False.elim (h' e _ he (Nat.succ_pos j)
        (fun f => by rw [C.cheb_endpoint h.transient he, hj]))
  exact ⟨_, p.simple (helper _ p.left ha) (helper _ p.right hb) m n⟩

end Joint

end Paley.Arithmetic.MellinConstituents.Action
