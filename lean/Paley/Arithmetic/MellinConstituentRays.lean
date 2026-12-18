/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# A criterion for the constituents of a self-dual action to form rays

The vertices represent simple objects, and a list records multiplicities.
The dimension doubles under the action.
A Green function at each vertex excludes branching and cycles.
No classification of graphs of spectral radius two is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinConstituents

variable {I : Type*}

/-- The list at a vertex gives the result of one application of the generator. -/
structure Action (I : Type*) where
  dim : I → ℕ
  step : I → List I
  pos : ∀ x, 0 < dim x
  back : ∀ {x y}, y ∈ step x → x ∈ step y
  twice : ∀ x, ((step x).map dim).sum = 2 * dim x

namespace Action

variable (A : Action I)

/-- The integer Green function at a specified vertex, with the pole equation separate. -/
structure Green (x : I) where
  value : I → ℕ
  pole : ((A.step x).map value).sum + 1 = 2 * value x
  away : ∀ y, y ≠ x → ((A.step y).map value).sum = 2 * value y

/-- Existence of a Green function at every vertex. -/
def Transient : Prop := ∀ x, Nonempty (A.Green x)

private theorem sum_le_of_mem (f : I → ℕ) {x : I} {l : List I} (hx : x ∈ l) :
    f x ≤ (l.map f).sum := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

private theorem half_neighbor {x y z : I} (g : A.Green x) (h : z ∈ A.step y) :
    g.value y ≤ 2 * g.value z := by
  have h' := sum_le_of_mem g.value (A.back h)
  by_cases he : z = x
  · subst z
    have := g.pole
    omega
  · rw [g.away z he] at h'
    exact h'

/-- On a descending edge the other end lies on an unbranched finite arm. -/
private theorem down {x : I} (g : A.Green x) (a b : I)
    (hab : b ∈ A.step a) (h : g.value b < g.value a) (ht : g.value a ≤ g.value x) :
    A.dim b < A.dim a ∧ g.value b * A.dim a = g.value a * A.dim b := by
  have hb : b ≠ x := by rintro rfl; omega
  have e := g.away b hb
  have d := A.twice b
  obtain ⟨l, r, he⟩ := List.append_of_mem (A.back hab)
  rw [he] at e d
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at e d
  have hd : ((l ++ r).map A.dim).sum + A.dim a = 2 * A.dim b := by
    rw [List.map_append, List.sum_append]
    omega
  have hg : ((l ++ r).map g.value).sum + g.value a = 2 * g.value b := by
    rw [List.map_append, List.sum_append]
    omega
  have hm : ∀ z ∈ l ++ r, z ∈ A.step b := by
    intro z hz
    rw [he]
    simp only [List.mem_append, List.mem_cons] at hz ⊢
    tauto
  have hh : ∀ z ∈ l ++ r, g.value b ≤ 2 * g.value z :=
    fun z hz => A.half_neighbor g (hm z hz)
  generalize l ++ r = u at hd hg hh hm
  match u with
  | [] =>
    simp only [List.map_nil, List.sum_nil, zero_add] at hd hg
    constructor
    · have := A.pos b
      omega
    · rw [hd, hg]; ring
  | [c] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hd hg
    have ih := down g b c (hm c (by simp)) (by omega) (by omega)
    constructor
    · omega
    · nlinarith [ih.2]
  | c :: d :: v =>
    have h₁ := hh c (by simp)
    have h₂ := hh d (by simp)
    simp only [List.map_cons, List.sum_cons] at hg
    omega
termination_by g.value a

private theorem exists_large {x : I} (g : A.Green x) :
    ∃ y ∈ A.step x, g.value x ≤ g.value y := by
  by_contra! h
  have e : ((A.step x).map fun y => g.value y * A.dim x).sum =
      ((A.step x).map fun y => g.value x * A.dim y).sum := by
    apply congrArg List.sum
    exact List.map_congr_left fun y hy => (A.down g x y hy (h y hy) le_rfl).2
  rw [List.sum_map_mul_right, List.sum_map_mul_left, A.twice] at e
  have eq := congrArg (· * A.dim x) g.pole
  nlinarith [A.pos x]

/-- Every vertex has a unique larger neighbor and at most one smaller neighbor. -/
theorem shape (h : A.Transient) (x : I) :
    ∃ y, A.dim x < A.dim y ∧
      (A.step x = [y] ∨ ∃ z, A.dim z < A.dim x ∧ (A.step x).Perm [y, z]) := by
  obtain ⟨g⟩ := h x
  obtain ⟨y, hy, hxy⟩ := A.exists_large g
  obtain ⟨l, r, he⟩ := List.append_of_mem hy
  have hp : (A.step x).Perm (y :: (l ++ r)) := by
    rw [he]
    exact List.perm_middle
  have hm : ∀ z ∈ l ++ r, z ∈ A.step x :=
    fun z hz => hp.mem_iff.mpr (List.mem_cons_of_mem _ hz)
  have hd := (hp.map A.dim).sum_eq.symm.trans (A.twice x)
  have hg := g.pole
  rw [(hp.map g.value).sum_eq] at hg
  simp only [List.map_cons, List.sum_cons] at hd hg
  have hh : ∀ z ∈ l ++ r, g.value x ≤ 2 * g.value z :=
    fun z hz => A.half_neighbor g (hm z hz)
  generalize l ++ r = u at hd hg hh hm hp
  match u with
  | [] =>
    simp only [List.map_nil, List.sum_nil] at hd
    exact ⟨y, by have := A.pos x; omega, Or.inl (List.perm_singleton.mp hp)⟩
  | [z] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hd hg
    have hz := (A.down g x z (hm z (by simp)) (by omega) le_rfl).1
    exact ⟨y, by omega, Or.inr ⟨z, hz, hp⟩⟩
  | z :: w :: v =>
    have h₁ := hh z (by simp)
    have h₂ := hh w (by simp)
    simp only [List.map_cons, List.sum_cons] at hg
    omega

/-- A vertex with no lower neighbor. -/
def Endpoint (x : I) : Prop := ∃ y, A.step x = [y]

/-- The larger neighbor of a vertex. -/
noncomputable def up (h : A.Transient) (x : I) : I := (A.shape h x).choose

theorem up_spec (h : A.Transient) (x : I) :
    A.dim x < A.dim (A.up h x) ∧
      (A.step x = [A.up h x] ∨
        ∃ z, A.dim z < A.dim x ∧ (A.step x).Perm [A.up h x, z]) :=
  (A.shape h x).choose_spec

theorem up_mem (h : A.Transient) (x : I) : A.up h x ∈ A.step x := by
  rcases (A.up_spec h x).2 with hx | ⟨z, _, e⟩
  · simp [hx]
  · exact e.mem_iff.mpr (by simp)

theorem up_dim (h : A.Transient) (x : I) : A.dim x < A.dim (A.up h x) :=
  (A.up_spec h x).1

theorem up_of_lt (h : A.Transient) {x y : I} (hy : y ∈ A.step x) (hd : A.dim x < A.dim y) :
    A.up h x = y := by
  have dx := A.up_dim h x
  rcases (A.up_spec h x).2 with hx | ⟨z, hz, e⟩
  · rw [hx, List.mem_singleton] at hy
    exact hy.symm
  · rw [e.mem_iff] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · rfl
    · omega

theorem step_up (h : A.Transient) (x : I) :
    (A.step (A.up h x)).Perm [A.up h (A.up h x), x] := by
  have hx := A.back (A.up_mem h x)
  have d := A.up_dim h x
  have e := A.up_dim h (A.up h x)
  rcases (A.up_spec h (A.up h x)).2 with hz | ⟨z, _, hperm⟩
  · rw [hz, List.mem_singleton] at hx
    exact False.elim (by rw [← hx] at e; omega)
  · rw [hperm.mem_iff] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl
    · rw [← hx] at e
      omega
    · exact hperm

theorem endpoint_step (h : A.Transient) {x : I} (hx : A.Endpoint x) :
    A.step x = [A.up h x] := by
  obtain ⟨y, r⟩ := hx
  have hy := A.up_mem h x
  rw [r, List.mem_singleton] at hy
  rw [r, hy]

theorem endpoint_dim (h : A.Transient) {x : I} (hx : A.Endpoint x) :
    A.dim (A.up h x) = 2 * A.dim x := by
  simpa [A.endpoint_step h hx] using A.twice x

theorem lower_of_not_endpoint (h : A.Transient) {x : I} (hx : ¬ A.Endpoint x) :
    ∃ z, A.dim z < A.dim x ∧ (A.step x).Perm [A.up h x, z] ∧ A.up h z = x := by
  rcases (A.up_spec h x).2 with r | ⟨z, hz, e⟩
  · exact False.elim (hx ⟨_, r⟩)
  exact ⟨z, hz, e, A.up_of_lt h (A.back (e.mem_iff.mpr (by simp))) hz⟩

/-- Following the upper edges of the ray. -/
noncomputable def ray (h : A.Transient) (x : I) (n : ℕ) : I := (A.up h)^[n] x

@[simp] theorem ray_zero (h : A.Transient) (x : I) : A.ray h x 0 = x := rfl

theorem ray_succ (h : A.Transient) (x : I) (n : ℕ) :
    A.ray h x (n + 1) = A.up h (A.ray h x n) := Function.iterate_succ_apply' _ _ _

theorem ray_strictMono (h : A.Transient) (x : I) : StrictMono (fun n => A.dim (A.ray h x n)) :=
  strictMono_nat_of_lt_succ fun n => by rw [A.ray_succ]; exact A.up_dim h _

theorem ray_dim (h : A.Transient) {x : I} (hx : A.Endpoint x) (n : ℕ) :
    A.dim (A.ray h x n) = (n + 1) * A.dim x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [ray] using A.endpoint_dim h hx
  | more n ih ih' =>
    have e := ((A.step_up h (A.ray h x n)).map A.dim).sum_eq.symm.trans (A.twice _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ← A.ray_succ, ih, ih'] at e
    nlinarith

theorem exists_ray (h : A.Transient) (x : I) :
    ∃ e n, A.Endpoint e ∧ A.ray h e n = x := by
  by_cases hx : A.Endpoint x
  · exact ⟨x, 0, hx, rfl⟩
  obtain ⟨z, hz, _, r⟩ := A.lower_of_not_endpoint h hx
  obtain ⟨e, n, he, hn⟩ := exists_ray h z
  exact ⟨e, n + 1, he, by rw [A.ray_succ, hn, r]⟩
termination_by A.dim x

/-- Apply the generator to integer-valued functions on the vertices. -/
def act (f : I → ℤ) (x : I) : ℤ := ((A.step x).map f).sum

theorem act_add (f g : I → ℤ) : A.act (f + g) = A.act f + A.act g := by
  funext x
  simp only [act, Pi.add_apply]
  induction A.step x with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]; ring

theorem act_sub (f g : I → ℤ) : A.act (f - g) = A.act f - A.act g := by
  rw [eq_sub_iff_add_eq, ← A.act_add, sub_add_cancel]

theorem act_endpoint (h : A.Transient) {x : I} (hx : A.Endpoint x) (f : I → ℤ) :
    A.act f x = f (A.up h x) := by simp [act, A.endpoint_step h hx]

theorem act_up (h : A.Transient) (x : I) (f : I → ℤ) :
    A.act f (A.up h x) = f (A.up h (A.up h x)) + f x := by
  rw [act, ((A.step_up h x).map f).sum_eq]
  simp

/-- Chebyshev polynomials of the second kind evaluated at half the generator. -/
def cheb : ℕ → (I → ℤ) → I → ℤ
  | 0, f => f
  | 1, f => A.act f
  | n + 2, f => A.act (cheb (n + 1) f) - cheb n f

theorem cheb_act (n : ℕ) (f : I → ℤ) : A.cheb n (A.act f) = A.act (A.cheb n f) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih ih' => rw [cheb, cheb, A.act_sub, ih, ih']

/-- At an endpoint all the Chebyshev transforms are simple, in every degree. -/
theorem cheb_endpoint (h : A.Transient) {x : I} (hx : A.Endpoint x) (n : ℕ) (f : I → ℤ) :
    A.cheb n f x = f (A.ray h x n) := by
  induction n using Nat.twoStepInduction generalizing f with
  | zero => rfl
  | one => exact A.act_endpoint h hx f
  | more n ih ih' =>
    rw [cheb, ← A.cheb_act, Pi.sub_apply, ih, ih', A.ray_succ h x n, A.act_up,
      A.ray_succ h x (n + 1), A.ray_succ h x n, add_sub_cancel_right]

theorem cheb_simple_iff (h : A.Transient) (x : I) :
    (∀ n, ∃ y, ∀ f : I → ℤ, A.cheb n f x = f y) ↔ A.Endpoint x := by
  refine ⟨?_, fun hx n => ⟨_, A.cheb_endpoint h hx n⟩⟩
  intro p
  by_contra hx
  obtain ⟨z, _, e, _⟩ := A.lower_of_not_endpoint h hx
  obtain ⟨y, hy⟩ := p 1
  have he := hy (fun _ => 1)
  rw [cheb, act, (e.map _).sum_eq] at he
  simp at he

end Action

end Paley.Arithmetic.MellinConstituents
