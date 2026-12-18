/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConstituentGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Local separation of commuting actions.
The argument from MellinConstituentGrid needs only a difference at degree two here.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinConstituents.Action

variable {I : Type*} (A B : Action I)

structure Commuting : Prop where
  left : A.Bessel
  right : B.Bessel
  commute : ∀ f, A.act (B.act f) = B.act (A.act f)

namespace Commuting

variable {A B} (p : A.Commuting B)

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

theorem symm : B.Commuting A where
  left := p.right
  right := p.left
  commute f := (p.commute f).symm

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

theorem preserve {x y : I} (hx : A.Endpoint x) (hy : y ∈ B.step x)
    (h : ∃ f, A.act (A.act f) x ≠ B.act (B.act f) x) : A.Endpoint y := by
  by_contra hn
  obtain ⟨z, hz, he⟩ := p.predecessor_endpoint hx hy hn
  have hs := p.swap_step hx hy hn hz he
  obtain ⟨f, hf⟩ := h
  apply hf
  rw [(hs _).1, p.commute f, (hs _).2]

end Commuting

end Paley.Arithmetic.MellinConstituents.Action
