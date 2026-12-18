/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryInertiaReduction
public import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Tactic

/-!
# One test for fixed vectors and cocycles

If the action is close to the identity, the additive error in any coordinate
of a cocycle is strictly smaller than its maximum over the group and the coordinates.
The same argument applies to the action on linear forms.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section

open Topology Filter

variable {G : Type*} [Group G] [TopologicalSpace G]

local notation "E" => PadicAlgCl 2

variable {V : Type*} [AddCommGroup V] [Module E V] {ι : Type*} [Finite ι]

omit [Finite ι] in
theorem norm_sum_small [Fintype ι] (f : ι → E) {r : ℝ} (hr : 0 < r) (h : ∀ i, ‖f i‖ < r) :
    ‖∑ i, f i‖ < r := by
  classical
  suffices ∀ s : Finset ι, ‖∑ i ∈ s, f i‖ < r from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (PadicAlgCl.isNonarchimedean 2 _ _).trans_lt (max_lt (h i) ih)

variable [CompactSpace G] {d : Binary G} {g : G}

theorem OneSign.test (hs : OneSign G) (hd : d.val g ≠ 0) (f : G → ι → E)
    (hf : ∀ i, Continuous fun t ↦ f t i) (h₁ : ∀ i, f 1 i = 0) (hg : ∀ i, f g i = 0)
    (he : ∀ r : ℝ, 0 < r → (∀ t i, ‖f t i‖ ≤ r) →
      ∀ a b i, ‖f (a * b) i - (f a i + f b i)‖ < r) : ∀ t i, f t i = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  intro a j
  by_contra hj
  choose t _ ht using fun i ↦
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (hf i).norm.continuousOn
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k ↦ ‖f (t k) k‖)
    ⟨j, Finset.mem_univ _⟩
  have hb (u : G) (k : ι) : ‖f u k‖ ≤ ‖f (t i) i‖ :=
    (ht k (Set.mem_univ u)).trans (hi k (Finset.mem_univ _))
  have hp := (norm_pos_iff.mpr hj).trans_le (hb a j)
  obtain ⟨e, hu, hv⟩ := binary_of_error (fun u ↦ f u i) (hf i) (h₁ i) (t i)
    (norm_pos_iff.mp hp) (fun u ↦ hb u i) (fun b c ↦ he _ hp hb b c i)
  exact hu (hs d e g hd (hv g (hg i)) (t i))

/-- Matrix coefficients of a continuous action, without a topology on the vector space. -/
def ContinuousAction (ρ : G → Module.End E V) : Prop :=
  ∀ (p : Module.Dual E V) (v : V), Continuous fun t ↦ p (ρ t v)

def Close (B : Module.Basis ι E V) (ρ : G → Module.End E V) :=
  ∀ t i j, ‖B.coord i (ρ t (B j) - B j)‖ < 1

omit [CompactSpace G] [TopologicalSpace G] [Finite ι] in
theorem expand [Fintype ι] {B : Module.Basis ι E V} (p : Module.Dual E V) (v : V) :
    p v = ∑ j, B.coord j v * p (B j) := by
  conv_lhs => rw [← B.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]

variable {B : Module.Basis ι E V} {ρ : G → Module.End E V}

theorem OneSign.cocycle (hs : OneSign G) (hd : d.val g ≠ 0) (hc : Close B ρ)
    (f : G → V) (hf : ∀ i, Continuous fun t ↦ B.coord i (f t)) (h₁ : f 1 = 0) (hg : f g = 0)
    (hm : ∀ a b, f (a * b) = f a + ρ a (f b)) : ∀ t, f t = 0 := by
  let _ := Fintype.ofFinite ι
  have h : ∀ t i, B.coord i (f t) = 0 := by
    refine hs.test hd (fun t i ↦ B.coord i (f t)) hf (by simp [h₁]) (by simp [hg]) ?_
    intro r hr hb a b i
    let p := (B.coord i).comp (ρ a) - B.coord i
    rw [hm, map_add, add_sub_add_left_eq_sub]
    change ‖p (f b)‖ < r
    rw [expand (B := B)]
    refine norm_sum_small _ hr (fun j ↦ ?_)
    rw [norm_mul]
    have hj : ‖p (B j)‖ < 1 := by simpa [p] using hc a i j
    exact (mul_le_mul_of_nonneg_right (hb b j) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right hr hj)
  intro t
  rw [← B.sum_repr (f t)]
  change ∑ i, B.coord i (f t) • B i = 0
  simp [h]

theorem OneSign.dual (hs : OneSign G) (hd : d.val g ≠ 0) (hc : Close B ρ)
    (hm : ∀ a b v, ρ (a * b) v = ρ a (ρ b v)) (h₁ : ∀ v, ρ 1 v = v)
    (hc' : ContinuousAction ρ) (p : Module.Dual E V) (hg : ∀ v, p (ρ g v) = p v) :
    ∀ t v, p (ρ t v) = p v := by
  let _ := Fintype.ofFinite ι
  let f (t : G) := p.comp (ρ t) - p
  have h : ∀ t i, f t (B i) = 0 := by
    refine hs.test hd (fun t i ↦ f t (B i)) (fun i ↦ (hc' p (B i)).sub continuous_const)
      (by simp [f, h₁]) (by simp [f, hg]) ?_
    intro r hr hb a b i
    have he : f (a * b) (B i) - (f a (B i) + f b (B i)) = f a (ρ b (B i) - B i) := by
      simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, hm, map_sub]
      abel
    rw [he, expand (B := B)]
    refine norm_sum_small _ hr (fun j ↦ ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hb a j) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hr (hc b j i))
  intro t v
  rw [← sub_eq_zero]
  change f t v = 0
  rw [expand (B := B)]
  simp [h]

end

end Paley.Arithmetic.Ordinary
