/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryInertiaCocycle
public import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic

/-!
# Averaging over a finite set of cosets

A fixed linear form for a subgroup can be averaged without changing its value
on a globally fixed vector. The same averaging operation solves an affine lifting
equation on the whole group once it holds on the subgroup.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section

local notation "E" => PadicAlgCl 2

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module E V]
  {ρ : Representation E G V}

variable (H : Subgroup G) [H.FiniteIndex]

local instance qfin : Fintype (G ⧸ H) := H.fintypeQuotientOfFiniteIndex

def average (f : G → V) := (Fintype.card (G ⧸ H) : E)⁻¹ • ∑ q : G ⧸ H, f q.out

theorem average_const (v : V) : average H (fun _ ↦ v) = v := by
  have hn : (Fintype.card (G ⧸ H) : E) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [average, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul E,
    inv_smul_smul₀ hn]

theorem average_add (f t : G → V) :
    average H (fun g ↦ f g + t g) = average H f + average H t := by
  simp only [average, Finset.sum_add_distrib, smul_add]

theorem average_map {Y : Type*} [AddCommGroup Y] [Module E Y]
    (f : G → V) (p : V →ₗ[E] Y) : average H (fun g ↦ p (f g)) = p (average H f) := by
  simp only [average, map_smul, map_sum]

theorem average_invariant (f : G → V) (hf : ∀ t, ∀ s ∈ H, f (t * s) = f t) (a : G) :
    average H (fun t ↦ f (a * t)) = average H f := by
  unfold average
  congr 1
  refine Fintype.sum_equiv (MulAction.toPerm a) _ _ (fun q ↦ ?_)
  have he : (QuotientGroup.mk (a * q.out) : G ⧸ H) =
      QuotientGroup.mk ((MulAction.toPerm a) q).out := by
    have ho (x : G ⧸ H) : QuotientGroup.mk x.out = x := Quotient.out_eq x
    rw [ho, MulAction.toPerm_apply]
    change a • (QuotientGroup.mk q.out : G ⧸ H) = _
    rw [ho]
  simpa only [mul_inv_cancel_left] using (hf (a * q.out) _ (QuotientGroup.eq.mp he)).symm

variable {H}

theorem average_dual (p : Module.Dual E V) (hp : ∀ t ∈ H, ∀ v, p (ρ t v) = p v)
    (x : V) (hx : ∀ t, ρ t x = x) :
    ∃ q : Module.Dual E V, (∀ t v, q (ρ t v) = q v) ∧ q x = p x := by
  let f (t : G) := p.comp (ρ t⁻¹)
  have hf (t : G) (s : G) (hs : s ∈ H) : f (t * s) = f t := by
    ext v
    simp only [f, LinearMap.comp_apply, mul_inv_rev, map_mul, mul_apply_eq_comp,
      hp _ (H.inv_mem hs)]
  refine ⟨average H f, fun t v ↦ ?_, ?_⟩
  · change (ρ t).dualMap (average H f) v = _
    rw [← average_map, ← average_invariant H f hf t⁻¹]
    simp only [f, mul_inv_rev, inv_inv, map_mul]
    rfl
  change (Module.Dual.eval E V x) (average H f) = _
  rw [← average_map]
  simpa only [f, Module.Dual.eval_apply, LinearMap.comp_apply, hx] using
    average_const H (p x)

theorem average_lift (x : V) (hx : ∀ t, ρ t x = x) {c : G → E}
    (hc : ∀ t s, c (t * s) = c t + c s) (w : V)
    (hw : ∀ s ∈ H, ρ s w = w + c s • x) :
    ∃ v : V, ∀ t, ρ t v = v + c t • x := by
  let f (t : G) := ρ t w - c t • x
  have hf (t : G) (s : G) (hs : s ∈ H) : f (t * s) = f t := by
    simp only [f, map_mul, mul_apply_eq_comp, hw _ hs, map_add, map_smul, hx, hc, add_smul]
    abel
  refine ⟨average H f, fun t ↦ ?_⟩
  conv_rhs => lhs; rw [← average_invariant H f hf t]
  rw [← average_const H (c t • x), ← average_add, ← average_map]
  congr 1
  funext u
  simp only [f, map_sub, map_mul, mul_apply_eq_comp, hc, add_smul, map_smul, hx]
  abel

variable {ι : Type*} {c : G → E} [TopologicalSpace G] {B : Module.Basis ι E V} [Finite ι]

theorem lift_on [CompactSpace H] (hs : OneSign H)
    (hd : ∃ g, ∃ d : Binary H, d.val g ≠ 0 ∧ c g.val ≠ 0)
    (hc : ∀ t s, c (t * s) = c t + c s) (hcc : Continuous c)
    (hm : Close B fun s : H ↦ ρ s.val) (hr : ContinuousAction ρ)
    (x : V) (hx : ∀ t, ρ t x = x)
    (ha : ∀ p : Module.Dual E V, (∀ t v, p (ρ t v) = p v) → p x = 0) :
    ∃ v : V, ∀ t, ρ t v = v + c t • x := by
  obtain ⟨g, d, he, hg⟩ := hd
  have hr' : ContinuousAction fun t : H ↦ ρ t.val :=
    fun p v ↦ (hr p v).comp continuous_subtypeVal
  have hmem : c g.val • x ∈ LinearMap.range (ρ g.val - 1) := by
    by_contra h
    obtain ⟨p, hp, hker⟩ := Submodule.exists_le_ker_of_notMem h
    have hpg (v : V) : p (ρ g.val v) = p v := by
      have e := LinearMap.mem_ker.mp (hker (LinearMap.mem_range_self (ρ g.val - 1) v))
      change p (ρ g.val v - v) = 0 at e
      simpa only [map_sub, sub_eq_zero] using e
    have hh := hs.dual he hm (fun a b w ↦ by rw [Subgroup.coe_mul, map_mul]; rfl)
      (fun w ↦ by rw [Subgroup.coe_one, map_one]; rfl) hr' p hpg
    obtain ⟨q, hq, eq⟩ := average_dual (H := H) p (fun t ht ↦ hh ⟨t, ht⟩) x hx
    apply hp
    rw [map_smul, ← eq, ha q hq, smul_zero]
  obtain ⟨w, hw⟩ := hmem
  change ρ g.val w - w = c g.val • x at hw
  let f (s : H) := ρ s.val w - w - c s.val • x
  have hm' (a b : H) : f (a * b) = f a + ρ a.val (f b) := by
    simp only [f, Subgroup.coe_mul, map_mul, mul_apply_eq_comp, hc, map_sub, map_smul, hx, add_smul]
    abel
  have hf (i : ι) : Continuous fun s : H ↦ B.coord i (f s) := by
    simp only [f, map_sub, map_smul, smul_eq_mul]
    exact ((hr' (B.coord i) w).sub continuous_const).sub
      ((hcc.comp continuous_subtypeVal).mul continuous_const)
  have h₁ : c 1 = 0 := by simpa using (hc 1 1).symm
  have hl := hs.cocycle he hm f hf (by simp [f, h₁]) (by simp [f, hw]) hm'
  apply average_lift (H := H) x hx hc w
  intro s hs
  have := sub_eq_zero.mp (hl ⟨s, hs⟩)
  exact sub_eq_iff_eq_add'.mp this

open Topology Filter

theorem SmallInertia.lift [IsTopologicalGroup G] [CompactSpace G] [ZeroDimensionalSpace G]
    [FiniteDimensional E V] (hs : SmallInertia G) (hr : ContinuousAction ρ)
    (hc : ∀ t s, c (t * s) = c t + c s) (hcc : Continuous c) (hn : ∃ g, c g ≠ 0)
    (x : V) (hx : ∀ t, ρ t x = x)
    (ha : ∀ p : Module.Dual E V, (∀ t v, p (ρ t v) = p v) → p x = 0) :
    ∃ v : V, ∀ t, ρ t v = v + c t • x := by
  let A := Module.finBasis E V
  have hsmall : ∀ᶠ t in 𝓝 (1 : G), ∀ i j, ‖A.coord i (ρ t (A j) - A j)‖ < 1 := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    simp only [map_sub]
    exact ((hr (A.coord i) (A j)).sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds (by simp))
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp hsmall
  obtain ⟨J, hj⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho hu
  let S := J.toOpenSubgroup
  have : S.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : CompactSpace S.toSubgroup := isCompact_iff_compactSpace.mp S.isClosed.isCompact
  obtain ⟨a, ha'⟩ := hn
  obtain ⟨n, hpos, -, han⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero (H := S.toSubgroup)) a
  have hpow (k : ℕ) : c (a ^ k) = (k : E) * c a := by
    induction k with
    | zero => simp [show c 1 = 0 by simpa using (hc 1 1).symm]
    | succ k ih => rw [pow_succ, hc, ih, Nat.cast_succ, add_mul, one_mul]
  have hx' : c (a ^ n) ≠ 0 := by
    rw [hpow]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') ha'
  obtain ⟨d, g, hd, hg⟩ := binary_of_additive (fun t : S.toSubgroup ↦ c t.val)
    (hcc.comp continuous_subtypeVal) (fun t s ↦ hc _ _) ⟨⟨_, han⟩, hx'⟩
  exact lift_on (B := A) (hs S.toSubgroup) ⟨g, d, hd, hg⟩ hc hcc
    (fun t ↦ hU (hj t.property)) hr x hx ha

end

end Paley.Arithmetic.Ordinary
