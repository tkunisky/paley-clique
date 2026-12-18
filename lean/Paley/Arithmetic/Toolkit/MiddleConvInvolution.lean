/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.MiddleConvolutionAlgebra
public import Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.Toolkit.MiddleConvolutionAlgebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Inversion of multiplicative middle convolution

We use Definition 2.3 and Theorem 2.4 of Dettweiler and Reiter (2003).
The inverse sums the variations of the rows of representatives.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MiddleConvolution
open Module LinearMap
variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V] {r : ℕ}
variable (A : Fin r → V ≃ₗ[E] V) (a : E)

/-- The common eigenspace in Definition 2.3 is zero. -/
def CondStar := ∀ t : E, t ≠ 0 → ∀ k, star A t k

def CondDoubleStar := ∀ t : E, t ≠ 0 → ∀ k, costar A t k

def SimpleTuple : Prop :=
  Nontrivial V ∧ ∀ U : Submodule E V, (∀ j x, x ∈ U → A j x ∈ U) → U = ⊥ ∨ U = ⊤

def TwoActive : Prop := ∃ i j, i ≠ j ∧ A i ≠ 1 ∧ A j ≠ 1

private theorem scalar_exception (k : Fin r) (t : E) (ht : t ≠ 0)
    (h : ∀ j x, (if j = k then t else 1) • A j x = x)
    (hi : SimpleTuple A) (hd : 1 < finrank E V ∨ TwoActive A) : False := by
  have hu (U : Submodule E V) (j : Fin r) (x : V) (hx : x ∈ U) : A j x ∈ U := by
    have hn : (if j = k then t else 1) ≠ 0 := by split <;> simp [ht]
    have hm := U.smul_mem (if j = k then t else 1)⁻¹ hx
    rwa [← h j x, inv_smul_smul₀ hn] at hm
  rcases hd with hd | ⟨i, j, hij, hi', hj'⟩
  · have := hi.1
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    rcases hi.2 (Submodule.span E {x}) (hu _) with he | he
    · exact hx (he ▸ Submodule.mem_span_singleton_self x : x ∈ (⊥ : Submodule E V))
    have he' := finrank_span_singleton (K := E) hx
    rw [he, finrank_top] at he'
    omega
  · have he (l : Fin r) (hl : A l ≠ 1) : l = k := by
      by_contra hn
      apply hl
      ext x
      simpa [hn] using h l x
    exact hij ((he i hi').trans (he j hj').symm)

theorem conditions (hi : SimpleTuple A) (hd : 1 < finrank E V ∨ TwoActive A) :
    CondStar A ∧ CondDoubleStar A := by
  constructor
  · intro t ht k x hx ho
    let U := Submodule.span E {x}
    have he (j : Fin r) (y : V) (hy : y ∈ U) :
        (if j = k then t else 1) • A j y = y := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul, smul_comm]
      congr 1
      split
      · subst j; exact hx
      · rename_i h
        rw [one_smul]
        exact sub_eq_zero.mp (ho j h)
    rcases hi.2 U (by
      intro j y hy
      have hn : (if j = k then t else 1) ≠ 0 := by split <;> simp [ht]
      have hm := U.smul_mem (if j = k then t else 1)⁻¹ hy
      rwa [← he j y hy, inv_smul_smul₀ hn] at hm) with h | h
    · have hm : x ∈ U := Submodule.mem_span_singleton_self _
      rwa [h, Submodule.mem_bot] at hm
    exact (scalar_exception A k t ht (fun j y => he j y (by rw [h]; trivial)) hi hd).elim
  · intro t ht k
    let U := range (t • (A k).toLinearMap - 1) ⊔
      (⨆ j, ⨆ _ : j ≠ k, range (d A j))
    have he (j : Fin r) (x : V) : (if j = k then t else 1) • A j x - x ∈ U := by
      split
      · subst j; exact Submodule.mem_sup_left ⟨x, rfl⟩
      · rename_i h
        rw [one_smul]
        exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j
          (Submodule.mem_iSup_of_mem h (mem_range_self (d A j) x)))
    rcases hi.2 U (by
      intro j x hx
      have hn : (if j = k then t else 1) ≠ 0 := by split <;> simp [ht]
      have hm := U.smul_mem (if j = k then t else 1)⁻¹ (U.add_mem (he j x) hx)
      rwa [sub_add_cancel, inv_smul_smul₀ hn] at hm) with h | h
    · rw [h] at he
      exact (scalar_exception A k t ht (fun j x => sub_eq_zero.mp (he j x)) hi hd).elim
    exact h

/-- The residual of a row is independent of the representative. -/
theorem vanish (v : Fin r → V) (hv : v ∈ relations A a) (i : Fin r) :
    d A i (row A a i v) = 0 := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add, (mem_L A a y).mp hy, add_zero, row_apply, tail_K A x hx, tail_K A x hx]
  simp [(mem_K A x).mp hx]

theorem row_zero (hb : a ≠ 1) (v : Fin r → V) :
    q A a v = 0 ↔ ∀ i, d A i (row A a i v) = 0 := by
  rw [q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · exact vanish A a v
  · intro h
    let x := fun i => (a - 1)⁻¹ • row A a i v
    have hx : x ∈ K A := (mem_K A x).mpr fun i => by simp [x, h]
    refine Submodule.mem_sup.mpr ⟨x, hx, v - x, ?_, add_sub_cancel _ _⟩
    rw [mem_L]
    intro i
    rw [map_sub, row_apply A a i x, tail_K A x hx, tail_K A x hx]
    simp [x, smul_inv_smul₀ (sub_ne_zero.mpr hb)]

def residual (i : Fin r) : MC A a →ₗ[E] V :=
  (relations A a).liftQ ((d A i).comp (row A a i)) fun v hv =>
    vanish A a v hv i

variable (ha : a ≠ 0) (hb : a ≠ 1)
local notation "I" => insertCoord A a
local notation "R" => residual A a
local notation "C" => middle A a ha

private theorem cross (i j : Fin r) (h : i ≠ j) (x : V) :
    row A a i (slot E j x) = (if i < j then 1 else a) • d A j x := by
  rw [row_apply, tail_slot, tail_slot, ite_eq_left (Nat.zero_le _),
    show slot E j x i = 0 by simp [slot, Pi.single_eq_of_ne h]]
  by_cases e : i < j
  · rw [ite_eq_left (show i.val + 1 ≤ j.val from e), ite_eq_left e]
    module
  · simp [e, show ¬ i.val + 1 ≤ j.val from e]

private theorem expand {W : Type*} [AddCommGroup W] [Module E W] (v : Fin r → W) :
    v = ∑ i, slot E i (v i) := by
  ext j
  simp [Finset.sum_apply, slot, Pi.single_apply]

private theorem joint [NeZero r] (hs : CondStar A) (x : V)
    (h : ∀ i, d A i x = 0) : x = 0 :=
  hs 1 one_ne_zero 0 x (by rw [one_smul]; exact sub_eq_zero.mp (h 0)) fun j _ => h j

private theorem total [NeZero r] (hc : CondDoubleStar A) (U : Submodule E V)
    (h : ∀ i x, d A i x ∈ U) : U = ⊤ := by
  apply top_unique
  have ht := hc 1 one_ne_zero 0
  rw [costar, one_smul] at ht
  rw [← ht]
  exact sup_le (by rintro _ ⟨x, rfl⟩; exact h 0 x)
    (iSup_le fun i => iSup_le fun _ => by rintro _ ⟨x, rfl⟩; exact h i x)

private theorem criterion [NeZero r] (hs : CondStar A) (v : Fin r → V) :
    q A a v = 0 ↔ ∀ i, d A i (row A a i v) = 0 := by
  by_cases h : a = 1
  · subst a
    rw [q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨vanish A 1 v, fun hv => Submodule.mem_sup_right ?_⟩
    rw [mem_L]
    simp only [row_apply, one_smul, sub_self, zero_smul, add_zero] at hv ⊢
    exact fun _ => joint A hs _ hv
  exact row_zero A a h v

private theorem separate [NeZero r] (hs : CondStar A) (y : MC A a)
    (h : ∀ i, R i y = 0) : y = 0 := by
  obtain ⟨v, rfl⟩ := (relations A a).mkQ_surjective y
  exact (criterion A a hs v).mpr h

include ha in
private theorem insert_all [NeZero r] (hs : CondStar A) (i : Fin r) :
    ker (I i) = ker (d A i) := by
  by_cases h : a = 1
  · subst a
    ext x
    rw [mem_ker, insertCoord, comp_apply, criterion A 1 hs, mem_ker]
    simp only [row_apply, tail_slot, Nat.zero_le, ↓reduceIte, one_smul, sub_self, zero_smul,
      add_zero]
    exact ⟨joint A hs _, fun e j => by rw [e, map_zero]⟩
  exact insert_ker A a ha h i (hs a ha i)

variable [FiniteDimensional E V]

private theorem diff (i : Fin r) (v : Fin r → V) :
    d C i (q A a v) = I i (row A a i v) := by
  change T A a ha i (q A a v) - q A a v = _
  rw [T_mk, ← map_sub]
  exact congrArg (q A a) (variation A a i v)

omit [FiniteDimensional E V] in
private theorem res_diag (i : Fin r) (x : V) :
    R i (I i x) = a • A i (d A i x) - d A i x := by
  change d A i (row A a i (slot E i x)) = _
  rw [row_slot]
  simp [d, smul_sub]
  abel

omit [FiniteDimensional E V] in
private theorem res_cross (i j : Fin r) (h : i ≠ j) (x : V) :
    R i (I j x) = (if i < j then 1 else a) • d A i (d A j x) := by
  change d A i (row A a i (slot E j x)) = _
  rw [cross A a i j h, map_smul]

private theorem diff_cross (i j : Fin r) (h : i ≠ j) (x : V) :
    d C i (I j x) = (if i < j then 1 else a) • I i (d A j x) := by
  rw [insertCoord, comp_apply, diff, cross A a i j h, map_smul]

private theorem res_diff (i j : Fin r) (y : MC A a) :
    R i (d C j y) = if i = j then a • A i (R i y) - R i y
      else (if i < j then 1 else a) • d A i (R j y) := by
  obtain ⟨v, rfl⟩ := (relations A a).mkQ_surjective y
  rw [diff]
  split
  · subst j; exact res_diag A a i _
  · rename_i h; exact res_cross A a i j h _

def collapse : (Fin r → MC A a) →ₗ[E] V :=
  ∑ i, (residual A a i).comp (proj i)

omit [FiniteDimensional E V] in
theorem collapse_slot (i : Fin r) (y : MC A a) :
    collapse A a (slot E i y) = R i y := by
  rw [collapse, LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp [slot]
  · intro j _ h
    simp [slot, Pi.single_eq_of_ne h]
  · simp

theorem collapse_row (i : Fin r) (v : Fin r → MC A a) :
    R i (row C a⁻¹ i v) = d A i (collapse A a v) := by
  conv_lhs => rw [expand (E := E) v, map_sum, map_sum]
  conv_rhs => rw [expand (E := E) v, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [collapse_slot]
  by_cases h : i = j
  · subst j
    rw [row_slot, map_sub, map_smul]
    have e := res_diff A a ha i i (v i)
    rw [ite_eq_left rfl, d, LinearMap.sub_apply, one_apply_eq_self,
      LinearEquiv.coe_toLinearMap, map_sub, sub_left_inj] at e
    rw [e, inv_smul_smul₀ ha]
    rfl
  · rw [cross _ _ i j h, map_smul, res_diff, ite_eq_right h]
    split <;> simp [inv_smul_smul₀ ha]

include hb in
theorem collapse_kernel [NeZero r] (hs : CondStar A) :
    relations C a⁻¹ = ker (collapse A a) := by
  ext v
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
    row_zero _ _ (inv_ne_one.mpr hb), mem_ker]
  have he (i : Fin r) (y : MC A a) : d C i y = 0 ↔ R i y = 0 := by
    obtain ⟨w, rfl⟩ := (relations A a).mkQ_surjective y
    rw [diff, ← mem_ker, insert_all A a ha hs i]
    rfl
  simp_rw [he, collapse_row]
  exact ⟨joint A hs _, fun e i => by rw [e, map_zero]⟩

include ha in
omit [FiniteDimensional E V] in
theorem collapse_onto [NeZero r] (hc : CondDoubleStar A) :
    Function.Surjective (collapse A a) := by
  apply range_eq_top.mp
  apply total A hc
  intro i x
  obtain ⟨v, rfl⟩ := range_eq_top.mp (row_onto A a ha i (hc a ha i)) x
  exact ⟨slot E i (q A a v), collapse_slot A a i _⟩

variable [NeZero r] (hs : CondStar A) (hc : CondDoubleStar A)

/-- The inverse is induced by summing the residuals of the second tuple. -/
def inverseEquiv (hs : CondStar A) (hc : CondDoubleStar A) : MC C a⁻¹ ≃ₗ[E] V :=
  (Submodule.quotEquivOfEq _ _ (collapse_kernel A a ha hb hs)).trans
    ((collapse A a).quotKerEquivOfSurjective (collapse_onto A a ha hc))

theorem inverse_action (i : Fin r) (y : MC C a⁻¹) :
    inverseEquiv A a ha hb hs hc (middle C a⁻¹ (inv_ne_zero ha) i y) =
      A i (inverseEquiv A a ha hb hs hc y) := by
  obtain ⟨v, rfl⟩ := (relations C a⁻¹).mkQ_surjective y
  change collapse A a (v + slot E i (row C a⁻¹ i v)) = A i (collapse A a v)
  rw [map_add, collapse_slot, collapse_row]
  exact add_sub_cancel _ _

theorem sign_inverse (h : (-1 : E) ≠ 1) (hs : CondStar A) (hc : CondDoubleStar A) :
    let n : (-1 : E) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    let D := middle A (-1) n
    ∃ e : MC D (-1) ≃ₗ[E] V, ∀ i y, e (middle D (-1) n i y) = A i (e y) := by
  intro n D
  have aux (b : E) (hn : b ≠ 0) (he : (-1 : E)⁻¹ = b) :
      ∃ e : MC D b ≃ₗ[E] V, ∀ i y, e (middle D b hn i y) = A i (e y) := by
    subst b
    exact ⟨_, inverse_action A (-1) n h hs hc⟩
  exact aux _ n (by simp)

private theorem detect (hs : CondStar A) (i : Fin r) (y : MC A a) :
    d C i y = 0 ↔ R i y = 0 := by
  obtain ⟨v, rfl⟩ := (relations A a).mkQ_surjective y
  rw [diff, ← mem_ker, insert_all A a ha hs i]
  rfl

include hs in
theorem middle_star : CondStar C := by
  intro t ht i y hy ho
  have he : d C i y = (t⁻¹ - 1) • y := by
    have e := congrArg (fun z => t⁻¹ • z) hy
    rw [inv_smul_smul₀ ht] at e
    rw [sub_smul, one_smul, ← e]
    rfl
  have hz (j) (h : j ≠ i) := (detect A a ha hs j y).mp (ho j h)
  apply separate A a hs
  intro j
  by_cases hj : j = i
  · subst j
    apply hs (t * a) (mul_ne_zero ht ha) i
    · have e := res_diff A a ha i i y
      rw [he, map_smul, ite_eq_left rfl, sub_smul, one_smul, sub_left_inj] at e
      rw [mul_smul, ← e, smul_inv_smul₀ ht]
    · intro j h
      have e := res_diff A a ha j i y
      rw [he, map_smul, hz j h, smul_zero, ite_eq_right h] at e
      exact (smul_eq_zero.mp e.symm).resolve_left (by split <;> simp [ha])
  exact hz j hj

omit [FiniteDimensional E V] [NeZero r] in
private theorem full_insert (U : Submodule E (MC A a)) (h : ∀ i x, I i x ∈ U) :
    U = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨v, rfl⟩ := (relations A a).mkQ_surjective y
  rw [expand (E := E) v, map_sum]
  exact U.sum_mem fun i _ => h i _

omit [NeZero r] in
include hc in
theorem middle_costar : CondDoubleStar C := by
  intro t ht i
  let U := range (t • (C i).toLinearMap - 1) ⊔
    (⨆ j, ⨆ _ : j ≠ i, range (d C j))
  have hi (x) : t • C i x - x ∈ U := Submodule.mem_sup_left ⟨x, rfl⟩
  have hj (j) (h : j ≠ i) (x : V) : I j x ∈ U := by
    apply Submodule.mem_sup_right
    apply Submodule.mem_iSup_of_mem j
    apply Submodule.mem_iSup_of_mem h
    change _ ∈ range (T A a ha j - 1)
    rw [variation_range A a ha j (hc a ha j)]
    exact mem_range_self _ _
  apply full_insert A a U
  intro j x
  by_cases h : j = i
  · subst j
    suffices ⊤ ≤ U.comap (I i) from this (Submodule.mem_top (x := x))
    rw [← hc (t * a) (mul_ne_zero ht ha) i]
    apply sup_le
    · rintro _ ⟨y, rfl⟩
      change I i ((t * a) • A i y - y) ∈ U
      rw [mul_smul, map_sub, map_smul, ← T_insert A a ha]
      exact hi _
    refine iSup_le fun j => iSup_le fun h => ?_
    rintro _ ⟨y, rfl⟩
    have hm := U.smul_mem t⁻¹ (U.add_mem (hi (I j y)) (hj j h y))
    rw [sub_add_cancel, inv_smul_smul₀ ht] at hm
    have e : d C i (I j y) ∈ U := U.sub_mem hm (hj j h y)
    rw [diff_cross A a ha i j (Ne.symm h)] at e
    split at e
    · rwa [one_smul] at e
    · change I i (d A j y) ∈ U
      simpa only [inv_smul_smul₀ ha] using U.smul_mem a⁻¹ e
  exact hj j h x

include hs in
theorem middle_simple (hi : SimpleTuple A) : SimpleTuple C := by
  constructor
  · have := hi.1
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    by_contra! h
    apply hx
    apply joint A hs
    intro i
    rw [← mem_ker, ← insert_all A a ha hs i, mem_ker]
    exact Subsingleton.elim _ _
  intro U hu
  let W := ⨅ i, U.comap (I i)
  have hw (x) : x ∈ W ↔ ∀ i, I i x ∈ U := Submodule.mem_iInf _
  have hd (i) (x) (hx : I i x ∈ U) : d A i x ∈ W := by
    rw [hw]
    intro j
    have hm := hu i _ hx
    change T A a ha i (I i x) ∈ U at hm
    rw [T_insert, map_smul] at hm
    have hn := U.smul_mem a⁻¹ hm
    rw [inv_smul_smul₀ ha] at hn
    by_cases h : j = i
    · subst j
      change I i (A i x - x) ∈ U
      rw [map_sub]
      exact U.sub_mem hn hx
    have e : d C j (I i x) ∈ U := U.sub_mem (hu j _ hx) hx
    rw [diff_cross A a ha j i h] at e
    split at e
    · rwa [one_smul] at e
    · simpa only [inv_smul_smul₀ ha] using U.smul_mem a⁻¹ e
  rcases hi.2 W (by
    intro i x hx
    have h : A i x - x ∈ W := hd i x ((hw x).mp hx i)
    simpa using W.add_mem h hx) with e | e
  · left
    apply eq_bot_iff.mpr
    intro y hy
    apply separate A a hs
    intro i
    obtain ⟨v, rfl⟩ := (relations A a).mkQ_surjective y
    have h : d C i (q A a v) ∈ U := U.sub_mem (hu i _ hy) hy
    rw [diff] at h
    have hm := hd i _ h
    rw [e] at hm
    exact hm
  right
  exact full_insert A a U fun i x => (hw x).mp (by rw [e]; trivial) i

section Composition
variable (b : E)

omit [NeZero r] in
private theorem compose_row (i : Fin r) (v : Fin r → MC A a) (w : Fin r → V)
    (hw : ∀ j, d A j (w j) = R j (v j)) :
    R i (row C b i v) = d A i (row A (a * b) i w) := by
  conv_lhs => rw [expand (E := E) v, map_sum, map_sum]
  conv_rhs => rw [expand (E := E) w, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : i = j
  · subst j
    have h := res_diff A a ha i i (v i)
    rw [ite_eq_left rfl, d, LinearMap.sub_apply, one_apply_eq_self,
      LinearEquiv.coe_toLinearMap, map_sub, sub_left_inj] at h
    have hd : d A i (A i (w i)) = A i (d A i (w i)) := by simp [d]
    rw [row_slot, row_slot, map_sub, map_smul, h, map_sub, map_smul, hd, hw,
      mul_comm, mul_smul]
  rw [cross _ _ i j e, cross _ _ i j e, map_smul, res_diff, ite_eq_right e,
    map_smul, hw]
  split <;> simp [mul_smul, smul_comm b a]

omit [FiniteDimensional E V] [NeZero r] in
private theorem equal_coords (x y : Fin r → V)
    (h : ∀ i, d A i (x i) = d A i (y i)) : q A b x = q A b y := by
  rw [← sub_eq_zero, ← map_sub, q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_sup_left ((mem_K A _).mpr fun i => by
    rw [Pi.sub_apply, map_sub, h, sub_self])

include hs hc in
/-- Composition at arbitrary nonzero parameters, including product one.
A linear section chooses representatives. Changing it only changes the output by K. -/
theorem composition (hn : b ≠ 0) :
    ∃ e : MC C b ≃ₗ[E] MC A (a * b), ∀ i y,
      e (middle C b hn i y) = middle A (a * b) (mul_ne_zero ha hn) i (e y) := by
  obtain ⟨s, h⟩ := (q A a).exists_rightInverse_of_surjective
    (range_eq_top.mpr (Submodule.mkQ_surjective _))
  let p : (Fin r → MC A a) →ₗ[E] (Fin r → V) :=
    LinearMap.pi fun i => (row A a i).comp (s.comp (proj i))
  have hp (v) (i) : d A i (p v i) = R i (v i) := by
    have he : q A a (s (v i)) = v i := DFunLike.congr_fun h (v i)
    exact congrArg (R i) he
  let f := (q A (a * b)).comp p
  have hk : relations C b = ker f := by
    ext v
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
      criterion _ _ (middle_star A a ha hs), mem_ker, show f v = q A (a * b) (p v) from rfl,
      criterion _ _ hs]
    exact forall_congr' fun i => by
      rw [detect A a ha hs, compose_row A a ha b i v (p v) (hp v)]
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨v, rfl⟩ := (relations A (a * b)).mkQ_surjective y
    have hx (i : Fin r) := range_eq_top.mp (row_onto A a ha i (hc a ha i)) (v i)
    choose w hw using hx
    refine ⟨fun i => q A a (w i), equal_coords A _ _ _ ?_⟩
    intro i
    rw [hp]
    exact congrArg (d A i) (hw i)
  refine ⟨(Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hf), ?_⟩
  intro i y
  obtain ⟨v, rfl⟩ := (relations C b).mkQ_surjective y
  change q A (a * b) (p (B C b i v)) = q A (a * b) (B A (a * b) i (p v))
  apply equal_coords
  intro j
  rw [hp]
  by_cases e : j = i
  · subst j
    rw [diag, diag, map_add, map_add, hp, compose_row A a ha b i v (p v) (hp v)]
  rw [off _ _ i j e, off _ _ i j e, hp]

end Composition

section Local
variable {W : Type*} [AddCommGroup W] [Module E W] [FiniteDimensional E W]
variable (f : End E V) (g : End E W) (p : V →ₗ[E] W)

/-- A coordinate map, including the suffix column at infinity. -/
structure Bridge : Prop where
  kernel : ker p = ker (f - 1)
  image : range (g - 1) = range p
  intertwine : ∀ x, g (p x) = -p (f x)

omit [FiniteDimensional E V] [FiniteDimensional E W] in
private theorem bridge_power (h : Bridge f g p) (b : E) (m : ℕ) :
    ker (((g - b • 1) ^ m).comp p) = ker ((f - 1).comp ((f - (-b) • 1) ^ m)) := by
  have e (x : V) : ((g - b • 1) ^ m) (p x) =
      (-1 : E) ^ m • p (((f - (-b) • 1) ^ m) x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ' (f - _), pow_succ (-1 : E), mul_apply_eq_comp, ih,
        map_smul, mul_apply_eq_comp, mul_smul]
      congr 1
      simp [h.intertwine, sub_eq_add_neg]
  ext x
  rw [mem_ker, comp_apply, e, smul_eq_zero,
    or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), ← mem_ker, h.kernel]
  rfl

/-- The three types of Jordan shift, expressed by dimensions of kernels. -/
structure Shifts : Prop where
  down : ∀ m, nullity g (-1) m + nullity f 1 1 = nullity f 1 (m + 1)
  up : ∀ m, nullity g 1 (m + 1) + finrank E V =
    finrank E W + nullity f 1 1 + nullity f (-1) m
  other : ∀ b : E, b ≠ 1 → b ≠ -1 → ∀ m, nullity g b m = nullity f (-b) m

theorem bridge_shifts (hn : (-1 : E) ≠ 1) (h : Bridge f g p) : Shifts f g := by
  have aux (b : E) (hb : b ≠ 1) (m : ℕ) :
      nullity g b m + finrank E (ker (f - 1)) =
      finrank E (ker ((f - 1).comp ((f - (-b) • 1) ^ m))) := by
    rw [← bridge_power f g p h, pullback_dim, h.kernel]
    · rfl
    · rw [← h.image]
      exact away _ _ hb _
  have h1 : nullity f 1 1 = finrank E (ker (f - 1)) := by rw [nullity, one_smul, pow_one]
  constructor
  · intro m
    rw [h1, aux _ hn, neg_neg, one_smul, nullity, one_smul, pow_succ']
    rfl
  · intro m
    let u := g - 1
    have he : range (u ^ (m + 1)) = range ((u ^ m).comp p) := by
      rw [pow_succ]
      change range ((u ^ m).comp u) = _
      rw [range_comp, range_comp, h.image]
    have t := (u ^ (m + 1)).finrank_range_add_finrank_ker
    have s := ((u ^ m).comp p).finrank_range_add_finrank_ker
    have e := bridge_power f g p h 1 m
    rw [one_smul, commute_shift] at e
    rw [he] at t
    rw [e, pullback_dim _ _ (away _ _ hn _)] at s
    rw [h1, nullity, one_smul, nullity]
    change finrank E (ker (u ^ (m + 1))) + _ = _
    omega
  · intro b hb hne m
    have e := aux b hb m
    rw [commute_shift, pullback_dim _ _ (away _ _ (by simpa [neg_eq_iff_eq_neg] using hne) _)]
      at e
    exact Nat.add_right_cancel e

end Local

section Infinity
local notation "nZ" => (neg_ne_zero.mpr one_ne_zero : (-1 : E) ≠ 0)
local notation "D" => middle A (-1) nZ

omit [NeZero r] in
private theorem product_q (v : Fin r → V) :
    (-prodA D 0) (q A (-1) v) = q A (-1) v + q A (-1) (column A (tail A 0 v)) := by
  have he (n : ℕ) (hn : n ≤ r) :
      prodA D n (q A (-1) v) = q A (-1) (suffix (B A (-1)) n v) := by
    induction hn using Nat.decreasingInduction with
    | self => rw [prodA, suffix_end, suffix_end]; rfl
    | of_succ n hn ih =>
      rw [prodA, suffix_step _ ⟨n, hn⟩, suffix_step (B A (-1)) ⟨n, hn⟩, ih]
      rfl
  rw [LinearMap.neg_apply, he _ (Nat.zero_le _), ← map_neg, ← map_add]
  congr 1
  ext j
  simp [product A (-1) v 0 (Nat.zero_le _), add_comm]

include hs hc in
theorem infinity_bridge (hn : (-1 : E) ≠ 1) :
    Bridge (-prodA A 0) (-prodA D 0) ((q A (-1)).comp (column A)) := by
  have ht : Function.Surjective (tail A 0) := by
    apply range_eq_top.mp
    apply total A hc
    intro j x
    exact ⟨slot E j x, by rw [tail_slot, ite_eq_left (Nat.zero_le _)]⟩
  constructor
  · ext x
    rw [mem_ker, comp_apply, row_zero _ _ hn]
    have he (j : Fin r) : row A (-1) j (column A x) = -prodA A 0 x - x := by
      rw [row_apply, tail_column A _ _ (Nat.zero_le _), tail_column A _ _ j.isLt]
      change (-1 : E) • (prodA A 0 x - x) +
        (-1 - 1 : E) • (column A x j - (column A x j - x)) = _
      module
    simp_rw [he]
    exact ⟨joint A hs _, fun h j => by
      rw [show -prodA A 0 x - x = 0 from h, map_zero]⟩
  · have e (v) : (-prodA D 0 - 1) (q A (-1) v) =
        q A (-1) (column A (tail A 0 v)) := by
      rw [LinearMap.sub_apply, product_q, one_apply_eq_self, add_comm, add_sub_cancel_right]
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      obtain ⟨v, rfl⟩ := (relations A (-1)).mkQ_surjective y
      exact ⟨_, (e v).symm⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨v, rfl⟩ := ht x
      exact ⟨_, e v⟩
  · intro x
    rw [comp_apply, product_q, tail_column A _ _ (Nat.zero_le _), map_sub, map_sub,
      comp_apply, LinearMap.neg_apply, map_neg, map_neg, neg_neg, add_sub_cancel]

end Infinity

omit [NeZero r]
section Marks
variable (F : Fin (r + 2) → V ≃ₗ[E] V)
local notation "nZ" => (neg_ne_zero.mpr one_ne_zero : (-1 : E) ≠ 0)
local notation "G" => middle F (-1) nZ

/-- The tuple is already twisted. At infinity we measure the negative product,
so sector zero in these coordinates is the distinguished sector at every mark. -/
def marked (i : Fin 3) : End E V :=
  if i = 0 then (F 0).toLinearMap
  else if i = 1 then (F (Fin.succ 0)).toLinearMap else -prodA F 0

theorem marked_shifts (hn : (-1 : E) ≠ 1) (hs : CondStar F) (hc : CondDoubleStar F)
    (i : Fin 3) : Shifts (marked F i) (marked G i) := by
  have he (j : Fin (r + 2)) : Shifts (F j).toLinearMap (T F (-1) nZ j) := by
    apply bridge_shifts _ _ (insertCoord F (-1) j) hn
    refine ⟨insert_ker F (-1) nZ hn j (hs _ nZ j),
      variation_range F (-1) nZ j (hc _ nZ j), ?_⟩
    intro x
    rw [T_insert, neg_one_smul, map_neg]
    rfl
  unfold marked
  split
  · exact he _
  split
  · exact he _
  exact bridge_shifts _ _ _ hn (infinity_bridge F hs hc hn)

omit [FiniteDimensional E V] in
private theorem null_zero (f : End E V) (b : E) : nullity f b 0 = 0 := by
  rw [nullity, pow_zero, show (1 : End E V) = LinearMap.id from rfl, ker_id, finrank_bot]

/-- Exact slack in the three singleton inequalities, including infinity. -/
theorem marked_singletons (hn : (-1 : E) ≠ 1) (hs : CondStar F) (hc : CondDoubleStar F)
    (i : Fin 3) :
    (nullity (marked F i) 1 1 : ℤ) + delta F - nullity (marked F i) (-1) 1 =
      singletons (marked G i) 1 ∧
    0 ≤ (nullity (marked F i) 1 1 : ℤ) + delta F - nullity (marked F i) (-1) 1 := by
  have h := marked_shifts F hn hs hc i
  have t := h.up 0
  have u := h.up 1
  rw [null_zero, Nat.zero_add] at t
  have e := sign_rank F hn
  suffices (nullity (marked F i) 1 1 : ℤ) + delta F - nullity (marked F i) (-1) 1 =
      singletons (marked G i) 1 by
    rw [this]
    exact ⟨rfl, singletons_nonneg _ _⟩
  rw [show 1 + 1 = (2 : ℕ) from rfl] at u
  unfold singletons
  omega

/-- The increment reverses sign on a second application. -/
theorem delta_reverse (hn : (-1 : E) ≠ 1) (hs : CondStar F) (hc : CondDoubleStar F) :
    delta G = -delta F := by
  obtain ⟨e, _⟩ := sign_inverse F hn hs hc
  have h := sign_rank G hn
  rw [e.finrank_eq] at h
  have t := sign_rank F hn
  omega

end Marks

section Records
open MonodromyRecord
local notation "defectTest" => Paley.Arithmetic.extra

/-- A block of length k contributes min(m,k) to a kernel of order m. -/
def probe (i c : Fin 3) (m : ℕ) : Test
  | .defect => 0
  | .block j b n => if j = i ∧ b = c then (min m (n + 1) : ℕ) else 0

open scoped Classical in
private def indicator (x : Atom) : Test := fun a => if a = x then 1 else 0

open scoped Classical in
private theorem support_eval (u : MonodromyRecord) :
    ∃ s : Finset Atom, ∀ t : Finset Atom, s ⊆ t →
      ∀ y : Test, u.eval y = ∑ x ∈ t, u.eval (indicator x) * y x := by
  induction u using MonodromyRecord.induction with
  | hz => exact ⟨∅, by simp⟩
  | hu a =>
    refine ⟨{a}, fun t ht y => ?_⟩
    simp [indicator, ite_mul, Finset.singleton_subset_iff.mp ht]
  | ha a b ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    refine ⟨s ∪ t, fun z hz y => ?_⟩
    simp only [eval_add, add_mul, Finset.sum_add_distrib]
    rw [← hs z (Finset.union_subset_iff.mp hz).1, ← ht z (Finset.union_subset_iff.mp hz).2]
  | hs z a h =>
    obtain ⟨s, hs⟩ := h
    refine ⟨s, fun t ht y => ?_⟩
    simp only [eval_scale, mul_assoc, ← Finset.mul_sum, ← hs t ht]

private theorem second_diff (u : MonodromyRecord) (i c : Fin 3) (m : ℕ) :
    u.eval (indicator (.block i c m)) =
      2 * u.eval (probe i c (m + 1)) - u.eval (probe i c m) - u.eval (probe i c (m + 2)) := by
  induction u using MonodromyRecord.induction with
  | hz => simp
  | hu x =>
    cases x with
    | defect => simp [indicator, probe]
    | block j b n =>
      by_cases h : j = i ∧ b = c
      · simp [indicator, probe, h.1, h.2]
        split <;> omega
      simp [indicator, probe, h, and_assoc.symm]
  | ha a b ha hb => simp only [eval_add, ha, hb]; ring
  | hs z a h => simp only [eval_scale, h]; ring

private theorem record_ext (u v : MonodromyRecord) (he : u.eval defectTest = v.eval defectTest)
    (h : ∀ i c m, u.eval (probe i c m) = v.eval (probe i c m)) : u = v := by
  classical
  have hi (x : Atom) : u.eval (indicator x) = v.eval (indicator x) := by
    cases x with
    | defect =>
      have e : indicator .defect = defectTest := by
        funext x
        cases x <;> simp [indicator, Paley.Arithmetic.extra]
      rwa [e]
    | block i c n => rw [second_diff, second_diff, h, h, h]
  obtain ⟨s, hs⟩ := support_eval u
  obtain ⟨t, ht⟩ := support_eval v
  apply MonodromyRecord.ext
  funext y
  rw [hs (s ∪ t) Finset.subset_union_left, ht (s ∪ t) Finset.subset_union_right]
  exact Finset.sum_congr rfl fun x _ => congrArg (· * y x) (hi x)

private theorem sign_cases (b : Fin 4) (i : Fin 3) :
    oddSign b i = 0 ∨ oddSign b i = 1 := by
  unfold oddSign
  split <;> simp

private theorem fill_probe (b : Fin 4) (x : Atom) (i c : Fin 3) (m : ℕ) :
    let s := oddSign b
    (conferenceRay b x).eval (probe i c m) =
      (move s x).eval (probe i c m) +
      (heads i (s i) x + parabolic s x - heads i (flipSector (s i)) x) *
        (if s i = c then (min m 1 : ℕ) else 0) := by
  intro s
  fin_cases i <;> simp [conferenceRay, probe, s]

private theorem ray_probes (b : Fin 4) (i : Fin 3) (m : ℕ) (x : Atom) :
    let s := oddSign b
    let t := flipSector (s i)
    let y := conferenceRay b x
    y.eval (probe i t m) + heads i (s i) x = probe i (s i) (m + 1) x ∧
    y.eval (probe i (s i) (m + 1)) =
      heads i (s i) x + parabolic s x + probe i t m x ∧
    y.eval (probe i 2 m) = probe i 2 m x := by
  simp only [fill_probe]
  cases x with
  | defect =>
    rcases sign_cases b i with h | h <;>
      simp [move, heads, probe, h, flipSector]
  | block j c n =>
    by_cases h : j = i
    · subst j
      rcases sign_cases b i with e | e <;> fin_cases c <;> cases n <;>
        simp [e, flipSector, move, shorten, probe, heads] <;> omega
    have he (c' : Fin 3) (l : ℕ) : (move (oddSign b) (.block j c n)).eval (probe i c' l) = 0 := by
      cases n <;> simp only [move] <;> split_ifs <;> simp [shorten, probe, h]
    simp only [he]
    rcases sign_cases b i with e | e <;> simp [e, flipSector, heads, probe, h]

theorem conference_probes (u : MonodromyRecord) (b : Fin 4) (i : Fin 3) (m : ℕ) :
    let s := oddSign b
    let t := flipSector (s i)
    let y := (opConference u b).1
    y.eval (probe i t m) + head u i (s i) = u.eval (probe i (s i) (m + 1)) ∧
    y.eval (probe i (s i) (m + 1)) =
      head u i (s i) + (opConference u b).2 + u.eval (probe i t m) ∧
    y.eval (probe i 2 m) = u.eval (probe i 2 m) := by
  induction u using MonodromyRecord.induction with
  | hz => simp [opConference, MonodromyRecord.bind, head]
  | hu x => exact ray_probes b i m x
  | ha x y hx hy =>
    simp only [opConference, MonodromyRecord.bind, head, eval_add] at *
    exact ⟨by omega, by omega, by omega⟩
  | hs z x hx =>
    simp only [opConference, MonodromyRecord.bind, head, eval_scale] at *
    obtain ⟨h, k, l⟩ := hx
    rw [← mul_add, h, k, l, mul_add, mul_add]
    exact ⟨rfl, rfl, rfl⟩

private theorem conference_extra (u : MonodromyRecord) (b : Fin 4) :
    (opConference u b).1.eval defectTest = u.eval defectTest := by
  apply congrArg u.eval
  funext x
  simp only [conferenceRay, eval_add, eval_scale, eval_unit, Paley.Arithmetic.extra,
    mul_zero, add_zero]
  cases x with
  | defect => rfl
  | block j c n =>
    cases n <;> simp only [move] <;> split_ifs <;>
      simp [shorten, Paley.Arithmetic.extra]

variable (F : Fin (r + 2) → V ≃ₗ[E] V)
local notation "nZ" => (neg_ne_zero.mpr one_ne_zero : (-1 : E) ≠ 0)
local notation "G" => middle F (-1) nZ

/-- The input and output use the same mask. The finite set lists the other
characters in the input coordinates. Negate these characters on output. -/
structure Encodes (u : MonodromyRecord) (b : Fin 4) (S : Finset E) : Prop where
  balanced : Balanced u
  dimension : rk u 0 = finrank E V
  defect : u.eval defectTest = extra F
  selected : ∀ i m, u.eval (probe i (oddSign b i) m) = nullity (marked F i) 1 m
  opposite : ∀ i m, u.eval (probe i (flipSector (oddSign b i)) m) = nullity (marked F i) (-1) m
  pooled : ∀ i m, u.eval (probe i 2 m) = ∑ t ∈ S, (nullity (marked F i) t m : ℤ)

variable {u v : MonodromyRecord} {b : Fin 4} {S : Finset E}

omit [FiniteDimensional E V] in
private theorem selected_head (h : Encodes F u b S) (i : Fin 3) :
    head u i (oddSign b i) = nullity (marked F i) 1 1 := by
  rw [← h.selected]
  apply congrArg u.eval
  funext x
  cases x <;> simp [probe, heads]

omit [FiniteDimensional E V] in
theorem conference_delta (h : Encodes F u b S) : (opConference u b).2 = delta F := by
  change u.eval (parabolic (oddSign b)) = _
  rw [eval_parabolic, tt, h.dimension, h.defect, selected_head F h, selected_head F h,
    selected_head F h]
  unfold delta nullity
  rw [one_smul, pow_one, pow_one, pow_one]
  unfold infinityKernel
  rw [neg_one_smul]
  rfl

/-- The exact nonnegative correction on the distinguished singleton at each mark. -/
theorem conference_fill (hn : (-1 : E) ≠ 1) (hs : CondStar F) (hc : CondDoubleStar F)
    (h : Encodes F u b S) (i : Fin 3) :
    let z := head u i (oddSign b i) + (opConference u b).2 -
      head u i (flipSector (oddSign b i))
    z = singletons (marked G i) 1 ∧ 0 ≤ z := by
  have e : head u i (flipSector (oddSign b i)) = nullity (marked F i) (-1) 1 := by
    rw [← h.opposite]
    apply congrArg u.eval
    funext x
    cases x <;> simp [probe, heads]
  dsimp only
  rw [e, selected_head F h, conference_delta F h]
  exact marked_singletons F hn hs hc i

private theorem probe_zero (w : MonodromyRecord) (i c : Fin 3) :
    w.eval (probe i c 0) = 0 := by
  induction w using MonodromyRecord.induction with
  | hz => rfl
  | hu x => cases x <;> simp [probe]
  | ha a b h k => simp [h, k]
  | hs z a h => simp [h]

private theorem extra_same (hn : (-1 : E) ≠ 1) (hs : CondStar F) (hc : CondDoubleStar F) :
    extra G = extra F := by
  apply Finset.sum_congr rfl
  intro j _
  let k := j.succ.succ
  change finrank E (range (T F (-1) nZ k - 1)) = finrank E (range (d F k))
  rw [variation_range F (-1) nZ k (hc _ nZ k)]
  have t := (insertCoord F (-1) k).finrank_range_add_finrank_ker
  rw [insert_ker F (-1) nZ hn k (hs _ nZ k)] at t
  have e := (d F k).finrank_range_add_finrank_ker
  exact Nat.add_right_cancel (t.trans e.symm)

omit [FiniteDimensional E V] in
theorem encodes_unique (hu : Encodes F u b S) (hv : Encodes F v b S) : u = v := by
  apply record_ext u v (hu.defect.trans hv.defect.symm)
  intro i c m
  have h : c = oddSign b i ∨ c = flipSector (oddSign b i) ∨ c = 2 := by
    rcases sign_cases b i with e | e <;> fin_cases c <;> simp [e, flipSector]
  rcases h with rfl | rfl | rfl
  · rw [hu.selected, hv.selected]
  · rw [hu.opposite, hv.opposite]
  · rw [hu.pooled, hv.pooled]

variable [DecidableEq E]

/-- The record computed by the conference operation measures the actual quotient. -/
theorem conference_encodes (hn : (-1 : E) ≠ 1) (hs : CondStar F) (hc : CondDoubleStar F)
    (hS : ∀ t ∈ S, t ≠ 1 ∧ t ≠ -1) (hu : Encodes F u b S) :
    Encodes G (opConference u b).1 b (S.image Neg.neg) := by
  have hd := conference_delta F hu
  have hr := sign_rank F hn
  refine ⟨balanced_conference hu.balanced b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rk_conference, hu.dimension, hd, hr]
  · rw [conference_extra, hu.defect, extra_same F hn hs hc]
  · intro i m
    cases m with
    | zero => rw [probe_zero, null_zero, Int.natCast_zero]
    | succ m =>
      rw [(conference_probes u b i m).2.1, selected_head F hu, hd, hu.opposite]
      have e := (marked_shifts F hn hs hc i).up m
      omega
  · intro i m
    have e := (conference_probes u b i m).1
    rw [selected_head F hu, hu.selected] at e
    have t := (marked_shifts F hn hs hc i).down m
    omega
  · intro i m
    rw [(conference_probes u b i m).2.2, hu.pooled, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro t ht
      have h := hS t ht
      rw [(marked_shifts F hn hs hc i).other (-t)
        (by simpa [neg_eq_iff_eq_neg] using h.2) (by simpa using h.1), neg_neg]
    exact neg_injective.injOn

/-- Equality of records and of the signed rank increment for every sign mask. -/
theorem conference_match (hn : (-1 : E) ≠ 1) (hs : CondStar F) (hc : CondDoubleStar F)
    (hS : ∀ t ∈ S, t ≠ 1 ∧ t ≠ -1) (hu : Encodes F u b S)
    (hv : Encodes G v b (S.image Neg.neg)) :
    opConference u b = (v, delta F) :=
  Prod.ext (encodes_unique G (conference_encodes F hn hs hc hS hu) hv) (conference_delta F hu)

end Records

end Paley.Arithmetic.MiddleConvolution
