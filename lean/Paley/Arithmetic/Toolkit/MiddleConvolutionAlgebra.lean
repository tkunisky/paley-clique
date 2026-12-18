/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Module

/-!
# Algebraic middle convolution at the finite punctures

We use the row convention of Dettweiler and Reiter, Section 2.
Products act on column vectors, with the highest index acting first.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MiddleConvolution
open Module LinearMap
variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V] {r : ℕ}
variable (A : Fin r → V ≃ₗ[E] V) (a : E)

abbrev d (k : Fin r) : End E V := (A k).toLinearMap - 1

abbrev slot (E : Type*) [Field E] [Module E V] (k : Fin r) : V →ₗ[E] (Fin r → V) :=
  LinearMap.single E (fun _ => V) k

/-- Sum of the variations from index n onwards. -/
def tail (n : ℕ) : (Fin r → V) →ₗ[E] V :=
  ∑ j : Fin r, if n ≤ j.val then (d A j).comp (proj j) else 0

theorem tail_end : tail A r = 0 := by
  exact Finset.sum_eq_zero fun j _ => ite_eq_right (not_le.mpr j.isLt)

theorem tail_step (k : Fin r) (v : Fin r → V) :
    tail A k.val v = d A k (v k) + tail A (k.val + 1) v := by
  have h : d A k (v k) = ∑ j : Fin r, if j = k then d A j (v j) else 0 := by simp
  rw [h, tail, tail, LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j = k
  · subst j; simp
  · have he : (k.val ≤ j.val) = (k.val + 1 ≤ j.val) := by
      have := Fin.val_ne_of_ne e
      apply propext; omega
    simp [e, he]

theorem tail_slot (n : ℕ) (j : Fin r) (x : V) :
    tail A n (slot E j x) = if n ≤ j.val then d A j x else 0 := by
  rw [tail, LinearMap.sum_apply, Finset.sum_eq_single j]
  · split <;> simp [slot]
  · intro i _ hi
    split <;> simp [slot, Pi.single_eq_of_ne hi]
  · simp

/-- The change to row k, written using total and suffix sums. -/
def row (k : Fin r) : (Fin r → V) →ₗ[E] V :=
  a • tail A 0 + (a - 1) • (proj k - tail A (k.val + 1))

theorem row_apply (k : Fin r) (v : Fin r → V) :
    row A a k v = a • tail A 0 v + (a - 1) • (v k - tail A (k.val + 1) v) := rfl

def B (k : Fin r) : End E (Fin r → V) := 1 + (slot E k).comp (row A a k)

theorem variation (k : Fin r) (v : Fin r → V) :
    (B A a k - 1) v = slot E k (row A a k v) := by simp [B]

theorem off (k j : Fin r) (h : j ≠ k) (v : Fin r → V) : B A a k v j = v j := by
  simp [B, slot, Pi.single_eq_of_ne h]

theorem diag (k : Fin r) (v : Fin r → V) : B A a k v k = v k + row A a k v := by
  simp [B, slot]

/-- The block row in the original left and right sum convention. -/
theorem block_row (k : Fin r) (v : Fin r → V) :
    B A a k v k =
      (∑ j : Fin r, if j < k then a • (A j (v j) - v j) else 0) + a • A k (v k) +
      ∑ j : Fin r, if k < j then A j (v j) - v j else 0 := by
  have left : (∑ j : Fin r, if j < k then a • (A j (v j) - v j) else 0) =
      a • (tail A 0 v - tail A k.val v) := by
    rw [tail, tail, LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j < k
    · simp [h, not_le.mpr (show j.val < k.val from h), d]
    · simp [h, show k.val ≤ j.val from le_of_not_gt h]
  have right : (∑ j : Fin r, if k < j then A j (v j) - v j else 0) =
      tail A (k.val + 1) v := by
    rw [tail, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change (if k.val + 1 ≤ j.val then _ else _) = _
    split <;> rfl
  rw [left, right, tail_step, diag, row_apply]
  change _ = a • (tail A 0 v - (A k (v k) - v k + tail A (k.val + 1) v)) +
    a • A k (v k) + tail A (k.val + 1) v
  module

theorem row_slot (k : Fin r) (x : V) :
    row A a k (slot E k x) = a • A k x - x := by
  rw [row_apply, tail_slot, tail_slot]
  simp [slot, d, smul_sub, sub_smul]

theorem B_slot (k : Fin r) (x : V) : B A a k (slot E k x) = slot E k (a • A k x) := by
  change slot E k x + slot E k (row A a k (slot E k x)) = _
  rw [row_slot, ← map_add, add_sub_cancel]

theorem B_injective (ha : a ≠ 0) (k : Fin r) : Function.Injective (B A a k) := by
  rw [← ker_eq_bot, eq_bot_iff]
  intro v hv
  change B A a k v = 0 at hv
  change v = 0
  have he : v = slot E k (v k) := by
    ext j
    by_cases h : j = k
    · subst j; simp [slot]
    · simpa [off A a k j h, slot, Pi.single_eq_of_ne h] using congrFun hv j
  rw [he, B_slot] at hv
  have hz : a • A k (v k) = 0 := by simpa [slot] using congrFun hv k
  rw [he, (A k).map_eq_zero_iff.mp ((smul_eq_zero.mp hz).resolve_left ha), map_zero]

/-- Ordered product from index n to the last index. -/
def suffix {W : Type*} [AddCommGroup W] [Module E W] (F : Fin r → End E W)
    (n : ℕ) : End E W :=
  if h : n < r then F ⟨n, h⟩ * suffix F (n + 1) else 1
termination_by r - n

abbrev prodA (n : ℕ) := suffix (fun k => (A k).toLinearMap) n

theorem suffix_step {W : Type*} [AddCommGroup W] [Module E W] (F : Fin r → End E W)
    (k : Fin r) (x : W) : suffix F k.val x = F k (suffix F (k.val + 1) x) := by
  rw [suffix, dite_eq_left k.isLt]
  rfl

theorem suffix_end {W : Type*} [AddCommGroup W] [Module E W] (F : Fin r → End E W) :
    suffix F r = 1 := by rw [suffix, dite_eq_right (lt_irrefl _)]

def column : V →ₗ[E] (Fin r → V) := LinearMap.pi fun k => prodA A (k.val + 1)

theorem tail_column (w : V) (n : ℕ) (hn : n ≤ r) :
    tail A n (column A w) = prodA A n w - w := by
  induction hn using Nat.decreasingInduction with
  | self => simp [tail_end, prodA, suffix_end]
  | of_succ n hn ih =>
    let k : Fin r := ⟨n, hn⟩
    rw [tail_step A k, ih, show prodA A n w = A k (column A w k) from suffix_step _ k w]
    simp [d, column, k]


private theorem patch (n : ℕ) (v w y : Fin r → V)
    (h : ∀ j : Fin r, y j = if n ≤ j.val then w j else v j) :
    tail A 0 y = tail A 0 v + tail A n w - tail A n v ∧ tail A n y = tail A n w := by
  simp only [tail, LinearMap.sum_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  constructor <;> apply Finset.sum_congr rfl <;> intro j _
  all_goals by_cases e : n ≤ j.val <;> simp [h, e]

/-- Explicit product of the convolution generators, including every partial product. -/
theorem product (v : Fin r → V) (n : ℕ) (hn : n ≤ r) (j : Fin r) :
    suffix (B A a) n v j =
      if n ≤ j.val then a • (v j + column A (tail A 0 v) j) else v j := by
  induction hn using Nat.decreasingInduction generalizing j with
  | self => simp [suffix_end, not_le.mpr j.isLt]
  | of_succ n hn ih =>
    let k : Fin r := ⟨n, hn⟩
    let y := suffix (B A a) (n + 1) v
    let w := a • (v + column A (tail A 0 v))
    obtain ⟨h₀, ht⟩ := patch A (n + 1) v w y ih
    rw [suffix_step (B A a) k]
    by_cases e : j = k
    · subst j
      have hk : y k = v k := by simpa [k] using ih k
      change B A a k y k = _
      rw [diag, row_apply, h₀, hk, ht, ite_eq_left (show n ≤ k.val from le_rfl)]
      dsimp only [w]
      rw [map_smul, map_add, tail_column A _ _ hn]
      change _ = a • (v k + prodA A (n + 1) (tail A 0 v))
      module
    · have he : (n ≤ j.val) = (n + 1 ≤ j.val) := by
        have : j.val ≠ n := Fin.val_ne_of_ne e
        apply propext; omega
      simp only [off A a k j e, he]
      exact ih j

def Kk (k : Fin r) := (ker (d A k)).map (slot E k)

theorem mem_Kk (k : Fin r) (v : Fin r → V) :
    v ∈ Kk A k ↔ (∀ j, j ≠ k → v j = 0) ∧ A k (v k) = v k := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun j hj => by simp [slot, Pi.single_eq_of_ne hj], ?_⟩
    simpa [slot] using (sub_eq_zero.mp (show A k x - x = 0 from hx))
  · rintro ⟨h, hx⟩
    refine ⟨v k, sub_eq_zero.mpr hx, ?_⟩
    ext j
    by_cases e : j = k
    · subst j; simp [slot]
    · simp [slot, Pi.single_eq_of_ne e, h j e]

def K := ⨆ k, Kk A k

def L := ⨅ k, ker (B A a k - 1)

theorem mem_K (v : Fin r → V) : v ∈ K A ↔ ∀ k, d A k (v k) = 0 := by
  constructor
  · intro hv k
    suffices K A ≤ ker ((d A k).comp (proj k)) from this hv
    apply iSup_le
    rintro j _ ⟨x, hx, rfl⟩
    by_cases h : k = j
    · subst j; simpa [slot] using (show d A k x = 0 from hx)
    · simp [slot, Pi.single_eq_of_ne h]
  · intro h
    have he : v = ∑ k, slot E k (v k) := by
      ext i
      simp [Finset.sum_apply, slot, Pi.single_apply]
    rw [he]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.mem_iSup_of_mem k (show slot E k (v k) ∈ Kk A k from ⟨_, h k, rfl⟩)

theorem mem_L (v : Fin r → V) : v ∈ L A a ↔ ∀ k, row A a k v = 0 := by
  simp only [L, Submodule.mem_iInf, mem_ker, variation]
  exact forall_congr' fun k => ⟨fun h => by simpa [slot] using congrFun h k,
    fun h => by rw [h, map_zero]⟩

theorem fixed (v : Fin r → V) (hv : v ∈ L A a) (k : Fin r) : B A a k v = v :=
  sub_eq_zero.mp (show (B A a k - 1) v = 0 by
    rw [variation, (mem_L A a v).mp hv, map_zero])

theorem tail_K (v : Fin r → V) (hv : v ∈ K A) (n : ℕ) : tail A n v = 0 := by
  rw [tail, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  split <;> simp [(mem_K A v).mp hv j]

theorem stable_K (k : Fin r) (v : Fin r → V) (hv : v ∈ K A) : B A a k v ∈ K A := by
  rw [mem_K] at *
  intro j
  by_cases e : j = k
  · subst j
    rw [diag, row_apply, tail_K A v ((mem_K A v).mpr hv),
      tail_K A v ((mem_K A v).mpr hv)]
    simp only [map_add, map_smul, map_zero, hv, smul_zero, sub_zero, add_zero]
  · rw [off A a k j e, hv]

theorem stable_L (k : Fin r) (v : Fin r → V) (hv : v ∈ L A a) : B A a k v ∈ L A a :=
  (fixed A a v hv k).symm ▸ hv

theorem direct (ha : a ≠ 1) : K A ⊓ L A a = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hk, hl⟩
  change v = 0
  ext j
  have h := (mem_L A a v).mp hl j
  rw [row_apply, tail_K A v hk, tail_K A v hk] at h
  simpa [sub_ne_zero.mpr ha] using h


abbrev infinityKernel := ker (a • prodA A 0 - 1)

theorem recover (ha : a ≠ 1) (v : Fin r → V) (hv : v ∈ L A a) :
    column A ((1 - a)⁻¹ • a • tail A 0 v) = v := by
  have hp (n : ℕ) (hn : n ≤ r) : suffix (B A a) n v = v := by
    induction hn using Nat.decreasingInduction with
    | self => rw [suffix_end]; rfl
    | of_succ n hn ih =>
      rw [suffix_step _ ⟨n, hn⟩, ih, fixed A a v hv]
  ext j
  have h := product A a v 0 (Nat.zero_le _) j
  rw [hp 0 (Nat.zero_le _), ite_eq_left (Nat.zero_le _), smul_add] at h
  rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, inv_smul_eq_iff₀
    (sub_ne_zero.mpr (Ne.symm ha)), sub_smul, one_smul]
  exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact h.symm))

private theorem scaled_total (ha : a ≠ 1) (v : Fin r → V) :
    (1 - a) • (1 - a)⁻¹ • a • tail A 0 v = a • tail A 0 v :=
  smul_inv_smul₀ (sub_ne_zero.mpr (Ne.symm ha)) _

theorem column_mem (w : V) (hw : w ∈ infinityKernel A a) : column A w ∈ L A a := by
  have h : a • prodA A 0 w = w := sub_eq_zero.mp (show a • prodA A 0 w - w = 0 from hw)
  rw [mem_L]
  intro k
  rw [row_apply, tail_column A _ _ (Nat.zero_le _), tail_column A _ _ k.isLt,
    smul_sub, h]
  change w - a • w + (a - 1) • (column A w k - (column A w k - w)) = 0
  module

/-- The suffix column identifies the infinity kernel with the common fixed space. -/
def fixedEquiv (ha : a ≠ 1) : infinityKernel A a ≃ₗ[E] L A a where
  toFun w := ⟨column A w.val, column_mem A a _ w.property⟩
  invFun v := ⟨(1 - a)⁻¹ • a • tail A 0 v.val, by
    let w := (1 - a)⁻¹ • a • tail A 0 v.val
    have ht := tail_column A w 0 (Nat.zero_le _)
    rw [show column A w = v.val from recover A a ha _ v.property] at ht
    have h : (1 - a) • w = a • tail A 0 v.val := scaled_total A a ha _
    rw [ht, smul_sub, sub_smul, one_smul] at h
    exact sub_eq_zero.mpr (sub_left_inj.mp h.symm : a • prodA A 0 w = w)⟩
  left_inv w := by
    apply Subtype.ext
    change (1 - a)⁻¹ • a • tail A 0 (column A w.val) = w.val
    have h : a • prodA A 0 w.val = w.val :=
      sub_eq_zero.mp (show a • prodA A 0 w.val - w.val = 0 from w.property)
    rw [tail_column A _ _ (Nat.zero_le _), smul_sub, h, inv_smul_eq_iff₀
      (sub_ne_zero.mpr (Ne.symm ha)), sub_smul, one_smul]
  right_inv v := Subtype.ext (recover A a ha _ v.property)
  map_add' x y := Subtype.ext (map_add (column A) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (column A) c x.val)

abbrev relations := K A ⊔ L A a

abbrev MC := (Fin r → V) ⧸ relations A a

variable [FiniteDimensional E V]

def convolution (ha : a ≠ 0) (k : Fin r) : (Fin r → V) ≃ₗ[E] (Fin r → V) :=
  LinearEquiv.ofInjectiveEndo _ (B_injective A a ha k)

def middle (ha : a ≠ 0) (k : Fin r) : MC A a ≃ₗ[E] MC A a :=
  Submodule.Quotient.equiv _ _ (convolution A a ha k) (by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
      exact Submodule.mem_sup.mpr ⟨_, stable_K A a k x hx, _, stable_L A a k y hy,
        (map_add (B A a k) x y).symm⟩
    · rw [LinearEquiv.finrank_map_eq])


def splitK : K A ≃ₗ[E] ((k : Fin r) → ker (d A k)) where
  toFun v k := ⟨v.val k, (mem_K A _).mp v.property k⟩
  invFun x := ⟨fun k => (x k).val, (mem_K A _).mpr fun k => (x k).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The additive form retains the inequality implicit in the rank formula. -/
theorem rank_add (ha : a ≠ 1) :
    finrank E (MC A a) + finrank E (infinityKernel A a) =
      ∑ k, finrank E (range (d A k)) := by
  have h := (relations A a).finrank_quotient_add_finrank
  have s := Submodule.finrank_sup_add_finrank_inf_eq (K A) (L A a)
  rw [direct A a ha, finrank_bot, add_zero, (splitK A).finrank_eq,
    finrank_pi_fintype, ← (fixedEquiv A a ha).finrank_eq] at s
  change finrank E (MC A a) + finrank E ↥(K A ⊔ L A a) = _ at h
  rw [s, finrank_pi_fintype] at h
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun k _ => (d A k).finrank_range_add_finrank_ker)
  rw [Finset.sum_add_distrib] at t
  omega

theorem rank (ha : a ≠ 1) :
    finrank E (MC A a) =
      (∑ k, finrank E (range (d A k))) - finrank E (infinityKernel A a) := by
  rw [← rank_add A a ha, Nat.add_sub_cancel]

section Signs
variable (F : Fin (r + 2) → V ≃ₗ[E] V)

def extra : ℕ := ∑ j : Fin r, finrank E (range (d F j.succ.succ))

def delta : ℤ :=
  (finrank E V : ℤ) + extra F - (finrank E (ker (d F 0)) +
    (finrank E (ker (d F (Fin.succ 0))) : ℤ) + finrank E (infinityKernel F (-1)))

theorem sign_rank (h : (-1 : E) ≠ 1) :
    (finrank E (MC F (-1)) : ℤ) = finrank E V + delta F := by
  have t := rank_add F (-1) h
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at t
  have h₀ := (d F 0).finrank_range_add_finrank_ker
  have h₁ := (d F (Fin.succ 0)).finrank_range_add_finrank_ker
  unfold delta extra
  omega

theorem delta_lower (h : (-1 : E) ≠ 1) : -(finrank E V : ℤ) ≤ delta F := by
  have := sign_rank F h
  omega

theorem physical (h : (-1 : E) ≠ 1) :
    finrank E (ker (d F 0)) + finrank E (ker (d F (Fin.succ 0))) +
      finrank E (infinityKernel F (-1)) ≤ 2 * finrank E V + extra F := by
  have := delta_lower F h
  unfold delta at this
  omega

end Signs


/-- Condition (*) at the one scalar needed for the finite block computation. -/
def star (k : Fin r) : Prop :=
  ∀ x : V, a • A k x = x → (∀ j, j ≠ k → d A j x = 0) → x = 0

/-- Condition (**) at the same scalar. -/
def costar (k : Fin r) : Prop :=
  range (a • (A k).toLinearMap - 1) ⊔
    (⨆ j, ⨆ _ : j ≠ k, range (d A j)) = ⊤

omit [FiniteDimensional E V] in
theorem row_onto (ha : a ≠ 0) (k : Fin r) (hc : costar A a k) :
    range (row A a k) = ⊤ := by
  apply top_unique
  rw [← hc]
  apply sup_le
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, row_slot A a k x⟩
  · refine iSup_le fun j => iSup_le fun hj => ?_
    rintro _ ⟨x, rfl⟩
    have h : row A a k (slot E j x) ∈ range (row A a k) := mem_range_self _ _
    rw [row_apply, tail_slot, tail_slot, show slot E j x k = 0 by
      simp [slot, Pi.single_eq_of_ne (Ne.symm hj)], ite_eq_left (Nat.zero_le _)] at h
    split at h
    · have he : a • d A j x + (a - 1) • ((0 : V) - d A j x) = d A j x := by module
      rwa [he] at h
    · simp only [sub_zero, smul_zero, add_zero] at h
      simpa [inv_smul_smul₀ ha] using (range (row A a k)).smul_mem a⁻¹ h

abbrev q := (relations A a).mkQ

def insertCoord (k : Fin r) := (q A a).comp (slot E k)

omit [FiniteDimensional E V] in
theorem insert_ker (ha : a ≠ 0) (hb : a ≠ 1) (k : Fin r) (hs : star A a k) :
    ker (insertCoord A a k) = ker (d A k) := by
  ext x
  change (relations A a).mkQ (slot E k x) = 0 ↔ d A k x = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hx
    obtain ⟨u, hu, l, hl, he⟩ := Submodule.mem_sup.mp hx
    have ht (n : ℕ) : tail A n l = if n ≤ k.val then d A k x else 0 := by
      rw [← tail_slot, ← he, map_add, tail_K A u hu, zero_add]
    have hd : d A k (l k) = d A k x := by
      have t := ht k.val
      rw [tail_step, ht] at t
      simpa using t
    have hk := (mem_L A a l).mp hl k
    rw [row_apply, ht, ht] at hk
    simp only [Nat.zero_le, ↓reduceIte, Nat.not_succ_le_self, sub_zero] at hk
    have hfix : a • A k (l k) = l k := by
      rw [← hd, show d A k (l k) = A k (l k) - l k from rfl] at hk
      apply sub_eq_zero.mp
      convert hk using 1
      module
    have hz : l k = 0 := by
      apply hs _ hfix
      intro j hj
      have hlj : d A j (l j) = 0 := by
        have t := congrArg (fun v => d A j (v j)) he
        simpa only [Pi.add_apply, map_add, (mem_K A u).mp hu, zero_add, slot,
          single_apply, Pi.single_eq_of_ne hj, map_zero] using t
      have h := (mem_L A a l).mp hl j
      rw [row_apply, ht, ht, ite_eq_left (Nat.zero_le _)] at h
      have hjd : d A j (d A k x) = 0 := by
        apply_fun d A j at h
        rw [map_add, map_smul, map_smul, map_sub, hlj, map_zero] at h
        split at h
        · convert h using 1
          module
        · simp only [map_zero, sub_zero, smul_zero, add_zero] at h
          exact (smul_eq_zero.mp h).resolve_left ha
      apply_fun d A j at hk
      rw [map_add, map_smul, hjd, smul_zero, zero_add, map_smul, map_zero] at hk
      exact (smul_eq_zero.mp hk).resolve_left (sub_ne_zero.mpr hb)
    rw [← hd, hz, map_zero]
  · intro hx
    exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem k
      (show slot E k x ∈ Kk A k from ⟨x, hx, rfl⟩))

abbrev T (ha : a ≠ 0) (k : Fin r) := (middle A a ha k).toLinearMap

theorem T_mk (ha : a ≠ 0) (k : Fin r) (v : Fin r → V) :
    T A a ha k (q A a v) = q A a (B A a k v) := rfl

theorem T_insert (ha : a ≠ 0) (k : Fin r) (x : V) :
    T A a ha k (insertCoord A a k x) = insertCoord A a k (a • A k x) := by
  change T A a ha k (q A a _) = _
  rw [T_mk, B_slot]
  rfl

theorem variation_range (ha : a ≠ 0) (k : Fin r) (hc : costar A a k) :
    range (T A a ha k - 1) = range (insertCoord A a k) := by
  have he : (T A a ha k - 1).comp (q A a) = (insertCoord A a k).comp (row A a k) := by
    apply LinearMap.ext
    intro v
    rw [comp_apply, LinearMap.sub_apply, T_mk, one_apply_eq_self, ← map_sub]
    exact congrArg (q A a) (variation A a k v)
  have hq : range (q A a) = ⊤ := range_eq_top.mpr (Submodule.mkQ_surjective _)
  rw [← range_comp_of_range_eq_top _ hq, he, range_comp_of_range_eq_top _ (row_onto A a ha k hc)]


section LinearAlgebra
variable {W : Type*} [AddCommGroup W] [Module E W]

/-- Kernel growth records the Jordan lengths without any splitting assumption. -/
def nullity (f : End E W) (b : E) (m : ℕ) :=
  finrank E (ker ((f - b • 1) ^ m))

private theorem pullback_dim (i : V →ₗ[E] W) (g : End E W) (h : ker g ≤ range i) :
    finrank E (ker (g.comp i)) = finrank E (ker g) + finrank E (ker i) := by
  let p := ker (g.comp i)
  have hl : ker i ≤ p := by
    intro x hx
    rw [mem_ker] at hx
    change g (i x) = 0
    rw [hx, map_zero]
  have he : range (i.comp p.subtype) = ker g := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact x.property
    · intro y hy
      obtain ⟨x, rfl⟩ := h hy
      exact ⟨⟨x, hy⟩, rfl⟩
  have t := (i.comp p.subtype).finrank_range_add_finrank_ker
  rw [he, ker_comp, (Submodule.comapSubtypeEquivOfLe hl).finrank_eq] at t
  exact t.symm

private theorem away (f : End E W) (b : E) (hb : b ≠ 1) (m : ℕ) :
    ker ((f - b • 1) ^ m) ≤ range (f - 1) := by
  induction m with
  | zero =>
    intro x hx
    rw [pow_zero] at hx
    exact (show x = 0 from hx).symm ▸ (range (f - 1)).zero_mem
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    have h := ih (show (f - b • 1) x ∈ ker ((f - b • 1) ^ m) from hx)
    have t := (range (f - 1)).sub_mem h (mem_range_self (f - 1) x)
    have e : (f - b • 1) x - (f - 1) x = (1 - b) • x := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
      module
    rw [e] at t
    simpa [inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hb))] using
      (range (f - 1)).smul_mem (1 - b)⁻¹ t

omit [FiniteDimensional E V] in
private theorem commute_shift (f : End E V) (b : E) (m : ℕ) :
    (f - 1).comp ((f - b • 1) ^ m) = ((f - b • 1) ^ m).comp (f - 1) := by
  have ht : Commute (f - 1) (f - b • 1) := by
    apply LinearMap.ext
    intro x
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      map_sub, map_smul]
    module
  exact (ht.pow_right m).eq

end LinearAlgebra

theorem shift_power (ha : a ≠ 0) (k : Fin r) (b : E) (m : ℕ) (x : V) :
    ((T A a ha k - b • 1) ^ m) (insertCoord A a k x) =
      a ^ m • insertCoord A a k
        ((((A k).toLinearMap - (a⁻¹ * b) • 1) ^ m) x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ' ((A k).toLinearMap - _), pow_succ a, mul_apply_eq_comp, ih,
      map_smul, mul_apply_eq_comp, mul_smul (a ^ m) a]
    congr 1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, T_insert,
      map_smul, map_sub,
      LinearEquiv.coe_toLinearMap, smul_sub, ← mul_smul, mul_inv_cancel_left₀ ha]

private theorem transfer (ha : a ≠ 0) (hb : a ≠ 1) (k : Fin r)
    (hs : star A a k) (b : E) (m : ℕ) :
    ker (((T A a ha k - b • 1) ^ m).comp (insertCoord A a k)) =
      ker ((d A k).comp (((A k).toLinearMap - (a⁻¹ * b) • 1) ^ m)) := by
  ext x
  rw [mem_ker, comp_apply, shift_power, smul_eq_zero, or_iff_right (pow_ne_zero _ ha),
    ← mem_ker, insert_ker A a ha hb k hs]
  rfl

/-- Away from the trivial character the coordinate image contains every Jordan chain. -/
private theorem local_dim (ha : a ≠ 0) (hb : a ≠ 1) (k : Fin r)
    (hs : star A a k) (hc : costar A a k) (b : E) (h : b ≠ 1) (m : ℕ) :
    nullity (T A a ha k) b m + finrank E (ker (d A k)) =
      finrank E (ker ((d A k).comp (((A k).toLinearMap - (a⁻¹ * b) • 1) ^ m))) := by
  rw [← transfer A a ha hb k hs, pullback_dim, insert_ker A a ha hb k hs]
  · rfl
  · rw [← variation_range A a ha k hc]
    exact away _ _ h _

/-- Each old trivial chain loses one place, including the chains of length one. -/
theorem shortening (ha : a ≠ 0) (hb : a ≠ 1) (k : Fin r)
    (hs : star A a k) (hc : costar A a k) (m : ℕ) :
    nullity (T A a ha k) a m + finrank E (ker (d A k)) =
      nullity (A k).toLinearMap 1 (m + 1) := by
  rw [local_dim A a ha hb k hs hc a hb, inv_mul_cancel₀ ha, nullity, one_smul, pow_succ']
  rfl

/-- Every other nontrivial character is rescaled with all lengths unchanged. -/
theorem generic (ha : a ≠ 0) (hb : a ≠ 1) (k : Fin r)
    (hs : star A a k) (hc : costar A a k) (b : E) (h : b ≠ 1) (hne : b ≠ a) (m : ℕ) :
    nullity (T A a ha k) b m = nullity (A k).toLinearMap (a⁻¹ * b) m := by
  have t := local_dim A a ha hb k hs hc b h m
  have he : a⁻¹ * b ≠ 1 := by simpa [inv_mul_eq_one₀ ha] using Ne.symm hne
  unfold d at t
  rw [commute_shift, pullback_dim _ _ (away _ _ he _)] at t
  exact Nat.add_right_cancel t

/-- At one we gain a place on each old inverse-character chain and fill the rank. -/
theorem lengthening (ha : a ≠ 0) (hb : a ≠ 1) (k : Fin r)
    (hs : star A a k) (hc : costar A a k) (m : ℕ) :
    nullity (T A a ha k) 1 (m + 1) + finrank E V =
      finrank E (MC A a) + finrank E (ker (d A k)) +
        nullity (A k).toLinearMap a⁻¹ m := by
  let f := T A a ha k - 1
  have he : range (f ^ (m + 1)) = range ((f ^ m).comp (insertCoord A a k)) := by
    rw [pow_succ]
    change range ((f ^ m).comp f) = _
    rw [range_comp, range_comp, variation_range A a ha k hc]
  have h₁ := (f ^ (m + 1)).finrank_range_add_finrank_ker
  have h₂ := ((f ^ m).comp (insertCoord A a k)).finrank_range_add_finrank_ker
  have ht := transfer A a ha hb k hs 1 m
  rw [one_smul, mul_one] at ht
  have hn : a⁻¹ ≠ 1 := by simpa using hb
  unfold d at ht
  rw [commute_shift] at ht
  rw [he] at h₁
  rw [ht, pullback_dim _ _ (away _ _ hn _)] at h₂
  unfold nullity
  rw [one_smul]
  change finrank E (ker (f ^ (m + 1))) + _ = _
  unfold d
  omega


section SignBlocks
variable (F : Fin (r + 2) → V ≃ₗ[E] V) (k : Fin (r + 2))

/-- The number of length-one chains is the second difference at the first power. -/
def singletons {W : Type*} [AddCommGroup W] [Module E W] (f : End E W) (b : E) : ℤ :=
  2 * (nullity f b 1 : ℤ) - nullity f b 2

omit [FiniteDimensional E V] in
theorem singletons_nonneg {W : Type*} [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] (f : End E W) (b : E) : 0 ≤ singletons f b := by
  let g := f - b • 1
  let p := ker (g ^ 2)
  have hl : ker g ≤ p := by
    intro x hx
    change (g ^ 2) x = 0
    rw [pow_two, mul_apply_eq_comp, show g x = 0 from hx, map_zero]
  have he : range (g.comp p.subtype) ≤ ker g := by
    rintro _ ⟨x, rfl⟩
    have h := x.property
    change (g ^ 2) x.val = 0 at h
    rw [pow_two] at h
    exact h
  have ht := (g.comp p.subtype).finrank_range_add_finrank_ker
  rw [ker_comp, (Submodule.comapSubtypeEquivOfLe hl).finrank_eq] at ht
  have := Submodule.finrank_mono he
  unfold singletons nullity
  rw [pow_one]
  change 0 ≤ 2 * (finrank E (ker g) : ℤ) - finrank E p
  omega

theorem sign_singletons (h : (-1 : E) ≠ 1) (hs : star F (-1) k)
    (hc : costar F (-1) k) :
    singletons (T F (-1) (neg_ne_zero.mpr one_ne_zero) k) 1 =
      (finrank E (ker (d F k)) : ℤ) + delta F - nullity (F k).toLinearMap (-1) 1 := by
  have h₀ := lengthening F (-1) (neg_ne_zero.mpr one_ne_zero) h k hs hc 0
  have h₁ := lengthening F (-1) (neg_ne_zero.mpr one_ne_zero) h k hs hc 1
  have hz : nullity (F k).toLinearMap (-1) 0 = 0 := by
    unfold nullity
    rw [pow_zero, show (1 : End E V) = LinearMap.id from rfl, ker_id, finrank_bot]
  rw [inv_neg, inv_one, hz] at h₀
  rw [inv_neg, inv_one] at h₁
  have := sign_rank F h
  unfold singletons
  rw [Nat.zero_add] at h₀
  rw [show 1 + 1 = (2 : ℕ) by rfl] at h₁
  omega

end SignBlocks

theorem sign_generic (h : (-1 : E) ≠ 1) (k : Fin r)
    (hs : star A (-1) k) (hc : costar A (-1) k) (b : E) (h₁ : b ≠ 1)
    (h₂ : b ≠ -1) (m : ℕ) :
    nullity (T A (-1) (neg_ne_zero.mpr one_ne_zero) k) b m =
      nullity (A k).toLinearMap (-b) m := by
  simpa using generic A (-1) (neg_ne_zero.mpr one_ne_zero) h k hs hc b h₁ h₂ m


section Naturality
variable {W : Type*} [AddCommGroup W] [Module E W]
variable (C : Fin r → W ≃ₗ[E] W) (f : V →ₗ[E] W)
variable (hf : ∀ j x, f (A j x) = C j (f x))

def coordinateMap : (Fin r → V) →ₗ[E] (Fin r → W) :=
  LinearMap.pi fun j => f.comp (proj j)

include hf in
omit [FiniteDimensional E V] in
theorem row_natural (k : Fin r) (v : Fin r → V) :
    f (row A a k v) = row C a k (coordinateMap f v) := by
  have ht (n : ℕ) : f (tail A n v) = tail C n (coordinateMap f v) := by
    rw [tail, tail, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [coordinateMap, d, hf]
  rw [row_apply, row_apply, map_add, map_smul, map_smul, map_sub, ht, ht]
  rfl

include hf in
omit [FiniteDimensional E V] in
theorem B_natural (k : Fin r) (v : Fin r → V) :
    coordinateMap f (B A a k v) = B C a k (coordinateMap f v) := by
  ext j
  change f (B A a k v j) = _
  by_cases h : j = k
  · subst j
    rw [diag, diag, map_add, row_natural A a C f hf]
    rfl
  · rw [off A a k j h, off C a k j h]
    rfl

/-- A morphism of tuples descends to the middle convolution. -/
def induced (h : ∀ j x, f (A j x) = C j (f x)) : MC A a →ₗ[E] MC C a :=
  (relations A a).mapQ (relations C a) (coordinateMap f) (by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    change coordinateMap f (x + y) ∈ relations C a
    rw [map_add]
    refine Submodule.mem_sup.mpr ⟨_, ?_, _, ?_, rfl⟩
    · rw [mem_K]
      intro k
      have ht := congrArg f ((mem_K A x).mp hx k)
      simpa [d, coordinateMap, h] using ht
    · rw [mem_L]
      intro k
      rw [← row_natural A a C f h, (mem_L A a y).mp hy k, map_zero])

include hf in
theorem natural [FiniteDimensional E W] (ha : a ≠ 0) (k : Fin r) (x : MC A a) :
    induced A a C f hf (T A a ha k x) = T C a ha k (induced A a C f hf x) := by
  obtain ⟨v, rfl⟩ := (relations A a).mkQ_surjective x
  exact congrArg (q C a) (B_natural A a C f hf k v)

end Naturality

end Paley.Arithmetic.MiddleConvolution
