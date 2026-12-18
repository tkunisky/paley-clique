/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.LocalMonodromyCones
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tensor products of ordinary unipotent blocks

An alternating antidiagonal starts each Jordan chain. A rowwise change of basis
absorbs the mixed term in the multiplicative tensor product.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.UnipotentCG
open TensorProduct Module
variable (E : Type*) [Field E] (k d : ℕ)

abbrev V := Fin k → E
abbrev Grid := Fin k → V E d

def N : End E (V E k) where
  toFun x i := if h : i.val + 1 < k then x ⟨_, h⟩ else 0
  map_add' x y := by ext i; simp; split <;> simp
  map_smul' a x := by ext i; simp

def T : End E (V E k) := 1 + N E k


variable {E k d}

private theorem next (x : V E k) (i : Fin k) :
    N E k x i = if h : i.val + 1 < k then x ⟨_, h⟩ else 0 := rfl

theorem shift_pow (x : V E k) (r : ℕ) (i : Fin k) :
    (N E k ^ r) x i = if h : i.val + r < k then x ⟨_, h⟩ else 0 := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, next]
    split
    · rw [ih]
      simp only
      split <;> split
      · congr 1; ext; simp; omega
      all_goals first | rfl | omega
    · rw [dite_eq_right (by omega)]

private theorem inj {M P : Type*} [AddCommGroup M] [AddCommGroup P] [Module E M]
    [Module E P] (f : M →ₗ[E] P) (h : ∀ x, f x = 0 → x = 0) :
    Function.Injective f := by
  intro x y e
  exact sub_eq_zero.mp (h _ (by rw [map_sub, e, sub_self]))

theorem T_injective : Function.Injective (T E k) := by
  apply inj
  intro x hx
  have e : N E k x = -x := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans
    (show x + N E k x = 0 from hx))
  have h (r : ℕ) : (N E k ^ r) x = (-1 : E) ^ r • x := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, e, pow_succ, mul_smul]; simp
  have z : (N E k ^ k) x = 0 := by ext i; rw [shift_pow, dite_eq_right (by omega)]; rfl
  exact (smul_eq_zero.mp ((h k).symm.trans z)).resolve_left (by simp)

def automorphism (E : Type*) [Field E] (k : ℕ) : V E k ≃ₗ[E] V E k :=
  LinearEquiv.ofInjectiveOfFinrankEq (T E k) T_injective rfl

def raiseOp (E : Type*) [Field E] (k : ℕ) : End E (V E k) where
  toFun x i := if h : 0 < i.val then
    (i.val : E) * (k - (i.val : E)) * x ⟨i.val - 1, by omega⟩ else 0
  map_add' x y := by ext i; simp only [Pi.add_apply]; split <;> simp [mul_add]
  map_smul' a x := by ext i; simp; split <;> ring

private theorem comm_one (x : V E k) (i : Fin k) :
    N E k (raiseOp E k x) i = raiseOp E k (N E k x) i +
      ((k : E) - 1 - 2 * i.val) * x i := by
  have a : N E k (raiseOp E k x) i =
      (i.val + 1 : E) * (k - (i.val + 1 : E)) * x i := by
    rw [next]
    split
    · simp [raiseOp]
    · have e : k = i.val + 1 := by omega
      have he := congrArg (Nat.cast (R := E)) e
      push_cast at he
      rw [he]; ring
  rw [a]
  simp only [raiseOp, LinearMap.coe_mk, AddHom.coe_mk, next]
  split
  · rw [dite_eq_left (by omega)]
    rw [show (⟨i.val - 1 + 1, _⟩ : Fin k) = i by ext; simp; omega]
    ring
  · have e : i.val = 0 := by omega
    rw [e]; simp

def liftOp (A : End E (V E k)) (B : End E (V E d)) : End E (Grid E k d) where
  toFun x i j := A (fun a => x a j) i + B (x i) j
  map_add' x y := by
    ext i j
    change A ((fun a => x a j) + fun a => y a j) i + B (x i + y i) j = _
    simp; abel
  map_smul' c x := by
    ext i j
    change A (c • fun a => x a j) i + B (c • x i) j = _
    simp [mul_add]

private abbrev D (E : Type*) [Field E] (k d : ℕ) := liftOp (N E k) (N E d)
abbrev F (E : Type*) [Field E] (k d : ℕ) :=
  liftOp (raiseOp E k) (raiseOp E d)

private theorem comm_grid (x : Grid E k d) (i : Fin k) (j : Fin d) :
    D E k d (F E k d x) i j = F E k d (D E k d x) i j +
      ((k : E) + d - 2 - 2 * (i.val + (j.val : E))) * x i j := by
  have cross {m n : ℕ} (y : Grid E m n) (a : Fin m) (b : Fin n) :
      N E m (fun t => raiseOp E n (y t) b) a =
        raiseOp E n (fun t => N E m (fun s => y s t) a) b := by
    simp only [next, raiseOp, LinearMap.coe_mk, AddHom.coe_mk]
    split <;> split <;> simp
  simp only [D, F, liftOp, LinearMap.coe_mk, AddHom.coe_mk, ← Pi.add_def, map_add,
    Pi.add_apply, comm_one]
  rw [cross x i j, cross (fun a b => x b a) j i]
  ring


/-- The output length minus one, in increasing order. -/
def degree (k d j : ℕ) := k - d + (d - k) + 2 * j

def start (j : Fin (min k d)) := min k d - 1 - j.val

def seed (E : Type*) [Field E] (j : Fin (min k d)) : Grid E k d :=
  fun a b => if a.val + b.val = start j then (-1) ^ a.val else 0

private theorem seed_zero (j : Fin (min k d)) : D E k d (seed E j) = 0 := by
  ext a b
  simp only [D, liftOp, LinearMap.coe_mk, AddHom.coe_mk, next, seed, Pi.zero_apply]
  by_cases h : a.val + b.val + 1 = start j
  · rw [dite_eq_left (by unfold start at h; omega), dite_eq_left (by unfold start at h; omega)]
    simp [show a.val + 1 + b.val = start j by omega,
      show a.val + (b.val + 1) = start j by omega, pow_succ]
  · split_ifs <;> first | omega | simp

def coeff (E : Type*) [Field E] (n r : ℕ) : E := (r + 1 : E) * (n - (r : E))

def chain (E : Type*) [Field E] (j : Fin (min k d)) : ℕ → Grid E k d
  | 0 => seed E j
  | r + 1 => (coeff E (degree k d j) r)⁻¹ • F E k d (chain E j r)

private theorem support (j : Fin (min k d)) (r : ℕ) (a : Fin k) (b : Fin d)
    (h : a.val + b.val ≠ start j + r) : chain E j r a b = 0 := by
  induction r generalizing a b with
  | zero => simp [chain, seed, show a.val + b.val ≠ start j by omega]
  | succ r ih =>
    rw [chain]
    simp only [F, liftOp, raiseOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply]
    split <;> split <;>
      (repeat rw [ih _ _ (by simp only; omega)]) <;> simp

private theorem comm_chain (j : Fin (min k d)) (r : ℕ) :
    D E k d (F E k d (chain E j r)) = F E k d (D E k d (chain E j r)) +
      ((degree k d j : E) - 2 * r) • chain E j r := by
  ext a b
  rw [comm_grid, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : a.val + b.val = start j + r
  · have e : k + d + 2 * r = degree k d j + 2 + 2 * (a.val + b.val) := by
      unfold start at h
      unfold degree
      omega
    have he := congrArg (Nat.cast (R := E)) e
    push_cast at he
    congr 2
    linear_combination he
  · rw [support j r a b h]; simp

variable [CharZero E]

private theorem coeff_ne {n r : ℕ} (h : r < n) : coeff E n r ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast Nat.succ_ne_zero r
  · exact sub_ne_zero.mpr (mt (fun e => Nat.cast_injective e) h.ne')

private theorem step (j : Fin (min k d)) (r : ℕ) (hr : r < degree k d j) :
    D E k d (chain E j (r + 1)) = chain E j r := by
  induction r with
  | zero =>
    rw [chain.eq_2, map_smul, comm_chain, chain, seed_zero, map_zero, zero_add]
    simpa [coeff] using inv_smul_smul₀ (coeff_ne (E := E) hr) (seed E j)
  | succ r ih =>
    have lt : r < degree k d j := by omega
    have e : F E k d (chain E j r) =
        coeff E (degree k d j) r • chain E j (r + 1) := by
      rw [chain, smul_inv_smul₀ (coeff_ne lt)]
    rw [chain, map_smul, comm_chain, ih lt, e, ← add_smul,
      show coeff E (degree k d j) r + ((degree k d j : E) - 2 * ↑(r + 1)) =
        coeff E (degree k d j) (r + 1) by unfold coeff; push_cast; ring,
      inv_smul_smul₀ (coeff_ne hr)]


abbrev Blocks (E : Type*) (k d : ℕ) :=
  (j : Fin (min k d)) → V E (degree k d j + 1)

def shifts (E : Type*) [Field E] (k d : ℕ) : End E (Blocks E k d) :=
  LinearMap.pi fun j => (N E _).comp (LinearMap.proj j)

def expand (E : Type*) [Field E] (k d : ℕ) :
    Blocks E k d →ₗ[E] Grid E k d where
  toFun x := ∑ j, ∑ i, x j i • chain E j i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, mul_smul]

private theorem expand_shift (x : Blocks E k d) :
    expand E k d (shifts E k d x) = D E k d (expand E k d x) := by
  simp only [expand, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i =>
    x j i • D E k d (chain E j i.val))]
  simp only [shifts, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    next, Fin.val_last, lt_self_iff_false, dite_false, zero_smul, add_zero, Fin.val_zero,
    chain, seed_zero, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.val_succ, step j i i.isLt, dite_eq_left (by simp)]
  rfl


omit [CharZero E] in
private theorem on_heads (x : Blocks E k d) (h : shifts E k d x = 0)
    (e : expand E k d x = 0) : x = 0 := by
  have z (j : Fin (min k d)) (i : Fin (degree k d j)) : x j i.succ = 0 := by
    have g : N E _ (x j) i.castSucc = 0 := congrFun (congrFun h j) i.castSucc
    rw [next, dite_eq_left (by simp)] at g
    exact g
  have s : ∑ j, x j 0 • seed E j = 0 := by
    rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_succ]
    simp [z, chain]
  funext j i
  refine Fin.cases ?_ (z j) i
  let a : Fin k := ⟨0, by have := j.isLt; omega⟩
  let b : Fin d := ⟨start j, by unfold start; omega⟩
  have g := congrFun (congrFun s a) b
  simp only [Finset.sum_apply, Pi.smul_apply, seed, a, b, zero_add, pow_zero,
    smul_eq_mul, Pi.zero_apply] at g
  rw [Finset.sum_eq_single j] at g
  · simpa using g
  · intro l _ hl
    have ne : start j ≠ start l := by
      unfold start
      have := Fin.val_ne_of_ne hl
      omega
    simp [ne]
  · simp

omit [CharZero E] in
theorem shifts_pow (x : Blocks E k d) (r : ℕ) (j : Fin (min k d)) :
    (shifts E k d ^ r) x j = (N E _ ^ r) (x j) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact congrArg (N E _) ih

theorem independent : Function.Injective (expand E k d) := by
  have aux (r : ℕ) (x : Blocks E k d) (h : expand E k d x = 0)
      (z : (shifts E k d ^ r) x = 0) : x = 0 := by
    induction r generalizing x with
    | zero => exact z
    | succ r ih =>
      rw [pow_succ, mul_apply_eq_comp] at z
      exact on_heads x (ih _ (by rw [expand_shift, h, map_zero]) z) h
  apply inj
  intro x h
  apply aux (k + d) x h
  funext j i
  have := i.isLt
  unfold degree at this
  rw [shifts_pow, shift_pow, dite_eq_right (by unfold degree; omega)]
  rfl

theorem sum_lengths (k d : ℕ) :
    ∑ j : Fin (min k d), (degree k d j + 1) = k * d := by
  rw [Fin.sum_univ_eq_sum_range (fun i => degree k d i + 1)]
  simp only [degree, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.sum_mul, mul_comm 2, Finset.sum_range_id_mul_two]
  rcases le_total k d with h | h
  · rw [min_eq_left h, Nat.sub_eq_zero_of_le h, mul_zero, zero_add]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one]
      nlinarith [Nat.sub_add_cancel h]
  · rw [min_eq_right h, Nat.sub_eq_zero_of_le h, mul_zero, add_zero]
    cases d with
    | zero => simp
    | succ d =>
      rw [Nat.succ_sub_one]
      nlinarith [Nat.sub_add_cancel h]

def basisGrid (E : Type*) [Field E] [CharZero E] (k d : ℕ) :
    Blocks E k d ≃ₗ[E] Grid E k d :=
  LinearEquiv.ofInjectiveOfFinrankEq (expand E k d) independent (by
    unfold Blocks Grid V
    simp only [finrank_pi_fintype, finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    exact sum_lengths k d)


variable (E k d)

abbrev Space := V E k ⊗[E] V E d

def additive : End E (Space E k d) :=
  TensorProduct.map (N E k) 1 + TensorProduct.map 1 (N E d)

def productOp : End E (Space E k d) := TensorProduct.map (T E k) (T E d)

def gridEquiv : Space E k d ≃ₗ[E] Grid E k d :=
  TensorProduct.comm E _ _ ≪≫ₗ piScalarRight E E _ _

def shear : Grid E k d ≃ₗ[E] Grid E k d :=
  LinearEquiv.piCongrRight fun i : Fin k =>
    LinearEquiv.ofInjectiveOfFinrankEq (T E d ^ i.val)
      (by rw [show ⇑(T E d ^ i.val) = (⇑(T E d))^[i.val] by
            funext x; exact pow_apply_eq_iterate _ _ _]
          exact T_injective.iterate _) rfl

variable {E k d}

omit [CharZero E] in
private theorem grid_pure (x : V E k) (y : V E d) (i : Fin k) :
    gridEquiv E k d (x ⊗ₜ[E] y) i = x i • y := by
  simp [gridEquiv, piScalarRight_apply, piScalarRightHom_tmul]

omit [CharZero E] in
private theorem row (x : Grid E k d) (i : Fin k) :
    D E k d x i = (if h : i.val + 1 < k then x ⟨_, h⟩ else 0) + N E d (x i) := by
  ext j
  simp only [D, liftOp, LinearMap.coe_mk, AddHom.coe_mk, next, Pi.add_apply]
  split <;> rfl

omit [CharZero E] in
private theorem grid_additive (z : Space E k d) :
    gridEquiv E k d (additive E k d z) = D E k d (gridEquiv E k d z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    funext i
    simp only [additive, LinearMap.add_apply, map_tmul, map_add, Pi.add_apply,
      one_apply_eq_self, grid_pure, row, next, map_smul]
    split <;> simp

omit [CharZero E] in
private theorem shear_apply (x : Grid E k d) (i : Fin k) :
    shear E k d x i = (T E d ^ i.val) (x i) := rfl

omit [CharZero E] in
private theorem grid_product (z : Space E k d) :
    shear E k d (gridEquiv E k d (productOp E k d z)) =
      (1 + D E k d : End E _) (shear E k d (gridEquiv E k d z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    funext i
    rw [LinearMap.add_apply, one_apply_eq_self, Pi.add_apply, row, add_left_comm,
      ← show ∀ v : V E d, T E d v = v + N E d v from fun _ => rfl]
    simp only [productOp, map_tmul, shear_apply, grid_pure, map_smul]
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ',
      show T E k x i = x i + N E k x i from rfl, next, add_smul, add_comm]
    split <;> simp

/-- Finite direct sums are represented as dependent products. -/
def nilBasis (E : Type*) [Field E] [CharZero E] (k d : ℕ) :
    Space E k d ≃ₗ[E] Blocks E k d :=
  gridEquiv E k d ≪≫ₗ (basisGrid E k d).symm

def unipBasis (E : Type*) [Field E] [CharZero E] (k d : ℕ) :
    Space E k d ≃ₗ[E] Blocks E k d :=
  gridEquiv E k d ≪≫ₗ shear E k d ≪≫ₗ (basisGrid E k d).symm

private theorem basis_shift (x : Grid E k d) :
    (basisGrid E k d).symm (D E k d x) = shifts E k d ((basisGrid E k d).symm x) := by
  apply (basisGrid E k d).injective
  rw [LinearEquiv.apply_symm_apply]
  have h (y : Blocks E k d) :
      basisGrid E k d (shifts E k d y) = D E k d (basisGrid E k d y) := expand_shift y
  rw [h, LinearEquiv.apply_symm_apply]

theorem nilpotent (z : Space E k d) :
    nilBasis E k d (additive E k d z) = shifts E k d (nilBasis E k d z) := by
  simp only [nilBasis, LinearEquiv.trans_apply, grid_additive, basis_shift]

theorem unipotent (z : Space E k d) (j : Fin (min k d)) :
    unipBasis E k d (productOp E k d z) j = T E _ (unipBasis E k d z j) := by
  simp only [unipBasis, LinearEquiv.trans_apply, grid_product, LinearMap.add_apply,
    one_apply_eq_self, map_add, basis_shift]
  rfl


theorem power_coordinates (z : Space E k d) (r : ℕ) (j : Fin (min k d)) :
    unipBasis E k d (((productOp E k d - 1) ^ r) z) j =
      (N E _ ^ r) (unipBasis E k d z j) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.sub_apply,
      one_apply_eq_self, map_sub, Pi.sub_apply, unipotent, T, LinearMap.add_apply,
      one_apply_eq_self, add_sub_cancel_left, ih]

abbrev Trunc (E : Type*) (k d r : ℕ) :=
  (j : Fin (min k d)) → V E (min r (degree k d j + 1))

private def pad (E : Type*) [Field E] (k d r : ℕ) :
    Trunc E k d r →ₗ[E] Blocks E k d where
  toFun x j i := if h : i.val < r then x j ⟨i.val, lt_min h i.isLt⟩ else 0
  map_add' x y := by ext j i; simp; split <;> simp
  map_smul' c x := by ext j i; simp

theorem kernel_powers (E : Type*) [Field E] [CharZero E] (k d r : ℕ) :
    finrank E (LinearMap.ker ((productOp E k d - 1) ^ r)) =
      ∑ j : Fin (min k d), min r (degree k d j + 1) := by
  let e := unipBasis E k d
  let f := e.symm.toLinearMap.comp (pad E k d r)
  have hf : Function.Injective f := by
    apply inj
    intro x h
    have z : pad E k d r x = 0 := e.symm.injective (h.trans (map_zero e.symm).symm)
    funext j i
    have hi := lt_min_iff.mp i.isLt
    have g := congrFun (congrFun z j) ⟨i.val, hi.2⟩
    simpa [pad, hi.1] using g
  have eq : LinearMap.ker ((productOp E k d - 1) ^ r) = LinearMap.range f := by
    ext z
    rw [LinearMap.mem_ker, ← e.injective.eq_iff, map_zero, LinearMap.mem_range]
    constructor
    · intro h
      refine ⟨fun j i => e z j ⟨i.val, (lt_min_iff.mp i.isLt).2⟩, ?_⟩
      apply e.injective
      rw [show ∀ x, e (f x) = pad E k d r x from fun _ => e.apply_symm_apply _]
      funext j i
      simp only [pad, LinearMap.coe_mk, AddHom.coe_mk]
      split
      · rfl
      · have g := congrFun (congrFun h j) ⟨i.val - r, by omega⟩
        change unipBasis E k d _ j _ = (0 : E) at g
        rw [power_coordinates, shift_pow, dite_eq_left (by simp; omega)] at g
        symm
        convert g using 2
        exact Fin.ext (by simp; omega)
    · rintro ⟨x, rfl⟩
      funext j i
      change unipBasis E k d _ j i = (0 : E)
      rw [power_coordinates, shift_pow]
      change (if h : i.val + r < _ then e (f x) j ⟨_, h⟩ else 0) = 0
      rw [show e (f x) = pad E k d r x from e.apply_symm_apply _]
      split <;> simp [pad]
  rw [eq, LinearMap.finrank_range_of_inj hf]
  simp [Trunc, V, finrank_pi_fintype]

theorem invariants (E : Type*) [Field E] [CharZero E] (k d : ℕ) :
    finrank E (LinearMap.ker (productOp E k d - 1)) = min k d := by
  have h := kernel_powers E k d 1
  rw [pow_one] at h
  simpa [min_eq_left (Nat.succ_le_succ (Nat.zero_le _))] using h


/-- Count the blocks of length exactly n in the displayed Jordan basis. -/
def multiplicity (k d n : ℕ) :=
  ∑ j : Fin (min k d), if degree k d j + 1 = n then 1 else 0

theorem multiplicity_eq (k d n : ℕ) :
    multiplicity k d n =
      if ∃ j : Fin (min k d), degree k d j + 1 = n then 1 else 0 := by
  unfold multiplicity
  split
  · rename_i h
    obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hi
      have := Fin.val_ne_of_ne hi
      unfold degree at *
      split <;> omega
    · simp
  · rename_i h
    push Not at h
    simp [h]

/-- The second difference of the nullities recovers the same multiplicities. -/
theorem multiplicity_intrinsic (E : Type*) [Field E] [CharZero E] (k d n : ℕ) :
    let nullity := fun r : ℕ => finrank E (LinearMap.ker ((productOp E k d - 1) ^ r))
    nullity n + nullity (n + 2) + multiplicity k d (n + 1) = 2 * nullity (n + 1) := by
  simp only [kernel_powers, multiplicity, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> omega

theorem twisted (c ε : E) (z : Space E k d) (j : Fin (min k d)) :
    unipBasis E k d (TensorProduct.map (c • T E k) (ε • T E d) z) j =
      (c * ε) • T E _ (unipBasis E k d z j) := by
  rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, Pi.smul_apply,
    Pi.smul_apply, mul_smul]
  exact congrArg (fun v => c • ε • v) (unipotent z j)

open Classical in
def sector (c : E) : Fin 3 := if c = 1 then 0 else if c = -1 then 1 else 2

def sign (E : Type*) [Field E] (i : Fin 3) (d : ℕ) : E :=
  if i = 2 ∧ d % 2 = 0 then -1 else 1

theorem sector_sign (i : Fin 3) (d : ℕ) (c : E) :
    sector (c * sign E i d) =
      if i = 2 ∧ d % 2 = 0 then flipSector (sector c) else sector c := by
  unfold sign
  split
  · have h : (-1 : E) ≠ 1 := by
      intro e
      have z : (2 : E) = 0 := by linear_combination -e
      exact two_ne_zero z
    by_cases h₁ : c = 1
    · subst c; simp [sector, h, flipSector]
    by_cases h₂ : c = -1
    · subst c; simp [sector, h, flipSector]
    simp [sector, h₁, h₂, neg_eq_iff_eq_neg, flipSector]
  · simp

theorem pooled (i : Fin 3) (d : ℕ) (c : E) (h : sector c = 2) :
    sector (c * sign E i d) = 2 := by
  rw [sector_sign, h]
  simp [flipSector]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [AddCommGroup M] [Module E M]

/-- Local inertia in split Jordan coordinates. Each index denotes one block. -/
structure Presentation (A : End E M) (n : ι → ℕ) (c : ι → Eˣ) where
  basis : M ≃ₗ[E] ((a : ι) → V E (n a + 1))
  action : ∀ x a, basis (A x) a = (c a : E) • T E _ (basis x a)

variable {A : End E M} {n : ι → ℕ} {c : ι → Eˣ}

def Presentation.tensorBasis (p : Presentation A n c) (d : ℕ) :
    M ⊗[E] V E d ≃ₗ[E] ((a : ι) → Blocks E (n a + 1) d) :=
  TensorProduct.congr p.basis (LinearEquiv.refl E _) ≪≫ₗ
    TensorProduct.piLeft E _ _ ≪≫ₗ LinearEquiv.piCongrRight fun _ => unipBasis E _ d

private theorem pure (p : Presentation A n c) (x : M) (y : V E d) (a : ι) :
    p.tensorBasis d (x ⊗ₜ[E] y) a = unipBasis E _ d (p.basis x a ⊗ₜ[E] y) := by
  simp [Presentation.tensorBasis, piRight_apply, piRightHom_tmul]

theorem Presentation.tensor_action (p : Presentation A n c) (i : Fin 3)
    (z : M ⊗[E] V E d) (a : ι) (j : Fin (min (n a + 1) d)) :
    p.tensorBasis d (TensorProduct.map A (sign E i d • T E d) z) a j =
      ((c a : E) * sign E i d) • T E _ (p.tensorBasis d z a j) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, smul_add]
  | tmul x y =>
    rw [map_tmul, pure, pure, p.action]
    simpa only [map_tmul, LinearMap.smul_apply] using
      twisted (c a : E) (sign E i d) (p.basis x a ⊗ₜ[E] y) j


open MonodromyRecord

private theorem supported_sum {α : Type*} [Fintype α] (f : α → Test → ℤ)
    (h : ∀ a, Supported (f a)) : Supported (fun t => ∑ a, f a t) := by
  classical
  suffices ∀ s : Finset α, Supported (fun t => ∑ a ∈ s, f a t) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Supported.zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact .add (h a) ih

/-- Split local data at all three marks, with finite block index sets. -/
structure LocalData (E M : Type*) [Field E] [AddCommGroup M] [Module E M] where
  count : Fin 3 → ℕ
  index : (i : Fin 3) → Fin (count i) → ℕ
  eigen : (i : Fin 3) → Fin (count i) → Eˣ
  inertia : Fin 3 → End E M
  jordan : ∀ i, Presentation (inertia i) (index i) (eigen i)
  defect : ℕ

namespace LocalData
variable (L : LocalData E M)

def record : MonodromyRecord where
  eval t := (L.defect : ℤ) * t .defect +
    ∑ i, ∑ a, t (.block i (sector (L.eigen i a : E)) (L.index i a))
  finite := by
    apply Supported.add (.scale _ (.unit _))
    apply supported_sum
    intro i
    apply supported_sum
    exact fun _ => .unit _

/-- Read the eigenvalues and lengths off the tensor basis at each mark. -/
def output (d : ℕ) : MonodromyRecord where
  eval t := ((d * L.defect : ℕ) : ℤ) * t .defect +
    ∑ i, ∑ a, ∑ j : Fin (min (L.index i a + 1) d),
      t (.block i (sector ((L.eigen i a : E) * sign E i d)) (degree (L.index i a + 1) d j))
  finite := by
    apply Supported.add (.scale _ (.unit _))
    apply supported_sum
    intro i
    apply supported_sum
    intro a
    apply supported_sum
    exact fun _ => .unit _

private theorem eval_series (f : ℕ → MonodromyRecord) (t : Test) (b : ℕ) :
    (series f b).eval t = ∑ j : Fin b, (f j).eval t := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (f j).eval t)]
  induction b with
  | zero => simp [series]
  | succ b ih => rw [series, eval_add, ih, Finset.sum_range_succ]

theorem exact_match (d : ℕ) : L.output d = opOrdinary L.record d := by
  ext t
  simp only [output, record, opOrdinary, MonodromyRecord.bind, ordinaryRay, eval_scale,
    eval_unit, tensor, eval_series, sector_sign, Nat.cast_mul, degree, add_zero]
  congr 1
  ring

omit [CharZero E] in
theorem extra_output (d : ℕ) : (L.output d).eval extra = (d : ℤ) * L.defect := by
  simp [output, extra]

/-- The pooled rank is a separate statistic at each mark. -/
def pooledTest (m : Fin 3) : Test
  | .defect => 0
  | .block i s b => if i = m ∧ s = 2 then (b : ℤ) + 1 else 0

private theorem pooled_iff (i : Fin 3) (c : E) (d : ℕ) :
    sector (c * sign E i d) = 2 ↔ sector c = 2 := by
  rw [sector_sign]
  split
  · generalize sector c = s
    fin_cases s <;> decide
  · rfl

theorem pooled_rank (m : Fin 3) (d : ℕ) :
    (L.output d).eval (pooledTest m) = (d : ℤ) * L.record.eval (pooledTest m) := by
  simp only [output, record, pooledTest, mul_zero, zero_add, pooled_iff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h : i = m ∧ sector (L.eigen i a : E) = 2
  · simp only [ite_eq_left h]
    have e := congrArg (Nat.cast (R := ℤ)) (sum_lengths (L.index i a + 1) d)
    push_cast at e
    rw [e, mul_comm]
  · simp [h]

/-- The local rule for any tensor factor presented in the specified signed block basis.
The second basis can in particular be a Jordan basis for a symmetric power. -/
theorem ordinary {W : Type*} [AddCommGroup W] [Module E W] (d : ℕ)
    (B : Fin 3 → End E W) (b : Fin 3 → W ≃ₗ[E] V E d)
    (hb : ∀ i y, b i (B i y) = sign E i d • T E d (b i y)) :
    L.output d = opOrdinary L.record d ∧
    ∀ i, ∃ e : M ⊗[E] W ≃ₗ[E] ((a : Fin (L.count i)) → Blocks E (L.index i a + 1) d),
      ∀ z a j, e (TensorProduct.map (L.inertia i) (B i) z) a j =
        ((L.eigen i a : E) * sign E i d) • T E _ (e z a j) := by
  refine ⟨L.exact_match d, fun i => ?_⟩
  let g := TensorProduct.congr (LinearEquiv.refl E M) (b i)
  refine ⟨g ≪≫ₗ (L.jordan i).tensorBasis d, fun z a j => ?_⟩
  have h : g (TensorProduct.map (L.inertia i) (B i) z) =
      TensorProduct.map (L.inertia i) (sign E i d • T E d) (g z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [g, hb]
  rw [LinearEquiv.trans_apply, h, Presentation.tensor_action]
  rfl

end LocalData

end Paley.Arithmetic.UnipotentCG
