/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Bidegree Spaces and Graph Interpolation (`lem:interp`)

Implements the bidegree polynomial spaces `𝒱_{d,e} ⊆ K[X, Y, b, c]`, cleared `s`-series
evaluation `X(s) = u + (u - c)^2 s`, `Y(s) = v - b s / (1 + (u - c) s)` (avoiding all
denominators), the lifted graph polynomial `graphPoly`, and both parts of the Interpolation
Lemma (`lem:interp`).
-/

public section

namespace Paley.Incidence

/-- The four affine variables `X, Y, b, c` of the lifted graph space. -/
inductive Var4 : Type
  | X | Y | b | c
  deriving DecidableEq, Repr

instance : Fintype Var4 where
  elems := {.X, .Y, .b, .c}
  complete := fun x => by cases x <;> simp

/-- The two parameter variables `b, c`. -/
inductive Var2 : Type
  | b | c
  deriving DecidableEq, Repr

instance : Fintype Var2 where
  elems := {.b, .c}
  complete := fun x => by cases x <;> simp

/-- The two base variables `X, Y`. -/
inductive VarXY : Type
  | X | Y
  deriving DecidableEq, Repr

instance : Fintype VarXY where
  elems := {.X, .Y}
  complete := fun x => by cases x <;> simp

section BidegreeSpaces

variable {K : Type*} [Field K]

/-- Total degree of `P ∈ K[X, Y, b, c]` in `(X, Y)`. -/
@[expose] noncomputable def degXY (P : MvPolynomial Var4 K) : ℕ :=
  P.support.sup (fun m => m .X + m .Y)

lemma degXY_eq_sup (P : MvPolynomial Var4 K) :
    degXY P = P.support.sup (fun m => m .X + m .Y) := rfl

/-- Total degree of `P ∈ K[X, Y, b, c]` in `(b, c)`. -/
@[expose] noncomputable def degBC (P : MvPolynomial Var4 K) : ℕ :=
  P.support.sup (fun m => m .b + m .c)

lemma degBC_eq_sup (P : MvPolynomial Var4 K) :
    degBC P = P.support.sup (fun m => m .b + m .c) := rfl

/-- Equivalence `Var4 ≃ Var2 ⊕ VarXY`. -/
def var4EquivBC : Var4 ≃ Var2 ⊕ VarXY where
  toFun := fun | .X => .inr .X | .Y => .inr .Y | .b => .inl .b | .c => .inl .c
  invFun := fun | .inl .b => .b | .inl .c => .c | .inr .X => .X | .inr .Y => .Y
  left_inv := fun v => by cases v <;> rfl
  right_inv := fun v => by rcases v with (v | v) <;> cases v <;> rfl

/-- Equivalence `Var4 ≃ VarXY ⊕ Var2`. -/
def var4EquivXY : Var4 ≃ VarXY ⊕ Var2 where
  toFun := fun | .X => .inl .X | .Y => .inl .Y | .b => .inr .b | .c => .inr .c
  invFun := fun | .inl .X => .X | .inl .Y => .Y | .inr .b => .b | .inr .c => .c
  left_inv := fun v => by cases v <;> rfl
  right_inv := fun v => by rcases v with (v | v) <;> cases v <;> rfl

/-- View `K[X, Y, b, c]` as `(K[X, Y])[b, c]`. -/
noncomputable def toPolyBC (K : Type*) [Field K] :
    MvPolynomial Var4 K ≃ₐ[K] MvPolynomial Var2 (MvPolynomial VarXY K) :=
  (MvPolynomial.renameEquiv K var4EquivBC).trans (MvPolynomial.sumAlgEquiv K Var2 VarXY)

/-- View `K[X, Y, b, c]` as `(K[b, c])[X, Y]`. -/
noncomputable def toPolyXY (K : Type*) [Field K] :
    MvPolynomial Var4 K ≃ₐ[K] MvPolynomial VarXY (MvPolynomial Var2 K) :=
  (MvPolynomial.renameEquiv K var4EquivXY).trans (MvPolynomial.sumAlgEquiv K VarXY Var2)

private lemma totalDegree_finset_sum_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (n : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

private lemma toPolyBC_monomial (s : Var4 →₀ ℕ) (a : K) :
    toPolyBC K (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun | .b => s .b | .c => s .c))
        (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun | .X => s .X | .Y => s .Y)) a) := by
  have huniv4 : (Finset.univ : Finset Var4) = {.X, .Y, .b, .c} := rfl
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod,
    huniv4]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.prod_insert,
    Finset.prod_singleton, reduceCtorEq, or_self, not_false_eq_true, map_pow]
  have hC : toPolyBC K (MvPolynomial.C a) = MvPolynomial.C (MvPolynomial.C a) := by
    simp [toPolyBC]
  have hX : toPolyBC K (MvPolynomial.X .X) = MvPolynomial.C (MvPolynomial.X .X) := by
    simp [toPolyBC, var4EquivBC]
  have hY : toPolyBC K (MvPolynomial.X .Y) = MvPolynomial.C (MvPolynomial.X .Y) := by
    simp [toPolyBC, var4EquivBC]
  have hb : toPolyBC K (MvPolynomial.X .b) = MvPolynomial.X .b := by
    simp [toPolyBC, var4EquivBC]
  have hc : toPolyBC K (MvPolynomial.X .c) = MvPolynomial.X .c := by
    simp [toPolyBC, var4EquivBC]
  rw [hC, hX, hY, hb, hc]
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
  have huniv2 : (Finset.univ : Finset Var2) = {.b, .c} := rfl
  have hunivXY : (Finset.univ : Finset VarXY) = {.X, .Y} := rfl
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), huniv2, hunivXY]
  simp only [Finset.prod_pair (by decide : (Var2.b : Var2) ≠ .c),
    Finset.prod_pair (by decide : (VarXY.X : VarXY) ≠ .Y), map_mul, map_pow]
  have hb' : (Finsupp.equivFunOnFinite.symm
      (fun | .b => s .b | .c => s .c) : Var2 →₀ ℕ) .b = s .b := rfl
  have hc' : (Finsupp.equivFunOnFinite.symm
      (fun | .b => s .b | .c => s .c) : Var2 →₀ ℕ) .c = s .c := rfl
  have hX' : (Finsupp.equivFunOnFinite.symm
      (fun | .X => s .X | .Y => s .Y) : VarXY →₀ ℕ) .X = s .X := rfl
  have hY' : (Finsupp.equivFunOnFinite.symm
      (fun | .X => s .X | .Y => s .Y) : VarXY →₀ ℕ) .Y = s .Y := rfl
  rw [hb', hc', hX', hY']
  ring

private lemma toPolyXY_monomial (s : Var4 →₀ ℕ) (a : K) :
    toPolyXY K (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun | .X => s .X | .Y => s .Y))
        (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun | .b => s .b | .c => s .c)) a) := by
  have huniv4 : (Finset.univ : Finset Var4) = {.X, .Y, .b, .c} := rfl
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod,
    huniv4]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.prod_insert,
    Finset.prod_singleton, reduceCtorEq, or_self, not_false_eq_true, map_pow]
  have hC : toPolyXY K (MvPolynomial.C a) = MvPolynomial.C (MvPolynomial.C a) := by
    simp [toPolyXY]
  have hX : toPolyXY K (MvPolynomial.X .X) = MvPolynomial.X .X := by
    simp [toPolyXY, var4EquivXY]
  have hY : toPolyXY K (MvPolynomial.X .Y) = MvPolynomial.X .Y := by
    simp [toPolyXY, var4EquivXY]
  have hb : toPolyXY K (MvPolynomial.X .b) = MvPolynomial.C (MvPolynomial.X .b) := by
    simp [toPolyXY, var4EquivXY]
  have hc : toPolyXY K (MvPolynomial.X .c) = MvPolynomial.C (MvPolynomial.X .c) := by
    simp [toPolyXY, var4EquivXY]
  rw [hC, hX, hY, hb, hc]
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
  have huniv2 : (Finset.univ : Finset Var2) = {.b, .c} := rfl
  have hunivXY : (Finset.univ : Finset VarXY) = {.X, .Y} := rfl
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hunivXY, huniv2]
  simp only [Finset.prod_pair (by decide : (VarXY.X : VarXY) ≠ .Y),
    Finset.prod_pair (by decide : (Var2.b : Var2) ≠ .c), map_mul, map_pow]
  have hb' : (Finsupp.equivFunOnFinite.symm
      (fun | .b => s .b | .c => s .c) : Var2 →₀ ℕ) .b = s .b := rfl
  have hc' : (Finsupp.equivFunOnFinite.symm
      (fun | .b => s .b | .c => s .c) : Var2 →₀ ℕ) .c = s .c := rfl
  have hX' : (Finsupp.equivFunOnFinite.symm
      (fun | .X => s .X | .Y => s .Y) : VarXY →₀ ℕ) .X = s .X := rfl
  have hY' : (Finsupp.equivFunOnFinite.symm
      (fun | .X => s .X | .Y => s .Y) : VarXY →₀ ℕ) .Y = s .Y := rfl
  rw [hb', hc', hX', hY']
  ring

private lemma coeff_toPolyBC (P : MvPolynomial Var4 K) (mBC : Var2 →₀ ℕ) (mXY : VarXY →₀ ℕ) :
    ((toPolyBC K P).coeff mBC).coeff mXY =
      P.coeff (Finsupp.equivFunOnFinite.symm
        (fun | .X => mXY .X | .Y => mXY .Y | .b => mBC .b | .c => mBC .c)) := by
  classical
  let m : Var4 →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun | .X => mXY .X | .Y => mXY .Y | .b => mBC .b | .c => mBC .c)
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [toPolyBC_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h1 : Finsupp.equivFunOnFinite.symm (fun | .b => s .b | .c => s .c) = mBC
    · rw [ite_eq_left h1, MvPolynomial.coeff_monomial]
      by_cases h2 : Finsupp.equivFunOnFinite.symm (fun | .X => s .X | .Y => s .Y) = mXY
      · have heq : s = m := by
          ext v; cases v
          · simpa [m] using congrArg (fun f : VarXY →₀ ℕ => f .X) h2
          · simpa [m] using congrArg (fun f : VarXY →₀ ℕ => f .Y) h2
          · simpa [m] using congrArg (fun f : Var2 →₀ ℕ => f .b) h1
          · simpa [m] using congrArg (fun f : Var2 →₀ ℕ => f .c) h1
        rw [ite_eq_left h2, ite_eq_left heq]
      · have hne : s ≠ m := by
          intro rfl; apply h2; ext w; cases w <;> simp [m]
        rw [ite_eq_right h2, ite_eq_right hne]
    · have hne : s ≠ m := by
        intro rfl; apply h1; ext w; cases w <;> simp [m]
      rw [ite_eq_right h1, ite_eq_right hne]
      simp
  | add p q hp hq =>
    simp [map_add, hp, hq]

private lemma coeff_toPolyXY (P : MvPolynomial Var4 K) (mXY : VarXY →₀ ℕ) (mBC : Var2 →₀ ℕ) :
    ((toPolyXY K P).coeff mXY).coeff mBC =
      P.coeff (Finsupp.equivFunOnFinite.symm
        (fun | .X => mXY .X | .Y => mXY .Y | .b => mBC .b | .c => mBC .c)) := by
  classical
  let m : Var4 →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun | .X => mXY .X | .Y => mXY .Y | .b => mBC .b | .c => mBC .c)
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [toPolyXY_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h1 : Finsupp.equivFunOnFinite.symm (fun | .X => s .X | .Y => s .Y) = mXY
    · rw [ite_eq_left h1, MvPolynomial.coeff_monomial]
      by_cases h2 : Finsupp.equivFunOnFinite.symm (fun | .b => s .b | .c => s .c) = mBC
      · have heq : s = m := by
          ext v; cases v
          · simpa [m] using congrArg (fun f : VarXY →₀ ℕ => f .X) h1
          · simpa [m] using congrArg (fun f : VarXY →₀ ℕ => f .Y) h1
          · simpa [m] using congrArg (fun f : Var2 →₀ ℕ => f .b) h2
          · simpa [m] using congrArg (fun f : Var2 →₀ ℕ => f .c) h2
        rw [ite_eq_left h2, ite_eq_left heq]
      · have hne : s ≠ m := by
          intro rfl; apply h2; ext w; cases w <;> simp [m]
        rw [ite_eq_right h2, ite_eq_right hne]
    · have hne : s ≠ m := by
        intro rfl; apply h1; ext w; cases w <;> simp [m]
      rw [ite_eq_right h1, ite_eq_right hne]
      simp
  | add p q hp hq =>
    simp [map_add, hp, hq]

lemma degBC_eq_totalDegree_toPolyBC (P : MvPolynomial Var4 K) :
    degBC P = (toPolyBC K P).totalDegree := by
  classical
  apply le_antisymm
  · rw [degBC, Finset.sup_le_iff]
    intro m hm
    let mBC : Var2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun | .b => m .b | .c => m .c)
    let mXY : VarXY →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun | .X => m .X | .Y => m .Y)
    have hm_eq : Finsupp.equivFunOnFinite.symm
        (fun | .X => mXY .X | .Y => mXY .Y | .b => mBC .b | .c => mBC .c) = m := by
      ext v; cases v <;> simp [mBC, mXY]
    have hcoeff : ((toPolyBC K P).coeff mBC).coeff mXY = P.coeff m := by
      rw [coeff_toPolyBC, hm_eq]
    have hmem : mBC ∈ (toPolyBC K P).support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
      exact (MvPolynomial.mem_support_iff.mp hm) hcoeff.symm
    have hsum : mBC.sum (fun _ e => e) = m .b + m .c := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have : (Finset.univ : Finset Var2) = {.b, .c} := rfl
      rw [this, Finset.sum_pair (by decide)]
      simp [mBC]
    rw [← hsum]
    exact Finset.le_sup (f := fun s : Var2 →₀ ℕ => s.sum (fun _ e => e)) hmem
  · rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro mBC hmBC
    have hne : (toPolyBC K P).coeff mBC ≠ 0 := MvPolynomial.mem_support_iff.mp hmBC
    obtain ⟨mXY, hmXY⟩ := MvPolynomial.support_nonempty.mpr hne
    let m : Var4 →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun | .X => mXY .X | .Y => mXY .Y | .b => mBC .b | .c => mBC .c)
    have hm : m ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, ← coeff_toPolyBC]
      exact MvPolynomial.mem_support_iff.mp hmXY
    have hsum : mBC.sum (fun _ e => e) = m .b + m .c := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have : (Finset.univ : Finset Var2) = {.b, .c} := rfl
      rw [this, Finset.sum_pair (by decide)]
      simp [m]
    rw [hsum]
    exact Finset.le_sup (f := fun s : Var4 →₀ ℕ => s .b + s .c) hm

lemma degXY_eq_totalDegree_toPolyXY (P : MvPolynomial Var4 K) :
    degXY P = (toPolyXY K P).totalDegree := by
  classical
  apply le_antisymm
  · rw [degXY, Finset.sup_le_iff]
    intro m hm
    let mXY : VarXY →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun | .X => m .X | .Y => m .Y)
    let mBC : Var2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun | .b => m .b | .c => m .c)
    have hm_eq : Finsupp.equivFunOnFinite.symm
        (fun | .X => mXY .X | .Y => mXY .Y | .b => mBC .b | .c => mBC .c) = m := by
      ext v; cases v <;> simp [mBC, mXY]
    have hcoeff : ((toPolyXY K P).coeff mXY).coeff mBC = P.coeff m := by
      rw [coeff_toPolyXY, hm_eq]
    have hmem : mXY ∈ (toPolyXY K P).support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
      exact (MvPolynomial.mem_support_iff.mp hm) hcoeff.symm
    have hsum : mXY.sum (fun _ e => e) = m .X + m .Y := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have : (Finset.univ : Finset VarXY) = {.X, .Y} := rfl
      rw [this, Finset.sum_pair (by decide)]
      simp [mXY]
    rw [← hsum]
    exact Finset.le_sup (f := fun s : VarXY →₀ ℕ => s.sum (fun _ e => e)) hmem
  · rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro mXY hmXY
    have hne : (toPolyXY K P).coeff mXY ≠ 0 := MvPolynomial.mem_support_iff.mp hmXY
    obtain ⟨mBC, hmBC⟩ := MvPolynomial.support_nonempty.mpr hne
    let m : Var4 →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun | .X => mXY .X | .Y => mXY .Y | .b => mBC .b | .c => mBC .c)
    have hm : m ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, ← coeff_toPolyXY]
      exact MvPolynomial.mem_support_iff.mp hmBC
    have hsum : mXY.sum (fun _ e => e) = m .X + m .Y := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have : (Finset.univ : Finset VarXY) = {.X, .Y} := rfl
      rw [this, Finset.sum_pair (by decide)]
      simp [m]
    rw [hsum]
    exact Finset.le_sup (f := fun s : Var4 →₀ ℕ => s .X + s .Y) hm

theorem degBC_mul_of_ne_zero {P Q : MvPolynomial Var4 K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    degBC (P * Q) = degBC P + degBC Q := by
  rw [degBC_eq_totalDegree_toPolyBC, degBC_eq_totalDegree_toPolyBC, degBC_eq_totalDegree_toPolyBC,
    map_mul]
  exact MvPolynomial.totalDegree_mul_of_isDomain (by simpa using hP) (by simpa using hQ)

theorem degXY_mul_of_ne_zero {P Q : MvPolynomial Var4 K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    degXY (P * Q) = degXY P + degXY Q := by
  rw [degXY_eq_totalDegree_toPolyXY, degXY_eq_totalDegree_toPolyXY, degXY_eq_totalDegree_toPolyXY,
    map_mul]
  exact MvPolynomial.totalDegree_mul_of_isDomain (by simpa using hP) (by simpa using hQ)

/-- The finite-dimensional subspace `𝒱_{d,e} = {P ∈ K[X,Y,b,c] | degXY P ≤ d ∧ degBC P ≤ e}`. -/
noncomputable def bidegreeSpace (K : Type*) [Field K] (d e : ℕ) :
    Submodule K (MvPolynomial Var4 K) :=
  (Finsupp.supported K K {m : Var4 →₀ ℕ | m .X + m .Y ≤ d ∧ m .b + m .c ≤ e}).comap
    (MvPolynomial.basisMonomials Var4 K).repr.toLinearMap

lemma mem_bidegreeSpace_iff {d e : ℕ} {P : MvPolynomial Var4 K} :
    P ∈ bidegreeSpace K d e ↔ degXY P ≤ d ∧ degBC P ≤ e := by
  have hrepr : ∀ m, (MvPolynomial.basisMonomials Var4 K).repr P m = P.coeff m := fun _ => rfl
  simp only [bidegreeSpace, Submodule.mem_comap, Finsupp.mem_supported, degXY, degBC,
    Finset.sup_le_iff, Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq,
    LinearEquiv.coe_toLinearMap]
  have hsupp : ∀ m, m ∈ ((MvPolynomial.basisMonomials Var4 K).repr P).support ↔ m ∈ P.support := by
    intro m; simp [Finsupp.mem_support_iff, MvPolynomial.mem_support_iff, hrepr]
  simp_rw [hsupp]
  constructor
  · intro h
    exact ⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2⟩
  · intro ⟨h1, h2⟩ m hm
    exact ⟨h1 m hm, h2 m hm⟩

/-- The finite-dimensional subspace `K[b, c]_{≤ D}`. -/
noncomputable def paramSpace (K : Type*) [Field K] (D : ℕ) :
    Submodule K (MvPolynomial Var2 K) :=
  MvPolynomial.restrictTotalDegree Var2 K D

lemma mem_paramSpace_iff {D : ℕ} {f : MvPolynomial Var2 K} :
    f ∈ paramSpace K D ↔ f.totalDegree ≤ D := by
  simp [paramSpace, MvPolynomial.mem_restrictTotalDegree]

/-- Number of pairs `(i, j) ∈ ℕ²` with `i + j ≤ n` is `choose (n + 2) 2`. -/
lemma card_pair_sum_le (n : ℕ) :
    ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n)).card =
      (n + 2).choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hsplit :
        ((Finset.range (n + 2) ×ˢ Finset.range (n + 2)).filter (fun p => p.1 + p.2 ≤ n + 1)) =
        ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n)) ∪
        ((Finset.range (n + 2)).image (fun i => (i, n + 1 - i))) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hsum⟩
        by_cases hle : i + j ≤ n
        · left; refine ⟨⟨by omega, by omega⟩, hle⟩
        · right; refine ⟨i, by omega, rfl, by omega⟩
      · rintro (⟨⟨hi, hj⟩, hsum⟩ | ⟨a, ha, rfl, rfl⟩)
        · refine ⟨⟨by omega, by omega⟩, by omega⟩
        · refine ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint
        ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n))
        ((Finset.range (n + 2)).image (fun i => (i, n + 1 - i))) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨a, ha, rfl, rfl⟩
      omega
    have hinj : Set.InjOn (fun i => (i, n + 1 - i)) (Finset.range (n + 2)) := by
      intro a _ b _ h; exact congrArg Prod.fst h
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injOn hinj,
      Finset.card_range]
    have hch : (n + 1 + 2).choose 2 = (n + 2).choose 2 + (n + 2) := by
      rw [show n + 1 + 2 = n + 2 + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega

private lemma finrank_and_finite_supported {α : Type*} (s : Set α) [Fintype s] :
    Module.Finite K (Finsupp.supported K K s) ∧
      Module.finrank K (Finsupp.supported K K s) = Fintype.card s := by
  let b : Module.Basis s K (Finsupp.supported K K s) :=
    Finsupp.basisSingleOne.map (Finsupp.supportedEquivFinsupp s).symm
  exact ⟨Module.Finite.of_basis b, Module.finrank_eq_card_basis b⟩

lemma finite_and_finrank_paramSpace (K : Type*) [Field K] (D : ℕ) :
    Module.Finite K (paramSpace K D) ∧
      Module.finrank K (paramSpace K D) = (D + 2).choose 2 := by
  classical
  let idx := (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter (fun p => p.1 + p.2 ≤ D)
  let toExp : ℕ × ℕ → (Var2 →₀ ℕ) := fun p =>
    Finsupp.equivFunOnFinite.symm (fun | .b => p.1 | .c => p.2)
  let S : Set (Var2 →₀ ℕ) := {m : Var2 →₀ ℕ | m.sum (fun _ e => e) ≤ D}
  have hset : S = toExp '' (idx : Set (ℕ × ℕ)) := by
    ext m
    simp only [S, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, idx, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range]
    have hsum : m.sum (fun _ e => e) = m .b + m .c := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have : (Finset.univ : Finset Var2) = {.b, .c} := rfl
      rw [this, Finset.sum_pair (by decide)]
    rw [hsum]
    constructor
    · intro h
      refine ⟨(m .b, m .c), ⟨⟨by omega, by omega⟩, h⟩, ?_⟩
      ext v; cases v <;> simp [toExp]
    · rintro ⟨⟨a, b⟩, ⟨_, hab⟩, rfl⟩
      simpa [toExp] using hab
  have hinj : Function.Injective toExp := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h1 := congrArg (fun f : Var2 →₀ ℕ => f .b) h
    have h2 := congrArg (fun f : Var2 →₀ ℕ => f .c) h
    simp only [toExp, Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk] at h1 h2
    exact Prod.ext h1 h2
  have hfin : Finite S := by rw [hset]; exact (Finset.finite_toSet idx).image toExp
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = (D + 2).choose 2 := by
    rw [← Nat.card_eq_fintype_card, hset, Nat.card_image_of_injective hinj, Nat.card_coe_set_eq,
      Set.ncard_coe_finset, card_pair_sum_le]
  let eEquiv : paramSpace K D ≃ₗ[K] Finsupp.supported K K S :=
    (MvPolynomial.basisMonomials Var2 K).repr.submoduleMap (paramSpace K D) ≪≫ₗ
      LinearEquiv.ofEq _ _ (by
        ext f
        have hrepr : ∀ (p : MvPolynomial Var2 K) m,
            (MvPolynomial.basisMonomials Var2 K).repr p m = p.coeff m := fun _ _ => rfl
        simp only [Submodule.mem_map, mem_paramSpace_iff, Finsupp.mem_supported, S,
          MvPolynomial.totalDegree, Finset.sup_le_iff, Set.subset_def, Finset.mem_coe,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨p, hp, rfl⟩ m hm
          exact hp m (by
            simpa [Finsupp.mem_support_iff, MvPolynomial.mem_support_iff, hrepr] using hm)
        · intro hf
          refine ⟨(MvPolynomial.basisMonomials Var2 K).repr.symm f, ?_,
            LinearEquiv.apply_symm_apply _ f⟩
          intro m hm
          apply hf m
          have hne : ((MvPolynomial.basisMonomials Var2 K).repr.symm f).coeff m ≠ 0 :=
            MvPolynomial.mem_support_iff.mp hm
          rw [← hrepr, LinearEquiv.apply_symm_apply] at hne
          exact Finsupp.mem_support_iff.mpr hne)
  have ⟨h1, h2⟩ := finrank_and_finite_supported (K := K) S
  exact ⟨Module.Finite.equiv eEquiv.symm, (eEquiv.finrank_eq.trans h2).trans hcard⟩

lemma finite_and_finrank_bidegreeSpace (K : Type*) [Field K] (d e : ℕ) :
    Module.Finite K (bidegreeSpace K d e) ∧
      Module.finrank K (bidegreeSpace K d e) = (d + 2).choose 2 * (e + 2).choose 2 := by
  classical
  let idxXY := (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p => p.1 + p.2 ≤ d)
  let idxBC := (Finset.range (e + 1) ×ˢ Finset.range (e + 1)).filter (fun p => p.1 + p.2 ≤ e)
  let toExp : (ℕ × ℕ) × (ℕ × ℕ) → (Var4 →₀ ℕ) := fun p =>
    Finsupp.equivFunOnFinite.symm
      (fun | .X => p.1.1 | .Y => p.1.2 | .b => p.2.1 | .c => p.2.2)
  let S : Set (Var4 →₀ ℕ) := {m : Var4 →₀ ℕ | m .X + m .Y ≤ d ∧ m .b + m .c ≤ e}
  have hset : S = toExp '' ((idxXY ×ˢ idxBC : Finset _) : Set _) := by
    ext m
    simp only [S, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_product, idxXY,
      idxBC, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨((m .X, m .Y), (m .b, m .c)),
        ⟨⟨⟨Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) h1),
           Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) h1)⟩, h1⟩,
         ⟨⟨Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) h2),
           Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) h2)⟩, h2⟩⟩, ?_⟩
      ext v; cases v <;> simp [toExp]
    · rintro ⟨⟨⟨a, b⟩, ⟨c, d'⟩⟩, ⟨⟨_, h1⟩, ⟨_, h2⟩⟩, rfl⟩
      exact ⟨by simpa [toExp] using h1, by simpa [toExp] using h2⟩
  have hinj : Function.Injective toExp := by
    intro ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ h
    have hx := congrArg (fun f : Var4 →₀ ℕ => f .X) h
    have hy := congrArg (fun f : Var4 →₀ ℕ => f .Y) h
    have hb := congrArg (fun f : Var4 →₀ ℕ => f .b) h
    have hc := congrArg (fun f : Var4 →₀ ℕ => f .c) h
    simp only [toExp, Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk] at hx hy hb hc
    exact Prod.ext (Prod.ext hx hy) (Prod.ext hb hc)
  have hfin : Finite S := by rw [hset]; exact (Finset.finite_toSet _).image toExp
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = (d + 2).choose 2 * (e + 2).choose 2 := by
    rw [← Nat.card_eq_fintype_card, hset, Nat.card_image_of_injective hinj, Nat.card_coe_set_eq,
      Set.ncard_coe_finset, Finset.card_product, card_pair_sum_le, card_pair_sum_le]
  let eEquiv : bidegreeSpace K d e ≃ₗ[K] Finsupp.supported K K S :=
    (MvPolynomial.basisMonomials Var4 K).repr.submoduleMap (bidegreeSpace K d e) ≪≫ₗ
      LinearEquiv.ofEq _ _ (by
        ext f
        simp only [Submodule.mem_map, bidegreeSpace, Submodule.mem_comap,
          LinearEquiv.coe_toLinearMap]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact hp
        · intro hf
          exact ⟨(MvPolynomial.basisMonomials Var4 K).repr.symm f,
            by rwa [LinearEquiv.apply_symm_apply], LinearEquiv.apply_symm_apply _ f⟩)
  have ⟨h1, h2⟩ := finrank_and_finite_supported (K := K) S
  exact ⟨Module.Finite.equiv eEquiv.symm, (eEquiv.finrank_eq.trans h2).trans hcard⟩

/-- Specialization of `P ∈ K[X, Y, b, c]` at `(X, Y) = (u, v)`, in `K[b, c]`. -/
noncomputable def specXY (u v : K) : MvPolynomial Var4 K →ₐ[K] MvPolynomial Var2 K :=
  MvPolynomial.aeval (fun | .X => MvPolynomial.C u | .Y => MvPolynomial.C v
                          | .b => MvPolynomial.X .b | .c => MvPolynomial.X .c)

lemma totalDegree_specXY_le (u v : K) (P : MvPolynomial Var4 K) :
    (specXY u v P).totalDegree ≤ degBC P := by
  classical
  have hmon : ∀ s : Var4 →₀ ℕ, ∀ a : K,
      (specXY u v (MvPolynomial.monomial s a)).totalDegree ≤ s .b + s .c := by
    intro s a
    have hspec : specXY u v (MvPolynomial.monomial s a) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun | .b => s .b | .c => s .c))
          (a * u ^ (s .X) * v ^ (s .Y)) := by
      have huniv : (Finset.univ : Finset Var4) = {.X, .Y, .b, .c} := rfl
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul,
        map_prod, huniv]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.prod_insert,
        Finset.prod_singleton, reduceCtorEq, or_self, not_false_eq_true, map_pow, specXY,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [MvPolynomial.monomial_eq]
      have huniv2 : (Finset.univ : Finset Var2) = {.b, .c} := rfl
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), huniv2,
        Finset.prod_pair (by decide : (Var2.b : Var2) ≠ .c)]
      simp only [map_mul, map_pow]
      have hb' : (Finsupp.equivFunOnFinite.symm
          (fun | .b => s .b | .c => s .c) : Var2 →₀ ℕ) .b = s .b := rfl
      have hc' : (Finsupp.equivFunOnFinite.symm
          (fun | .b => s .b | .c => s .c) : Var2 →₀ ℕ) .c = s .c := rfl
      rw [hb', hc']
      ring
    rw [hspec]
    calc (MvPolynomial.monomial _ _).totalDegree
        ≤ (Finsupp.equivFunOnFinite.symm (fun | .b => s .b | .c => s .c) : Var2 →₀ ℕ).sum
            (fun _ e => e) := MvPolynomial.totalDegree_monomial_le _ _
      _ = s .b + s .c := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          have : (Finset.univ : Finset Var2) = {.b, .c} := rfl
          rw [this, Finset.sum_pair (by decide : (Var2.b : Var2) ≠ .c)]
          simp
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finset_sum_le _ _ _ (fun m hm => ?_)
  exact (hmon m (P.coeff m)).trans
    (Finset.le_sup (f := fun s : Var4 →₀ ℕ => s .b + s .c) hm)

end BidegreeSpaces

section Interpolation

variable {K : Type*} [Field K]

/-- Cleared `X`-series `X(s) = u + (u - c)^2 s ∈ K[b, c][[s]]`. -/
noncomputable def seriesX (u : K) : PowerSeries (MvPolynomial Var2 K) :=
  PowerSeries.C (MvPolynomial.C u) +
    PowerSeries.X * PowerSeries.C ((MvPolynomial.C u - MvPolynomial.X .c) ^ 2)

/-- Cleared `Y`-series `Y(s) = v - b s / (1 + (u - c) s) ∈ K[b, c][[s]]`. -/
noncomputable def seriesY (u v : K) : PowerSeries (MvPolynomial Var2 K) :=
  PowerSeries.mk fun r =>
    if r = 0 then MvPolynomial.C v
    else (-1 : MvPolynomial Var2 K) ^ r * MvPolynomial.X .b *
      (MvPolynomial.C u - MvPolynomial.X .c) ^ (r - 1)

/-- Cleared substitution algebra hom `K[X, Y, b, c] → K[b, c][[s]]` at `(u, v)`. -/
noncomputable def clearedSeries (u v : K) :
    MvPolynomial Var4 K →ₐ[K] PowerSeries (MvPolynomial Var2 K) :=
  MvPolynomial.aeval fun
    | .X => seriesX u
    | .Y => seriesY u v
    | .b => PowerSeries.C (MvPolynomial.X .b)
    | .c => PowerSeries.C (MvPolynomial.X .c)

/-- The `j`-th cleared Taylor coefficient `L_{u,v,j}(P) ∈ K[b, c]`. -/
noncomputable def clearedCoeff (u v : K) (j : ℕ) :
    MvPolynomial Var4 K →ₗ[K] MvPolynomial Var2 K :=
  { toFun := fun P => PowerSeries.coeff j (clearedSeries u v P)
    map_add' := fun P Q => by simp
    map_smul' := fun r P => by
      change PowerSeries.coeff j (clearedSeries u v (r • P)) =
        r • PowerSeries.coeff j (clearedSeries u v P)
      rw [map_smul, Algebra.smul_def, Algebra.smul_def]
      have halg : algebraMap K (PowerSeries (MvPolynomial Var2 K)) r =
          PowerSeries.C (MvPolynomial.C r) := by
        rw [PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
      rw [halg, PowerSeries.coeff_C_mul]
      rfl }

private lemma coeff_series_mul_deg_le {f g : PowerSeries (MvPolynomial Var2 K)} {d₁ d₂ : ℕ}
    (hf : ∀ r, (PowerSeries.coeff r f).totalDegree ≤ d₁ + 2 * r)
    (hg : ∀ r, (PowerSeries.coeff r g).totalDegree ≤ d₂ + 2 * r) :
    ∀ r, (PowerSeries.coeff r (f * g)).totalDegree ≤ (d₁ + d₂) + 2 * r := by
  intro r
  rw [PowerSeries.coeff_mul]
  refine totalDegree_finset_sum_le _ _ _ (fun p hp => ?_)
  have hp_sum : p.1 + p.2 = r := Finset.mem_antidiagonal.mp hp
  calc (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g).totalDegree
      ≤ (PowerSeries.coeff p.1 f).totalDegree + (PowerSeries.coeff p.2 g).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ (d₁ + 2 * p.1) + (d₂ + 2 * p.2) := add_le_add (hf p.1) (hg p.2)
    _ = (d₁ + d₂) + 2 * r := by omega

private lemma coeff_series_pow_deg_le {f : PowerSeries (MvPolynomial Var2 K)}
    (hf : ∀ r, (PowerSeries.coeff r f).totalDegree ≤ 2 * r) (n : ℕ) :
    ∀ r, (PowerSeries.coeff r (f ^ n)).totalDegree ≤ 2 * r := by
  induction n with
  | zero =>
    intro r
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ]
    have := coeff_series_mul_deg_le (d₁ := 0) (d₂ := 0)
      (by simpa using ih) (by simpa using hf)
    simpa using this

private lemma coeff_seriesX_deg_le (u : K) (r : ℕ) :
    (PowerSeries.coeff r (seriesX u)).totalDegree ≤ 2 * r := by
  simp only [seriesX, map_add, PowerSeries.coeff_C]
  rcases r with _ | r
  · rw [PowerSeries.coeff_zero_X_mul]; simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
    rcases r with _ | r
    · simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
      have h1 : (MvPolynomial.C u - MvPolynomial.X (.c : Var2)).totalDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
        rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]
      calc ((MvPolynomial.C u - MvPolynomial.X (.c : Var2)) ^ 2).totalDegree
          ≤ 2 * (MvPolynomial.C u - MvPolynomial.X (.c : Var2)).totalDegree :=
            MvPolynomial.totalDegree_pow _ 2
        _ ≤ 2 * 1 := by omega
    · simp

private lemma coeff_seriesY_deg_le (u v : K) (r : ℕ) :
    (PowerSeries.coeff r (seriesY u v)).totalDegree ≤ 2 * r := by
  simp only [seriesY, PowerSeries.coeff_mk]
  rcases r with _ | r
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : (MvPolynomial.C u - MvPolynomial.X (.c : Var2)).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]
    have hsign : ((-1 : MvPolynomial Var2 K) ^ (r + 1)).totalDegree ≤ 0 := by
      have : (-1 : MvPolynomial Var2 K) ^ (r + 1) = MvPolynomial.C ((-1 : K) ^ (r + 1)) := by
        simp [map_pow]
      rw [this, MvPolynomial.totalDegree_C]
    have hXb : (MvPolynomial.X (.b : Var2) : MvPolynomial Var2 K).totalDegree = 1 :=
      MvPolynomial.totalDegree_X _
    have hpow_le : r * (MvPolynomial.C u - MvPolynomial.X (.c : Var2)).totalDegree ≤ r := by
      have := Nat.mul_le_mul_left r h1
      simpa using this
    have hstep1 : ((-1 : MvPolynomial Var2 K) ^ (r + 1) * (MvPolynomial.X (.b : Var2)) *
            (MvPolynomial.C u - MvPolynomial.X (.c : Var2)) ^ r).totalDegree ≤
          (((-1 : MvPolynomial Var2 K) ^ (r + 1)).totalDegree +
            (MvPolynomial.X (.b : Var2) : MvPolynomial Var2 K).totalDegree) +
            r * (MvPolynomial.C u - MvPolynomial.X (.c : Var2)).totalDegree :=
      (MvPolynomial.totalDegree_mul _ _).trans
        (add_le_add (MvPolynomial.totalDegree_mul _ _) (MvPolynomial.totalDegree_pow _ r))
    omega

theorem totalDegree_clearedCoeff_le (u v : K) (j : ℕ) {d e : ℕ} {P : MvPolynomial Var4 K}
    (hP : P ∈ bidegreeSpace K d e) :
    (clearedCoeff u v j P).totalDegree ≤ e + 2 * j := by
  classical
  have hdegBC : degBC P ≤ e := (mem_bidegreeSpace_iff.mp hP).2
  have hmon : ∀ m : Var4 →₀ ℕ, ∀ a : K,
      (clearedCoeff u v j (MvPolynomial.monomial m a)).totalDegree ≤ m .b + m .c + 2 * j := by
    intro m a
    change (PowerSeries.coeff j (clearedSeries u v (MvPolynomial.monomial m a))).totalDegree ≤ _
    have huniv : (Finset.univ : Finset Var4) = {.X, .Y, .b, .c} := rfl
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul,
      map_prod, huniv]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.prod_insert,
      Finset.prod_singleton, reduceCtorEq, or_self, not_false_eq_true, map_pow, clearedSeries,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    have halg_a : algebraMap K (PowerSeries (MvPolynomial Var2 K)) a =
        PowerSeries.C (MvPolynomial.C a) := by
      rw [PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
    rw [halg_a]
    have hbc_poly : (PowerSeries.C (MvPolynomial.C a) *
        (seriesX u ^ m .X * (seriesY u v ^ m .Y *
          (PowerSeries.C (MvPolynomial.X (.b : Var2)) ^ m .b *
            PowerSeries.C (MvPolynomial.X (.c : Var2)) ^ m .c)))) =
        PowerSeries.C (MvPolynomial.C a * (MvPolynomial.X (.b : Var2)) ^ m .b *
            (MvPolynomial.X (.c : Var2)) ^ m .c) *
          (seriesX u ^ m .X * seriesY u v ^ m .Y) := by
      rw [map_mul, map_mul, map_pow, map_pow]
      ring
    rw [hbc_poly]
    have hCdeg : ∀ r, (PowerSeries.coeff r
        (PowerSeries.C (MvPolynomial.C a * (MvPolynomial.X (.b : Var2)) ^ m .b *
          (MvPolynomial.X (.c : Var2)) ^ m .c))).totalDegree ≤ (m .b + m .c) + 2 * r := by
      intro r
      rw [PowerSeries.coeff_C]
      split_ifs
      · have hdeg1 : (MvPolynomial.C a * (MvPolynomial.X (.b : Var2)) ^ m .b *
            (MvPolynomial.X (.c : Var2)) ^ m .c).totalDegree ≤
            ((MvPolynomial.C a : MvPolynomial Var2 K).totalDegree +
              ((MvPolynomial.X (.b : Var2) : MvPolynomial Var2 K) ^ m .b).totalDegree) +
              m .c * (MvPolynomial.X (.c : Var2) : MvPolynomial Var2 K).totalDegree :=
          (MvPolynomial.totalDegree_mul _ _).trans
            (add_le_add (MvPolynomial.totalDegree_mul _ _) (MvPolynomial.totalDegree_pow _ _))
        have hb : ((MvPolynomial.X (.b : Var2) : MvPolynomial Var2 K) ^ m .b).totalDegree ≤
            m .b := by
          have := MvPolynomial.totalDegree_pow
            (MvPolynomial.X (.b : Var2) : MvPolynomial Var2 K) (m .b)
          rw [MvPolynomial.totalDegree_X, mul_one] at this
          exact this
        have hc : (MvPolynomial.X (.c : Var2) : MvPolynomial Var2 K).totalDegree = 1 :=
          MvPolynomial.totalDegree_X _
        have hCa : (MvPolynomial.C a : MvPolynomial Var2 K).totalDegree = 0 :=
          MvPolynomial.totalDegree_C a
        rw [hCa, hc, mul_one] at hdeg1
        omega
      · simp
    have hXYdeg : ∀ r, (PowerSeries.coeff r (seriesX u ^ m .X * seriesY u v ^ m .Y)).totalDegree ≤
        0 + 2 * r := by
      have := coeff_series_mul_deg_le (d₁ := 0) (d₂ := 0)
        (by simpa using coeff_series_pow_deg_le (coeff_seriesX_deg_le u) (m .X))
        (by simpa using coeff_series_pow_deg_le (coeff_seriesY_deg_le u v) (m .Y))
      simpa using this
    have := coeff_series_mul_deg_le hCdeg hXYdeg j
    simpa using this
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finset_sum_le _ _ _ (fun m hm => ?_)
  have hm_le : m .b + m .c ≤ e :=
    (Finset.le_sup (f := fun s : Var4 →₀ ℕ => s .b + s .c) hm).trans hdegBC
  exact (hmon m (P.coeff m)).trans (by omega)

/-- Cleared univariate polynomial `(X - c₀)^d * P(X, a₀ + b₀/(X - c₀), b₀, c₀) ∈ K[X]` for
`P` with `degXY P ≤ d`. -/
noncomputable def graphPoly (P : MvPolynomial Var4 K) (d : ℕ) (a₀ b₀ c₀ : K) : Polynomial K :=
  ∑ m ∈ P.support,
    Polynomial.C (P.coeff m * b₀ ^ (m .b) * c₀ ^ (m .c)) *
      Polynomial.X ^ (m .X) *
      (Polynomial.C a₀ * (Polynomial.X - Polynomial.C c₀) + Polynomial.C b₀) ^ (m .Y) *
      (Polynomial.X - Polynomial.C c₀) ^ (d - m .Y)

lemma natDegree_graphPoly_le {P : MvPolynomial Var4 K} {d : ℕ} (hP : degXY P ≤ d) (a₀ b₀ c₀ : K) :
    (graphPoly P d a₀ b₀ c₀).natDegree ≤ 2 * d := by
  classical
  rw [graphPoly]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  have hmXY : m .X + m .Y ≤ d :=
    (Finset.le_sup (f := fun s : Var4 →₀ ℕ => s .X + s .Y) hm).trans hP
  have hlin : (Polynomial.C a₀ * (Polynomial.X - Polynomial.C c₀) +
      Polynomial.C b₀).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp
  have h1 : (Polynomial.C (P.coeff m * b₀ ^ m .b * c₀ ^ m .c) *
      Polynomial.X ^ m .X).natDegree ≤ m .X := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    simp
  have h2 : ((Polynomial.C a₀ * (Polynomial.X - Polynomial.C c₀) +
      Polynomial.C b₀) ^ m .Y).natDegree ≤ m .Y :=
    (Polynomial.natDegree_pow_le).trans (by
      have := Nat.mul_le_mul_left (m .Y) hlin; simpa using this)
  have h3 : ((Polynomial.X - Polynomial.C c₀) ^ (d - m .Y)).natDegree ≤ d - m .Y :=
    (Polynomial.natDegree_pow_le).trans (by simp)
  have h4 : (Polynomial.C (P.coeff m * b₀ ^ m .b * c₀ ^ m .c) * Polynomial.X ^ m .X *
          (Polynomial.C a₀ * (Polynomial.X - Polynomial.C c₀) + Polynomial.C b₀) ^ m .Y *
          (Polynomial.X - Polynomial.C c₀) ^ (d - m .Y)).natDegree ≤
      (m .X + m .Y) + (d - m .Y) := by
    have ha := Polynomial.natDegree_mul_le
      (p := Polynomial.C (P.coeff m * b₀ ^ m .b * c₀ ^ m .c) * Polynomial.X ^ m .X *
        (Polynomial.C a₀ * (Polynomial.X - Polynomial.C c₀) + Polynomial.C b₀) ^ m .Y)
      (q := (Polynomial.X - Polynomial.C c₀) ^ (d - m .Y))
    have hb := Polynomial.natDegree_mul_le
      (p := Polynomial.C (P.coeff m * b₀ ^ m .b * c₀ ^ m .c) * Polynomial.X ^ m .X)
      (q := (Polynomial.C a₀ * (Polynomial.X - Polynomial.C c₀) + Polynomial.C b₀) ^ m .Y)
    omega
  omega

/-- If `graphPoly H dH a₀ b₀ c₀ = 0`, then at any match `(u, v)` with `u ≠ c₀` and
`(v - a₀) * (u - c₀) = b₀`, the specialization `specXY u v H` vanishes at `(b₀, c₀)`. -/
lemma eval_specXY_eq_zero_of_graphPoly_eq_zero {H : MvPolynomial Var4 K} {dH : ℕ}
    (hH : degXY H ≤ dH) {a₀ b₀ c₀ u v : K}
    (hgraph : graphPoly H dH a₀ b₀ c₀ = 0)
    (huc : u ≠ c₀) (hmatch : (v - a₀) * (u - c₀) = b₀) :
    MvPolynomial.eval (fun | .b => b₀ | .c => c₀) (specXY u v H) = 0 := by
  classical
  have heval0 : (graphPoly H dH a₀ b₀ c₀).eval u = 0 := by rw [hgraph, Polynomial.eval_zero]
  have hrel : a₀ * (u - c₀) + b₀ = v * (u - c₀) := by linear_combination -hmatch
  have hsum : (graphPoly H dH a₀ b₀ c₀).eval u =
      (u - c₀) ^ dH * MvPolynomial.eval (fun | .b => b₀ | .c => c₀) (specXY u v H) := by
    rw [graphPoly]
    change Polynomial.evalRingHom u (∑ m ∈ H.support, _) = _
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hmY : m .Y ≤ dH := by
      have := (Finset.le_sup (f := fun s : Var4 →₀ ℕ => s .X + s .Y) hm).trans hH
      omega
    have hspec : MvPolynomial.eval (fun | .b => b₀ | .c => c₀)
        (specXY u v (MvPolynomial.monomial m (H.coeff m))) =
        H.coeff m * u ^ m .X * v ^ m .Y * b₀ ^ m .b * c₀ ^ m .c := by
      have huniv : (Finset.univ : Finset Var4) = {.X, .Y, .b, .c} := rfl
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul,
        map_mul, map_prod, map_prod, huniv]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.prod_insert,
        Finset.prod_singleton, reduceCtorEq, or_self, not_false_eq_true, map_pow, specXY,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    rw [hspec]
    change Polynomial.eval u _ = _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_sub, hrel, mul_pow]
    have hpow : (u - c₀) ^ m .Y * (u - c₀) ^ (dH - m .Y) = (u - c₀) ^ dH := by
      rw [← pow_add, Nat.add_sub_of_le hmY]
    calc H.coeff m * b₀ ^ m .b * c₀ ^ m .c * u ^ m .X *
            (v ^ m .Y * (u - c₀) ^ m .Y) * (u - c₀) ^ (dH - m .Y)
        = ((u - c₀) ^ m .Y * (u - c₀) ^ (dH - m .Y)) *
            (H.coeff m * u ^ m .X * v ^ m .Y * b₀ ^ m .b * c₀ ^ m .c) := by ring
      _ = (u - c₀) ^ dH *
            (H.coeff m * u ^ m .X * v ^ m .Y * b₀ ^ m .b * c₀ ^ m .c) := by
          rw [hpow]
  rw [hsum] at heval0
  exact (mul_eq_zero.mp heval0).resolve_left (pow_ne_zero dH (sub_ne_zero.mpr huc))

/-- Bridge from cleared Taylor coefficients to root multiplicity in `graphPoly`: if
`eval (b₀, c₀) (clearedCoeff u v j P) = 0` for all `j < m`, then
`(X - C u)^m ∣ graphPoly P d a₀ b₀ c₀`. -/
lemma X_sub_C_pow_dvd_graphPoly {P : MvPolynomial Var4 K} {d m : ℕ} (hP : degXY P ≤ d)
    {a₀ b₀ c₀ u v : K} (huc : u ≠ c₀) (hmatch : (v - a₀) * (u - c₀) = b₀)
    (hvan : ∀ j < m, MvPolynomial.eval (fun | .b => b₀ | .c => c₀) (clearedCoeff u v j P) = 0) :
    (Polynomial.X - Polynomial.C u) ^ m ∣ graphPoly P d a₀ b₀ c₀ := by
  classical
  let ev : MvPolynomial Var2 K →+* K := MvPolynomial.eval (fun | .b => b₀ | .c => c₀)
  let evPS : PowerSeries (MvPolynomial Var2 K) →+* PowerSeries K := PowerSeries.map ev
  let xS : PowerSeries K := PowerSeries.C u + PowerSeries.C ((u - c₀) ^ 2) * PowerSeries.X
  let yS : PowerSeries K := evPS (seriesY u v)
  have hxS_eq : evPS (seriesX u) = xS := by
    ext r
    simp only [evPS, PowerSeries.coeff_map, seriesX, xS, map_add, PowerSeries.coeff_C,
      PowerSeries.coeff_C_mul]
    rcases r with _ | r
    · rw [PowerSeries.coeff_zero_X_mul]; simp [ev, PowerSeries.coeff_X]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
      rcases r with _ | r
      · simp [ev, map_pow, map_sub, PowerSeries.coeff_X]
      · simp [PowerSeries.coeff_X]
  have hxy_rel : (xS - PowerSeries.C c₀) * yS =
      PowerSeries.C a₀ * (xS - PowerSeries.C c₀) + PowerSeries.C b₀ := by
    have hfactor : xS - PowerSeries.C c₀ =
        PowerSeries.C (u - c₀) * (1 + PowerSeries.C (u - c₀) * PowerSeries.X) := by
      have hsubC : PowerSeries.C u - PowerSeries.C c₀ = PowerSeries.C (u - c₀) :=
        (map_sub _ _ _).symm
      have hsqC : PowerSeries.C ((u - c₀) ^ 2) =
          PowerSeries.C (u - c₀) * PowerSeries.C (u - c₀) := by
        rw [sq, map_mul]
      calc xS - PowerSeries.C c₀
          = (PowerSeries.C u - PowerSeries.C c₀) +
              PowerSeries.C ((u - c₀) ^ 2) * PowerSeries.X := by
              simp only [xS]; ring
        _ = PowerSeries.C (u - c₀) +
              PowerSeries.C (u - c₀) * PowerSeries.C (u - c₀) * PowerSeries.X := by
              rw [hsubC, hsqC]
        _ = PowerSeries.C (u - c₀) * (1 + PowerSeries.C (u - c₀) * PowerSeries.X) := by ring
    have hstep : (1 + PowerSeries.C (u - c₀) * PowerSeries.X) * (yS - PowerSeries.C v) =
        PowerSeries.C (-b₀) * PowerSeries.X := by
      ext r
      rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
      rcases r with _ | r
      · rw [PowerSeries.coeff_zero_X_mul]
        rw [map_sub, PowerSeries.coeff_map, PowerSeries.coeff_C, PowerSeries.coeff_X]
        simp [seriesY, ev]
      · rw [PowerSeries.coeff_succ_X_mul]
        rcases r with _ | r
        · simp only [yS, evPS, seriesY, ev, map_sub, PowerSeries.coeff_map, PowerSeries.coeff_mk,
            Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_C, sub_zero, map_mul, map_pow,
            map_neg, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C, Nat.sub_self, pow_zero,
            mul_one, sub_self, mul_zero, add_zero, PowerSeries.coeff_X]
          ring
        · simp only [Nat.succ_ne_zero, ↓reduceIte, map_sub, PowerSeries.coeff_C,
            PowerSeries.coeff_map, seriesY, PowerSeries.coeff_mk, sub_zero, ev, map_mul, map_pow,
            map_neg, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Nat.add_sub_cancel, yS, evPS, PowerSeries.coeff_X, Nat.add_eq_right, mul_zero]
          ring
    have hlin_c : PowerSeries.C (u - c₀) * (PowerSeries.C (-b₀) * PowerSeries.X) +
        (xS - PowerSeries.C c₀) * PowerSeries.C v =
        PowerSeries.C a₀ * (xS - PowerSeries.C c₀) + PowerSeries.C b₀ := by
      have h1 : PowerSeries.C (u - c₀) * PowerSeries.C (-b₀) =
          PowerSeries.C ((u - c₀) * (-b₀)) := (map_mul _ _ _).symm
      have h2 : PowerSeries.C (u - c₀) * PowerSeries.C (v - a₀) = PowerSeries.C b₀ := by
        rw [← map_mul]; congr 1; linear_combination hmatch
      have h3 : PowerSeries.C ((u - c₀) ^ 2) * PowerSeries.C (v - a₀) =
          PowerSeries.C ((u - c₀) * b₀) := by
        rw [← map_mul]; congr 1; linear_combination (u - c₀) * hmatch
      have hsub1 : xS - PowerSeries.C c₀ =
          PowerSeries.C (u - c₀) + PowerSeries.C ((u - c₀) ^ 2) * PowerSeries.X := by
        simp only [xS, map_sub]; ring
      rw [hsub1]
      have hsubv : PowerSeries.C v - PowerSeries.C a₀ = PowerSeries.C (v - a₀) :=
        (map_sub _ _ _).symm
      have hdiff : (PowerSeries.C (u - c₀) * (PowerSeries.C (-b₀) * PowerSeries.X) +
          (PowerSeries.C (u - c₀) + PowerSeries.C ((u - c₀) ^ 2) * PowerSeries.X) *
            PowerSeries.C v) -
          (PowerSeries.C a₀ *
              (PowerSeries.C (u - c₀) + PowerSeries.C ((u - c₀) ^ 2) * PowerSeries.X) +
            PowerSeries.C b₀) =
          (PowerSeries.C (u - c₀) * PowerSeries.C (-b₀) +
            PowerSeries.C ((u - c₀) ^ 2) * (PowerSeries.C v - PowerSeries.C a₀)) * PowerSeries.X +
          (PowerSeries.C (u - c₀) * (PowerSeries.C v - PowerSeries.C a₀) - PowerSeries.C b₀) := by
        ring
      rw [← sub_eq_zero, hdiff, hsubv, h1, h2, h3, sub_self, add_zero, ← map_add]
      have hzero : (u - c₀) * -b₀ + (u - c₀) * b₀ = 0 := by ring
      rw [hzero, map_zero, zero_mul]
    calc (xS - PowerSeries.C c₀) * yS
        = (xS - PowerSeries.C c₀) * (yS - PowerSeries.C v) +
            (xS - PowerSeries.C c₀) * PowerSeries.C v := by ring
      _ = PowerSeries.C (u - c₀) * ((1 + PowerSeries.C (u - c₀) * PowerSeries.X) *
            (yS - PowerSeries.C v)) + (xS - PowerSeries.C c₀) * PowerSeries.C v := by
          rw [hfactor]; ring
      _ = PowerSeries.C (u - c₀) * (PowerSeries.C (-b₀) * PowerSeries.X) +
            (xS - PowerSeries.C c₀) * PowerSeries.C v := by rw [hstep]
      _ = PowerSeries.C a₀ * (xS - PowerSeries.C c₀) + PowerSeries.C b₀ := hlin_c
  let q : Polynomial K := graphPoly P d a₀ b₀ c₀
  have hcomp_eq : ((q.comp (Polynomial.C u + Polynomial.C ((u - c₀) ^ 2) * Polynomial.X) :
        Polynomial K) : PowerSeries K) =
      (xS - PowerSeries.C c₀) ^ d * evPS (clearedSeries u v P) := by
    let lin : Polynomial K := Polynomial.C u + Polynomial.C ((u - c₀) ^ 2) * Polynomial.X
    have haeval : ∀ f : Polynomial K, ((f.comp lin : Polynomial K) : PowerSeries K) =
        Polynomial.aeval xS f := by
      intro f
      induction f using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [Polynomial.add_comp, Polynomial.coe_add, map_add, hp₁, hp₂]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coe_mul, Polynomial.coe_C,
          Polynomial.coe_pow, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          PowerSeries.algebraMap_eq]
        congr 2
        simp [lin, xS]
    change ((q.comp lin : Polynomial K) : PowerSeries K) = _
    rw [haeval q]
    simp only [q, graphPoly, map_sum]
    conv_rhs => rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hsY : s .Y ≤ d := by
      have := (Finset.le_sup (f := fun t : Var4 →₀ ℕ => t .X + t .Y) hs).trans hP
      omega
    have hmon_ev : evPS (clearedSeries u v (MvPolynomial.monomial s (P.coeff s))) =
        PowerSeries.C (P.coeff s * b₀ ^ s .b * c₀ ^ s .c) *
          xS ^ s .X * yS ^ s .Y := by
      have huniv : (Finset.univ : Finset Var4) = {.X, .Y, .b, .c} := rfl
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul,
        map_mul, map_prod, map_prod, huniv]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.prod_insert,
        Finset.prod_singleton, reduceCtorEq, or_self, not_false_eq_true, map_pow, clearedSeries,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, hxS_eq, yS]
      have hCa : evPS (algebraMap K (PowerSeries (MvPolynomial Var2 K)) (P.coeff s)) =
          PowerSeries.C (P.coeff s) := by
        rw [PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
        ext r; simp [evPS, ev, PowerSeries.coeff_C]
      have hCb : evPS (PowerSeries.C (MvPolynomial.X (.b : Var2))) = PowerSeries.C b₀ := by
        ext r; simp [evPS, ev, PowerSeries.coeff_C]
      have hCc : evPS (PowerSeries.C (MvPolynomial.X (.c : Var2))) = PowerSeries.C c₀ := by
        ext r; simp [evPS, ev, PowerSeries.coeff_C]
      rw [hCa, hCb, hCc, map_mul, map_mul, map_pow, map_pow]
      ring
    rw [hmon_ev]
    simp only [map_mul, map_pow, map_add, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
      PowerSeries.algebraMap_eq]
    have hpow : (xS - PowerSeries.C c₀) ^ d =
        (xS - PowerSeries.C c₀) ^ s .Y * (xS - PowerSeries.C c₀) ^ (d - s .Y) := by
      rw [← pow_add, Nat.add_sub_of_le hsY]
    rw [hpow, ← hxy_rel, mul_pow]
    ring
  have hvan_ev : ∀ j < m, PowerSeries.coeff j (evPS (clearedSeries u v P)) = 0 := by
    intro j hj
    rw [PowerSeries.coeff_map]
    exact hvan j hj
  have hvan_comp : ∀ j < m,
      (q.comp (Polynomial.C u + Polynomial.C ((u - c₀) ^ 2) * Polynomial.X)).coeff j = 0 := by
    intro j hj
    rw [← Polynomial.coeff_coe, hcomp_eq, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero (fun p hp => ?_)
    have hp_le : p.2 < m := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [hvan_ev p.2 hp_le, mul_zero]
  have hXdiv : Polynomial.X ^ m ∣
      q.comp (Polynomial.C u + Polynomial.C ((u - c₀) ^ 2) * Polynomial.X) := by
    rw [Polynomial.X_pow_dvd_iff]
    exact hvan_comp
  rcases hXdiv with ⟨R, hR⟩
  have hsq_ne : (u - c₀) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr huc)
  let invLin : Polynomial K := Polynomial.C (((u - c₀) ^ 2)⁻¹) * (Polynomial.X - Polynomial.C u)
  have hcomp_back := congrArg (fun f : Polynomial K => f.comp invLin) hR
  have hlin_id : (Polynomial.C u + Polynomial.C ((u - c₀) ^ 2) * Polynomial.X).comp invLin =
      Polynomial.X := by
    simp only [invLin, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hsq_ne, map_one, one_mul]
    ring
  rw [Polynomial.comp_assoc, hlin_id, Polynomial.comp_X, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.X_comp] at hcomp_back
  refine ⟨Polynomial.C ((((u - c₀) ^ 2)⁻¹) ^ m) * R.comp invLin, ?_⟩
  change q = _
  rw [hcomp_back]
  simp only [invLin, mul_pow, map_pow]
  ring

open Classical in
/-- If a univariate polynomial `q` of degree `≤ 2d` is divisible by `(X - C u)^m` for every
match `(u, v)` of `(a₀, b₀, c₀)` in `Pset'`, and there are `k'` matches with `2d < k' * m`,
then `q = 0`. -/
lemma graphPoly_eq_zero_of_matches {P : MvPolynomial Var4 K} {d m : ℕ} (hP : degXY P ≤ d)
    {a₀ b₀ c₀ : K} {Pset' : Finset (K × K)}
    (hcard : 2 * d < (Pset'.filter (fun uv : K × K =>
      uv.1 ≠ c₀ ∧ (uv.2 - a₀) * (uv.1 - c₀) = b₀)).card * m)
    (hvan : ∀ uv ∈ Pset', uv.1 ≠ c₀ → (uv.2 - a₀) * (uv.1 - c₀) = b₀ →
      ∀ j < m, MvPolynomial.eval (fun | .b => b₀ | .c => c₀) (clearedCoeff uv.1 uv.2 j P) = 0) :
    graphPoly P d a₀ b₀ c₀ = 0 := by
  classical
  set M := Pset'.filter (fun uv : K × K => uv.1 ≠ c₀ ∧ (uv.2 - a₀) * (uv.1 - c₀) = b₀)
  let U : Finset K := M.image Prod.fst
  have hfst_inj : Set.InjOn Prod.fst (M : Set (K × K)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    have huc : p₁.1 - c₀ ≠ 0 := sub_ne_zero.mpr h1.1
    have hv : p₁.2 = p₂.2 := by
      have hmul : (p₁.2 - a₀) * (p₁.1 - c₀) = (p₂.2 - a₀) * (p₁.1 - c₀) := by
        rw [h1.2, ← h2.2, heq]
      have hsub := mul_right_cancel₀ huc hmul
      linear_combination hsub
    exact Prod.ext heq hv
  have hUcard : U.card = M.card := Finset.card_image_of_injOn hfst_inj
  have hdvd_each : ∀ u ∈ U, (Polynomial.X - Polynomial.C u) ^ m ∣ graphPoly P d a₀ b₀ c₀ := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨⟨u', v'⟩, hpM, rfl⟩
    have hp := Finset.mem_filter.mp hpM
    exact X_sub_C_pow_dvd_graphPoly hP hp.2.1 hp.2.2 (hvan (u', v') hp.1 hp.2.1 hp.2.2)
  have hprod_dvd : (∏ u ∈ U, (Polynomial.X - Polynomial.C u) ^ m) ∣ graphPoly P d a₀ b₀ c₀ := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd_each
    intro u _ w _ huw
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr huw))).pow
  by_contra hqne
  have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hqne
  have hprod_deg : (∏ u ∈ U, (Polynomial.X - Polynomial.C u) ^ m).natDegree = U.card * m := by
    rw [Polynomial.natDegree_prod U _ (fun u _ => pow_ne_zero m (Polynomial.X_sub_C_ne_zero u))]
    have hterm : ∀ u ∈ U, ((Polynomial.X - Polynomial.C u) ^ m).natDegree = m := by
      intro u _
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hqdeg := natDegree_graphPoly_le hP a₀ b₀ c₀
  rw [hUcard] at hprod_deg
  omega

open Classical in
/-- **Interpolation Lemma, Part 1** (`lem:interp` (1)):
if `M * m * choose (e + 2m) 2 < choose (d + 2) 2 * choose (e + 2) 2` and `2d < km`,
there exists a nonzero `P ∈ bidegreeSpace K d e` whose lifted graph polynomial vanishes
on every `k`-rich affine Möbius map `(a₀, b₀, c₀)`. -/
theorem exists_interp_poly (Pset : Finset (K × K)) {d e m k : ℕ}
    (hdim : Pset.card * m * (e + 2 * m).choose 2 < (d + 2).choose 2 * (e + 2).choose 2)
    (hdeg : 2 * d < k * m) :
    ∃ P ∈ bidegreeSpace K d e, P ≠ 0 ∧
      ∀ a₀ b₀ c₀ : K,
        k ≤ (Pset.filter (fun uv : K × K =>
          uv.1 ≠ c₀ ∧ (uv.2 - a₀) * (uv.1 - c₀) = b₀)).card →
        graphPoly P d a₀ b₀ c₀ = 0 := by
  classical
  let _ := (finite_and_finrank_bidegreeSpace K d e).1
  let _ := (finite_and_finrank_paramSpace K (e + 2 * (m - 1))).1
  let L : bidegreeSpace K d e →ₗ[K] (Pset × Fin m → paramSpace K (e + 2 * (m - 1))) :=
    LinearMap.pi fun idx =>
      { toFun := fun P => ⟨clearedCoeff idx.1.val.1 idx.1.val.2 idx.2.val P.val, by
          rw [mem_paramSpace_iff]
          exact (totalDegree_clearedCoeff_le _ _ _ P.property).trans (by omega)⟩
        map_add' := fun P Q => by ext; simp
        map_smul' := fun r P => by ext; simp }
  have hfin_dom : Module.finrank K (bidegreeSpace K d e) =
      (d + 2).choose 2 * (e + 2).choose 2 := (finite_and_finrank_bidegreeSpace K d e).2
  have hfin_cod : Module.finrank K (Pset × Fin m → paramSpace K (e + 2 * (m - 1))) ≤
      Pset.card * m * (e + 2 * m).choose 2 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_fin, smul_eq_mul,
      (finite_and_finrank_paramSpace K (e + 2 * (m - 1))).2]
    rcases m with _ | m'
    · simp
    · have : e + 2 * (m' + 1 - 1) + 2 = e + 2 * (m' + 1) := by omega
      rw [this]
  have hker_pos : 0 < Module.finrank K (LinearMap.ker L) := by
    have hrn := Submodule.finrank_quotient_add_finrank (LinearMap.ker L)
    rw [L.quotKerEquivRange.finrank_eq] at hrn
    have hran : Module.finrank K (LinearMap.range L) ≤
        Module.finrank K (Pset × Fin m → paramSpace K (e + 2 * (m - 1))) :=
      Submodule.finrank_le _
    omega
  obtain ⟨⟨P, hPmem⟩, hPker, hPne⟩ : ∃ x : bidegreeSpace K d e, x ∈ LinearMap.ker L ∧ x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : LinearMap.ker L = ⊥ := (Submodule.eq_bot_iff _).mpr hall
    rw [hbot, finrank_bot] at hker_pos
    omega
  refine ⟨P, hPmem, fun h0 => hPne (Subtype.ext h0), ?_⟩
  intro a₀ b₀ c₀ hk
  refine graphPoly_eq_zero_of_matches (mem_bidegreeSpace_iff.mp hPmem).1
    (lt_of_lt_of_le hdeg (Nat.mul_le_mul_right m hk)) ?_
  intro uv huv _ _ j hj
  have hcoeff0 : clearedCoeff uv.1 uv.2 j P = 0 := by
    have := congrArg (fun f => (f (⟨uv, huv⟩, ⟨j, hj⟩)).val) (LinearMap.mem_ker.mp hPker)
    simpa [L] using this
  rw [hcoeff0, map_zero]

open Classical in
/-- **Interpolation Lemma, Part 2** (`lem:interp` (2)):
given a nonzero `H ∈ K[X, Y, b, c]` with `1 ≤ s = degBC H ≤ e = m`, if `Pset'` is a finite set on
which `specXY u v H ≠ 0` everywhere, `Pset'.card * m * (s * (3 * m)) < codim`, and
`2 * d < k' * m`, then there exists `P ∈ bidegreeSpace K d e` not divisible by `H` whose lifted
graph polynomial vanishes on every `(a₀, b₀, c₀)` satisfying `graphPoly H (degXY H) a₀ b₀ c₀ = 0`
and having at least `k'` matches in `Pset'`. -/
theorem exists_interp_poly_surface (Pset' : Finset (K × K)) (H : MvPolynomial Var4 K)
    {d e m k' : ℕ} (hHne : H ≠ 0)
    (hs1 : 1 ≤ degBC H) (hse : degBC H ≤ e) (he_eq : e = m)
    (hspec_ne : ∀ uv ∈ Pset', specXY uv.1 uv.2 H ≠ 0)
    (hdim : Pset'.card * m * (degBC H * (3 * m)) <
      (d + 2).choose 2 * ((e + 2).choose 2 - (e - degBC H + 2).choose 2))
    (hdeg : 2 * d < k' * m) :
    ∃ P ∈ bidegreeSpace K d e, ¬ (H ∣ P) ∧
      ∀ a₀ b₀ c₀ : K,
        graphPoly H (degXY H) a₀ b₀ c₀ = 0 →
        k' ≤ (Pset'.filter (fun uv : K × K =>
          uv.1 ≠ c₀ ∧ (uv.2 - a₀) * (uv.1 - c₀) = b₀)).card →
        graphPoly P d a₀ b₀ c₀ = 0 := by
  classical
  set s := degBC H
  let _ := (finite_and_finrank_bidegreeSpace K d e).1
  let _ := (finite_and_finrank_bidegreeSpace K d (e - s)).1
  let D : Fin m → ℕ := fun j => e + 2 * j.val
  let mulMap : (idx : Pset' × Fin m) →
      paramSpace K (D idx.2 - (specXY idx.1.val.1 idx.1.val.2 H).totalDegree) →ₗ[K]
      paramSpace K (D idx.2) := fun idx =>
    let huv := specXY idx.1.val.1 idx.1.val.2 H
    { toFun := fun g => ⟨huv * g.val, by
        rw [mem_paramSpace_iff]
        have hdeg_h : huv.totalDegree ≤ s := totalDegree_specXY_le _ _ H
        have hdeg_g : g.val.totalDegree ≤ D idx.2 - huv.totalDegree :=
          mem_paramSpace_iff.mp g.property
        have hle_D : huv.totalDegree ≤ D idx.2 := by simp only [D]; omega
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)⟩
      map_add' := fun g₁ g₂ => by ext; simp [mul_add]
      map_smul' := fun r g => by ext; simp [Algebra.mul_smul_comm] }
  let hSub : (idx : Pset' × Fin m) → Submodule K (paramSpace K (D idx.2)) :=
    fun idx => LinearMap.range (mulMap idx)
  have hquot_le : ∀ idx : Pset' × Fin m,
      Module.finrank K (paramSpace K (D idx.2) ⧸ hSub idx) ≤ s * (3 * m) := by
    intro idx
    let _ := (finite_and_finrank_paramSpace K (D idx.2)).1
    let huv := specXY idx.1.val.1 idx.1.val.2 H
    have huv_ne : huv ≠ 0 := hspec_ne idx.1.val idx.1.property
    have hh_le_s : huv.totalDegree ≤ s := totalDegree_specXY_le _ _ H
    have hh_le_D : huv.totalDegree ≤ D idx.2 := by simp only [D]; omega
    let _ := (finite_and_finrank_paramSpace K (D idx.2 - huv.totalDegree)).1
    have hinj : Function.Injective (mulMap idx) := by
      intro g₁ g₂ heq
      apply Subtype.ext
      exact mul_left_cancel₀ huv_ne (congrArg Subtype.val heq)
    have hsub_finrank : Module.finrank K (hSub idx) =
        (D idx.2 - huv.totalDegree + 2).choose 2 := by
      have hrk := LinearMap.finrank_range_of_inj hinj
      rw [← (finite_and_finrank_paramSpace K (D idx.2 - huv.totalDegree)).2]
      exact hrk
    set h := huv.totalDegree
    set Dj := D idx.2
    have hquot_add : Module.finrank K (paramSpace K Dj ⧸ hSub idx) +
        (Dj - h + 2).choose 2 = (Dj + 2).choose 2 := by
      have := Submodule.finrank_quotient_add_finrank (hSub idx)
      rwa [(finite_and_finrank_paramSpace K (D idx.2)).2, hsub_finrank] at this
    have hch_two : ∀ n : ℕ, 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
      intro n
      rw [Nat.choose_two_right]
      have hsub1 : n + 2 - 1 = n + 1 := by omega
      rw [hsub1]
      have hdvd : 2 ∣ (n + 2) * (n + 1) := by
        rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨(t + 1) * (2 * t + 1), by subst ht; ring⟩
        · exact ⟨(2 * t + 3) * (t + 1), by subst ht; ring⟩
      exact Nat.mul_div_cancel' hdvd
    have hch1 : 2 * (Dj + 2).choose 2 = (Dj + 2) * (Dj + 1) := hch_two Dj
    have hch2 : 2 * (Dj - h + 2).choose 2 = (Dj - h + 2) * (Dj - h + 1) := hch_two (Dj - h)
    have hDj_le : Dj ≤ 3 * m - 2 := by
      have hj : idx.2.val + 1 ≤ m := idx.2.isLt
      simp only [Dj, D]
      omega
    have hdiff : 2 * ((Dj + 2).choose 2 - (Dj - h + 2).choose 2) ≤ 2 * (s * (3 * m)) := by
      have hle_ch : (Dj - h + 2).choose 2 ≤ (Dj + 2).choose 2 :=
        Nat.choose_le_choose 2 (by omega)
      have hmul_sub : 2 * ((Dj + 2).choose 2 - (Dj - h + 2).choose 2) =
          (Dj + 2) * (Dj + 1) - (Dj - h + 2) * (Dj - h + 1) := by omega
      rw [hmul_sub]
      have hid : (Dj + 2) * (Dj + 1) =
          (Dj - h + 2) * (Dj - h + 1) + h * (2 * Dj - h + 3) := by
        zify [hh_le_D, (show h ≤ 2 * Dj by omega)]
        ring
      have hbound : h * (2 * Dj - h + 3) ≤ 2 * (s * (3 * m)) := by
        have h1 : 2 * Dj - h + 3 ≤ 6 * m := by omega
        calc h * (2 * Dj - h + 3) ≤ s * (6 * m) := Nat.mul_le_mul hh_le_s h1
          _ = 2 * (s * (3 * m)) := by ring
      omega
    change Module.finrank K (paramSpace K Dj ⧸ hSub idx) ≤ s * (3 * m)
    omega
  let QSpace := (idx : Pset' × Fin m) → (paramSpace K (D idx.2) ⧸ hSub idx)
  let evalMap : (idx : Pset' × Fin m) → bidegreeSpace K d e →ₗ[K] paramSpace K (D idx.2) :=
    fun idx =>
      { toFun := fun P => ⟨clearedCoeff idx.1.val.1 idx.1.val.2 idx.2.val P.val, by
          rw [mem_paramSpace_iff]
          exact totalDegree_clearedCoeff_le _ _ _ P.property⟩
        map_add' := fun P Q => by ext; simp
        map_smul' := fun r P => by ext; simp }
  let L : bidegreeSpace K d e →ₗ[K] QSpace :=
    LinearMap.pi fun idx => (Submodule.mkQ (hSub idx)).comp (evalMap idx)
  let _ : ∀ idx : Pset' × Fin m, Module.Finite K (paramSpace K (D idx.2) ⧸ hSub idx) :=
    fun idx => by
      let _ := (finite_and_finrank_paramSpace K (D idx.2)).1
      infer_instance
  have hcod_le : Module.finrank K QSpace ≤ Pset'.card * m * (s * (3 * m)) := by
    rw [Module.finrank_pi_fintype]
    calc ∑ idx : Pset' × Fin m, Module.finrank K (paramSpace K (D idx.2) ⧸ hSub idx)
        ≤ ∑ _idx : Pset' × Fin m, s * (3 * m) := Finset.sum_le_sum (fun idx _ => hquot_le idx)
      _ = Pset'.card * m * (s * (3 * m)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
            Fintype.card_fin, smul_eq_mul]
  let multH : Submodule K (bidegreeSpace K d e) :=
    { carrier := {P | H ∣ P.val}
      add_mem' := fun ha hb => dvd_add ha hb
      zero_mem' := dvd_zero H
      smul_mem' := fun r _ h => by
        rcases h with ⟨Q, hQ⟩
        refine ⟨r • Q, ?_⟩
        change r • _ = H * (r • Q)
        rw [hQ, mul_smul_comm] }
  have hmultH_le : Module.finrank K multH ≤ (d + 2).choose 2 * (e - s + 2).choose 2 := by
    have hquot_ex : ∀ P : multH, ∃ Q ∈ bidegreeSpace K d (e - s), P.val.val = H * Q := by
      intro P
      rcases P.property with ⟨Q, hQ⟩
      refine ⟨Q, ?_, hQ⟩
      by_cases hQ0 : Q = 0
      · subst hQ0; exact zero_mem _
      · have hPdeg := mem_bidegreeSpace_iff.mp P.val.property
        rw [mem_bidegreeSpace_iff]
        have hXY : degXY H + degXY Q ≤ d := by
          rw [← degXY_mul_of_ne_zero hHne hQ0, ← hQ]; exact hPdeg.1
        have hBC : degBC H + degBC Q ≤ e := by
          rw [← degBC_mul_of_ne_zero hHne hQ0, ← hQ]; exact hPdeg.2
        exact ⟨by omega, by omega⟩
    let divMap : multH →ₗ[K] bidegreeSpace K d (e - s) :=
      { toFun := fun P => ⟨(hquot_ex P).choose, (hquot_ex P).choose_spec.1⟩
        map_add' := fun P₁ P₂ => by
          apply Subtype.ext
          apply mul_left_cancel₀ hHne
          change H * (hquot_ex (P₁ + P₂)).choose =
            H * ((hquot_ex P₁).choose + (hquot_ex P₂).choose)
          rw [mul_add, ← (hquot_ex P₁).choose_spec.2, ← (hquot_ex P₂).choose_spec.2,
            ← (hquot_ex (P₁ + P₂)).choose_spec.2]
          rfl
        map_smul' := fun r P => by
          apply Subtype.ext
          apply mul_left_cancel₀ hHne
          change H * (hquot_ex (r • P)).choose = H * (r • (hquot_ex P).choose)
          rw [mul_smul_comm, ← (hquot_ex P).choose_spec.2, ← (hquot_ex (r • P)).choose_spec.2]
          rfl }
    have hdiv_inj : Function.Injective divMap := by
      intro P₁ P₂ h
      apply Subtype.ext; apply Subtype.ext
      rw [(hquot_ex P₁).choose_spec.2, (hquot_ex P₂).choose_spec.2]
      exact congrArg (fun x => H * x.val) h
    have hle := LinearMap.finrank_le_finrank_of_injective hdiv_inj
    rwa [(finite_and_finrank_bidegreeSpace K d (e - s)).2] at hle
  have hker_gt : Module.finrank K multH < Module.finrank K (LinearMap.ker L) := by
    have hrn := Submodule.finrank_quotient_add_finrank (LinearMap.ker L)
    rw [L.quotKerEquivRange.finrank_eq, (finite_and_finrank_bidegreeSpace K d e).2] at hrn
    have hran : Module.finrank K (LinearMap.range L) ≤ Module.finrank K QSpace :=
      Submodule.finrank_le _
    have hch_le : (e - s + 2).choose 2 ≤ (e + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
    have hsub_mul : (d + 2).choose 2 * ((e + 2).choose 2 - (e - s + 2).choose 2) =
        (d + 2).choose 2 * (e + 2).choose 2 - (d + 2).choose 2 * (e - s + 2).choose 2 :=
      Nat.mul_sub _ _ _
    omega
  have hex : ∃ P : bidegreeSpace K d e, P ∈ LinearMap.ker L ∧ P ∉ multH := by
    by_contra hall
    push Not at hall
    have hle : LinearMap.ker L ≤ multH := hall
    have := Submodule.finrank_mono hle
    omega
  rcases hex with ⟨⟨P, hPmem⟩, hPker, hPnot⟩
  refine ⟨P, hPmem, hPnot, ?_⟩
  intro a₀ b₀ c₀ hHgraph hk'
  refine graphPoly_eq_zero_of_matches (mem_bidegreeSpace_iff.mp hPmem).1
    (lt_of_lt_of_le hdeg (Nat.mul_le_mul_right m hk')) ?_
  intro uv huv huc hmatch j hj
  have hq0 : Submodule.Quotient.mk (p := hSub (⟨uv, huv⟩, ⟨j, hj⟩))
      (evalMap (⟨uv, huv⟩, ⟨j, hj⟩) ⟨P, hPmem⟩) = 0 := by
    have := congrFun (LinearMap.mem_ker.mp hPker) (⟨uv, huv⟩, ⟨j, hj⟩)
    simpa [L] using this
  rw [Submodule.Quotient.mk_eq_zero] at hq0
  rcases hq0 with ⟨g, hg⟩
  have heq : specXY uv.1 uv.2 H * g.val = clearedCoeff uv.1 uv.2 j P :=
    congrArg Subtype.val hg
  rw [← heq, map_mul,
    eval_specXY_eq_zero_of_graphPoly_eq_zero le_rfl hHgraph huc hmatch, zero_mul]

end Interpolation

end Paley.Incidence

end
