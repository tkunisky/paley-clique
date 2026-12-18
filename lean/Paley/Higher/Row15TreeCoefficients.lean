/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15TreeBlocks

public import Paley.Higher.Row15GramCoefficients
import Mathlib.Tactic

/-!
# Matching the charged entries to the tree polynomial

Clear the integer scale once and check the scalar identities as rationals.
The penalty adds the square of the discrepancy in the third input.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row15 Finset

def ea (i j : Fin 3) (c : ℕ) : ℚ := (power c i j : ℚ) / treeDen

theorem entry_rat (a b : Fin 3) (c : ℕ) : entry a b c = (ea a b c : ℝ) := by
  simp only [ea, entry, Rat.cast_div, Rat.cast_intCast]

def padded (A : PairCert.Mat ℚ 2) (s t u : ℚ) : PairCert.Mat ℚ 3 :=
  !![A 0 0 + s, A 0 1, t; A 1 0, A 1 1, 0; t, 0, u]

def pa := padded (input 2 ANum) 0 0 gap
def pb := padded (input 2 BNum) 0 (-gap) 0
def pc := padded (input 2 CNum) gap 0 0

def A := PairCert.realMat pa
def B := PairCert.realMat pb
def C := PairCert.realMat pc
def drift (k : Fin 7) := spec.D k
def tollAt (k : Fin 7) := spec.T k

private def same (a b : ℚ) := decide (a = b)

private theorem same_iff (a b : ℚ) : a = b ↔ same a b = true := by simp [same]

theorem charge_toll (a b : Fin 3) (k : Fin 7) :
    charge (entry a b) (12 + k.val) =
      tollAt k a b / (if k.val = 0 then (6 : ℝ) else 12) := by
  have he : distanceCode (12 + k.val) = k.val + 1 := by unfold distanceCode; split <;> omega
  have hh : ∀ i j : Fin 3, ∀ l : Fin 7, ea i j (l.val + 1) - ea i j (12 + l.val) =
      rat.T l i j / (if l.val = 0 then 6 else 12) := by
    simp only [same_iff]
    decide +kernel
  rw [charge, he, entry_rat, entry_rat, ← Rat.cast_sub, hh, Rat.cast_div]
  simp only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_ofNat]
  rfl

def correction (i j : Fin 3) (c : ℕ) :=
  if c = 1 then spec.D 0 i j else if c = 2 then spec.D 1 i j / 4
  else if 8 ≤ c then 0 else spec.D (c - 1) i j / 12

def combined (a b : Fin 3) (n : ℕ) := entry a b n + correction a b n

theorem base_coefficient (a b : Fin 3) :
    combined a b 1 = A a b + C a b / 4 := by
  have h : ∀ i j : Fin 3, ea i j 1 + rat.D 0 i j = pa i j + pc i j / 4 := by
    simp only [same_iff]
    decide +kernel
  have he := congrArg (Rat.cast : ℚ → ℝ) (h a b)
  rw [combined, entry_rat]
  push_cast at he
  exact he

theorem edge_coefficient (a b : Fin 3) :
    combined a b 2 = B a b / 4 := by
  have h : ∀ i j : Fin 3, ea i j 2 + rat.D 1 i j / 4 = pb i j / 4 := by
    simp only [same_iff]
    decide +kernel
  have he := congrArg (Rat.cast : ℚ → ℝ) (h a b)
  rw [combined, entry_rat]
  push_cast at he
  exact he

theorem long_coefficient (a b : Fin 3) (r : Fin 5) :
    combined a b (r.val + 3) = (if r = 0 then C a b / 16 else 0) +
      (if r = 1 ∧ a = 0 ∧ b = 0 then (c15*j15+q15)/12 else 0) := by
  have hh : ∀ i j : Fin 3, ∀ k : Fin 5,
      ea i j (k.val + 3) + rat.D (k.val + 3 - 1) i j / 12 =
        (if k = 0 then pc i j / 16 else 0) +
          (if k = 1 ∧ i = 0 ∧ j = 0 then (centerC*jRat+qRat)/12 else 0) := by
    simp only [same_iff]
    decide +kernel
  have he := congrArg (Rat.cast : ℚ → ℝ) (hh a b r)
  rw [combined, entry_rat, correction, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  rw [Rat.cast_add, Rat.cast_add, apply_ite (Rat.cast : ℚ → ℝ),
    apply_ite (Rat.cast : ℚ → ℝ)] at he
  push_cast at he
  exact he

theorem cubic_coefficient (a b : Fin 3) :
    combined a b 8 = if a = 0 ∧ b = 0 then -θ15 / 4 else 0 := by
  have hh : ∀ i j : Fin 3, ea i j 8 = if i = 0 ∧ j = 0 then -theta / 4 else 0 := by
    simp only [same_iff]
    decide +kernel
  rw [combined, entry_rat, hh, show correction a b 8 = 0 from rfl, add_zero,
    apply_ite (Rat.cast : ℚ → ℝ)]
  push_cast
  rfl

theorem quartic_J_coefficient (a b : Fin 3) :
    combined a b 9 = if a = 0 ∧ b = 0 then -j15 / 48 else 0 := by
  have hh : ∀ i j : Fin 3, ea i j 9 = if i = 0 ∧ j = 0 then -jRat / 48 else 0 := by
    simp only [same_iff]
    decide +kernel
  rw [combined, entry_rat, hh, show correction a b 9 = 0 from rfl, add_zero,
    apply_ite (Rat.cast : ℚ → ℝ)]
  push_cast
  rfl

theorem quartic_L_coefficient (a b : Fin 3) :
    combined a b 10 = if a = 0 ∧ b = 0 then -l15 / 24 else 0 := by
  have hh : ∀ i j : Fin 3, ea i j 10 = if i = 0 ∧ j = 0 then -lRat / 24 else 0 := by
    simp only [same_iff]
    decide +kernel
  rw [combined, entry_rat, hh, show correction a b 10 = 0 from rfl, add_zero,
    apply_ite (Rat.cast : ℚ → ℝ)]
  push_cast
  rfl

end

end Paley.Higher.ResidualTree
