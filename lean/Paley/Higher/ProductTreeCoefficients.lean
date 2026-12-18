/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductTreeBlocks
public import Paley.Higher.ProductExchangePencil

import Mathlib.Tactic

/-!
The reduced walks of length three receive the correction for the cubic kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductTree

open Paley.FreeProb Paley.Tree Paley.Tree.Cholesky
open scoped RealInnerProductSpace
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open SignedLines (mass mass_nil mass_cons mass_append mass_map mass_flat mass_filter mass_congr
  mass_perm mass_fin mass_range mass_add mass_scale mass_sum mass_comm Walk Cut cuts forward
  incoming keep Item Entry shade paint IdentityUnderLabels localList local_permute zig zig_map
  fromPair sum_triple)
open SignedLines (alternate_fix zig_on_line zig_back)
open ResidualTree (moves moves_invariant moves_reduced cell axisWord axisCut diagList axisList
  distanceCode lineCharges root_paths branch_paths axis_paths charge_paths charge)
open SignedLines (copies visible visible_two visible_three visible_four)
open FourAxis Finset
open Row13Tree (embed)
open SignedLines (colors flip01 flip_fix squareList line_entry)
open PairCert.Product WideCert.Product

noncomputable section

def cubePay : ℝ := lambdaC
def cubeMix : ℝ := lambdaOff
def cubeDiag : ℝ := lambdaDiag

def jP : ℝ := jRat
def lP : ℝ := lRat
def qP : ℝ := qRat
def γP : ℝ := shiftG
def θP : ℝ := theta
def cP : ℝ := centerC
def σ₀ : ℝ := sigmaA
def σ₁ : ℝ := sigmaB

def ea (i j : Fin 4) (c : ℕ) : ℚ := (power c i j : ℚ) / treeDen

theorem entry_rat (a b : Fin 4) (c : ℕ) : entry a b c = (ea a b c : ℝ) := by
  simp only [ea, entry, Rat.cast_div, Rat.cast_intCast]

def padded (A : PairCert.Mat ℚ 2) (s t u : ℚ) : PairCert.Mat ℚ 4 :=
  !![A 0 0 + s, A 0 1, t, 0;
     A 1 0, A 1 1, 0, 0;
     t, 0, u + s, t;
     0, 0, t, u]

def pa := padded (input 2 ANum) 0 0 gap
def pb := padded (input 2 BNum) 0 (-gap) 0
def pc := padded (input 2 CNum) gap 0 0

def A := WideCert.realMat pa
def B := WideCert.realMat pb
def C := WideCert.realMat pc
def drift (k : Fin 7) := spec.D k
def tollAt (k : Fin 7) := spec.T k

def same (a b : ℚ) := decide (a = b)

theorem same_iff (a b : ℚ) : a = b ↔ same a b = true := by simp [same]

theorem charge_toll (a b : Fin 4) (k : Fin 7) :
    charge (entry a b) (12 + k.val) =
      tollAt k a b / (if k.val = 0 then (6 : ℝ) else 12) := by
  have he : distanceCode (12 + k.val) = k.val + 1 := by unfold distanceCode; split <;> omega
  have hh : ∀ i j : Fin 4, ∀ l : Fin 7, ea i j (l.val + 1) - ea i j (12 + l.val) =
      rat.T l i j / (if l.val = 0 then 6 else 12) := by
    simp only [same_iff]
    decide +kernel
  rw [charge, he, entry_rat, entry_rat, ← Rat.cast_sub, hh, Rat.cast_div]
  simp only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_ofNat]
  rfl

def correction (i j : Fin 4) (c : ℕ) :=
  if c = 1 then spec.D 0 i j else if c = 2 then spec.D 1 i j / 4
  else if 8 ≤ c then 0 else spec.D (c - 1) i j / 12

def combined (a b : Fin 4) (n : ℕ) := entry a b n + correction a b n

theorem base_coefficient (a b : Fin 4) :
    combined a b 1 = A a b + C a b / 4 := by
  have h : ∀ i j : Fin 4, ea i j 1 + rat.D 0 i j = pa i j + pc i j / 4 := by
    simp only [same_iff]
    decide +kernel
  have he := congrArg (Rat.cast : ℚ → ℝ) (h a b)
  rw [combined, entry_rat]
  push_cast at he
  exact he

theorem edge_coefficient (a b : Fin 4) :
    combined a b 2 = B a b / 4 := by
  have h : ∀ i j : Fin 4, ea i j 2 + rat.D 1 i j / 4 = pb i j / 4 := by
    simp only [same_iff]
    decide +kernel
  have he := congrArg (Rat.cast : ℚ → ℝ) (h a b)
  rw [combined, entry_rat]
  push_cast at he
  exact he

def fee (a b : Fin 4) : ℝ :=
  if a = 0 ∧ b = 0 then cP*jP+qP+σ₀+cubePay
  else if a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 then σ₁ + cubeMix
  else if a = 1 ∧ b = 1 then cubeDiag else 0

theorem long_coefficient (a b : Fin 4) (r : Fin 5) :
    combined a b (r.val + 3) = (if r = 0 then C a b / 16 else 0) +
      (if r = 1 then fee a b / 12 else 0) := by
  have hh : ∀ i j : Fin 4, ∀ k : Fin 5,
      ea i j (k.val + 3) + rat.D (k.val + 3 - 1) i j / 12 =
        (if k = 0 then pc i j / 16 else 0) +
          (if k = 1 then (if i = 0 ∧ j = 0 then centerC*jRat+qRat+sigmaA+lambdaC
          else if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then sigmaB + lambdaOff
          else if i = 1 ∧ j = 1 then lambdaDiag else 0) / 12 else 0) := by
    simp only [same_iff]
    decide +kernel
  have he := congrArg (Rat.cast : ℚ → ℝ) (hh a b r)
  rw [combined, entry_rat, correction, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero,
    apply_ite (Rat.cast : ℚ → ℝ)] at he
  exact he

theorem cubic_coefficient (a b : Fin 4) :
    combined a b 8 = if a = 0 ∧ b = 0 then -θP / 4 else 0 := by
  have hh : ∀ i j : Fin 4, ea i j 8 = if i = 0 ∧ j = 0 then -theta / 4 else 0 := by
    simp only [same_iff]
    decide +kernel
  rw [combined, entry_rat, hh, show correction a b 8 = 0 from rfl, add_zero,
    apply_ite (Rat.cast : ℚ → ℝ)]
  push_cast
  rfl

theorem quartic_J_coefficient (a b : Fin 4) :
    combined a b 9 = if a = 0 ∧ b = 0 then -jP / 48 else 0 := by
  have hh : ∀ i j : Fin 4, ea i j 9 = if i = 0 ∧ j = 0 then -jRat / 48 else 0 := by
    simp only [same_iff]
    decide +kernel
  rw [combined, entry_rat, hh, show correction a b 9 = 0 from rfl, add_zero,
    apply_ite (Rat.cast : ℚ → ℝ)]
  push_cast
  rfl

theorem quartic_L_coefficient (a b : Fin 4) :
    combined a b 10 = if a = 0 ∧ b = 0 then -lP / 24 else 0 := by
  have hh : ∀ i j : Fin 4, ea i j 10 = if i = 0 ∧ j = 0 then -lRat / 24 else 0 := by
    simp only [same_iff]
    decide +kernel
  rw [combined, entry_rat, hh, show correction a b 10 = 0 from rfl, add_zero,
    apply_ite (Rat.cast : ℚ → ℝ)]
  push_cast
  rfl

end

end Paley.Higher.ProductTree
