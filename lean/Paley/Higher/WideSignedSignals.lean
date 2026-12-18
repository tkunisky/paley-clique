/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.WideWaveShift

import Mathlib.Tactic

/-!
# Seven linear functionals for eight residuals

The sixth and seventh auxiliary coordinates, numbered from zero, are paired
against the same polynomial. The coefficient of its second shift cancels.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines Finset
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert (Vec Mat mode mode_zero mode_one scalar sideValue affine
  offLine combo_op cut delta timesShift)

variable {R : Type} [Field R]

def slot : Fin 8 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6, 6]

def direction (m : ℕ) (c γ u v : R) (F : Fin 7 → ℕ → R) (k : ℕ) : Fin 4 → R :=
  let p := fun i => cut m (F i) k
  let s := fun i => shift m (F i) k
  ![s 1 + c*p 1 + s 4 + c*p 4 + twice m (F 5) k + c*s 5 +
      (1/2)*p 6 - (c/2)*s 6 - p 2 - s 3 + delta 0 k (c*γ) + delta 1 k (γ-u/2),
    (c/2)*p 6 - p 0 - delta 1 k v,
    -2 * (p 1 + p 4 + s 5 - s 6 - (c/2)*p 6 + delta 0 k γ),
    -4 * p 6]

def side (m : ℕ) (c : R) (C : ℕ → Mat R 4) (M : Mat R 8)
    (F : Fin 7 → ℕ → R) (γ u v : R) (k : ℕ) : Mat R 12 :=
  slab (if k < m then C k else 0) (if k = 0 then M else 0)
    (direction m c γ u v F k) (fun i => cut m (F (slot i)) k)

def firstResponse (a : Axis) (c : ℝ) (x : Vec ho 4) (z : Space ho) :=
  2 * ⟪x 2, z⟫ - ⟪lineAdj ho a (x 0), z⟫ - c * ⟪x 0, z⟫

def secondResponse (a : Axis) (c : ℝ) (x : Vec ho 4) (z : Space ho) :=
  2 * ⟪lineAdj ho a (x 2), z⟫ - ⟪lineAdj ho a (lineAdj ho a (x 0)), z⟫ -
    c * ⟪lineAdj ho a (x 0), z⟫

def lastResponse (a : Axis) (c : ℝ) (x : Vec ho 4) (z : Space ho) :=
  4 * ⟪x 3, z⟫ - 2 * ⟪lineAdj ho a (x 2), z⟫ - c * ⟪x 2, z⟫ -
    (1/2) * ⟪x 0, z⟫ + (c/2) * ⟪lineAdj ho a (x 0), z⟫ - (c/2) * ⟪x 1, z⟫

def signals (a : Axis) (c : ℝ) (x : Vec ho 4) (f : Vec ho 7) :=
  ⟪x 1, f 0⟫ + firstResponse ho a c x (f 1) + ⟪x 0, f 2⟫ +
  ⟪lineAdj ho a (x 0), f 3⟫ + firstResponse ho a c x (f 4) + secondResponse ho a c x (f 5) +
  lastResponse ho a c x (f 6)

def adjustment (a : Axis) (c γ u v : ℝ) (x : Vec ho 4) (z : Space ho) :=
  2 * γ * firstResponse ho a c x z + u * ⟪lineAdj ho a (x 0), z⟫ +
    2 * v * ⟪lineAdj ho a (x 1), z⟫

def images (m : ℕ) (a : Axis) (L : Op ho) (F : Fin 7 → ℕ → ℝ) (z : Space ho) :
    Vec ho 7 := fun i => sideValue ho m a L (F i) z

theorem signals_add (a : Axis) (c : ℝ) (x : Vec ho 4) (f g : Vec ho 7) :
    signals ho a c x (f+g) = signals ho a c x f + signals ho a c x g := by
  simp only [signals, firstResponse, secondResponse, lastResponse, Pi.add_apply,
    inner_add_right]
  ring

variable {m : ℕ}

theorem direction_eval (hm : 0 < m) (a : Axis) {L : Op ho} (h : Commute L (lineAdj ho a))
    (c γ u v : ℝ) (F : Fin 7 → ℕ → ℝ) (x : Vec ho 4) :
    2 * (∑ k : Fin (m+2), ∑ i, direction m c γ u v F k i *
      scalar ho a L (x i) (x 0) k) =
      -(2 * signals ho a c x (images ho m a L F (x 0)) +
        adjustment ho a c γ u v x (L (x 0))) := by
  rw [sum_comm, Fin.sum_univ_four]
  have h0 (a b c d : ℝ) : ![a,b,c,d] 0 = a := rfl
  have h1 (a b c d : ℝ) : ![a,b,c,d] 1 = b := rfl
  have h2 (a b c d : ℝ) : ![a,b,c,d] 2 = c := rfl
  have h3 (a b c d : ℝ) : ![a,b,c,d] 3 = d := rfl
  simp only [direction, h0, h1, h2, h3, add_mul, sub_mul, mul_assoc, sum_add_distrib,
    sum_sub_distrib,
    ← Finset.mul_sum, once_eval ho h, twice_eval ho hm h, cut_eval, delta_zero, delta_one ho h]
  simp only [signals, firstResponse, secondResponse, lastResponse, images, adjustment]
  ring

theorem side_eval (hm : 0 < m) (a : Axis) {L : Op ho} (h : Commute L (lineAdj ho a))
    (hs : SymOp L) (c γ u v : ℝ) (C : ℕ → Square 4) (M : Square 8)
    (F : Fin 7 → ℕ → ℝ) (x : Vec ho 4) (y : Vec ho 8) :
    lineSeries ho a (d := m+1) (fun k => side m c C M F γ u v k) L (Fin.append x y) =
      weighted ho m a C L x + evalForm ho M L y -
      (2 * signals ho a c x (images ho m a L F (x 0)) + adjustment ho a c γ u v x (L (x 0))) +
      2 * (∑ i, ⟪y i, images ho m a L F (x 0) (slot i)⟫) := by
  change (∑ k : Fin (m+2), evalForm ho (side m c C M F γ u v k)
    (L * mode ho a k) (Fin.append x y)) = _
  simp only [side, slab_eval _ _ _ _ (PairCert.mode_pair ho h hs _), ← scalar.eq_def,
    sum_add_distrib, ← Finset.mul_sum]
  rw [weighted_pad, metric_sum, mul_add, direction_eval ho hm a h,
    sum_comm (s := univ (α := Fin (m+2))) (t := univ (α := Fin 8))]
  simp only [cut_eval, images, sub_eq_add_neg, add_assoc]

end

end Paley.Higher.WideCert
