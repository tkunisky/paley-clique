/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.WidePencilSeries
public import Paley.Higher.PairWaveTerms
import Mathlib.Tactic

/-!
Coupling one coordinate to the two blocks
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

open PairCert (Vec Mat mode mode_zero mode_one scalar scalar_sum sideValue affine
  offLine combo_op cut delta timesShift)

variable {R : Type} [CommRing R]

def blocks (C : Mat R 4) (M : Mat R 8) : Mat R 12 :=
  Matrix.of (Fin.append (fun i => Fin.append (C i) (fun _ : Fin 8 => 0))
    (fun i => Fin.append (fun _ : Fin 4 => 0) (M i)))

def slab (C : Mat R 4) (M : Mat R 8) (f : Fin 4 → R) (g : Fin 8 → R) : Mat R 12 :=
  let v := Fin.append f g
  Matrix.of fun i j => blocks C M i j +
    (if i = 0 then v j else 0) + (if j = 0 then v i else 0)

lemma split_sum (h : Fin 12 → ℝ) :
    ∑ i, h i = (∑ i : Fin 4, h (Fin.castAdd 8 i)) + ∑ j : Fin 8, h (Fin.natAdd 4 j) :=
  Fin.sum_univ_add (a := 4) (b := 8) h

variable {ho}

theorem block_eval (C : Square 4) (M : Square 8) (P : Op ho) (x : Vec ho 4) (y : Vec ho 8) :
    evalForm ho (blocks C M) P (Fin.append x y) = evalForm ho C P x + evalForm ho M P y := by
  simp only [evalForm, blocks, Matrix.of_apply, split_sum, Fin.append_left, Fin.append_right,
    zero_mul, sum_const_zero, add_zero, zero_add]

theorem slab_eval (C : Square 4) (M : Square 8) (f : Fin 4 → ℝ) (g : Fin 8 → ℝ)
    {P : Op ho} (hs : ∀ x y, ⟪x, P y⟫ = ⟪y, P x⟫) (x : Vec ho 4) (y : Vec ho 8) :
    evalForm ho (slab C M f g) P (Fin.append x y) =
      evalForm ho C P x + evalForm ho M P y +
      2 * ((∑ i, f i * ⟪x i, P (x 0)⟫) + ∑ j, g j * ⟪y j, P (x 0)⟫) := by
  rw [← block_eval]
  let v := Fin.append f g
  let z := Fin.append x y
  have hv : (∑ i, v i * ⟪z i, P (z 0)⟫) =
      (∑ i, f i * ⟪x i, P (x 0)⟫) + ∑ j, g j * ⟪y j, P (x 0)⟫ := by
    rw [split_sum]
    rw [show z 0 = x 0 from rfl]
    simp only [v, z, Fin.append_left, Fin.append_right]
  have hh (j : Fin 12) : ⟪z 0, P (z j)⟫ = ⟪z j, P (z 0)⟫ := hs _ _
  change (∑ i, ∑ j, (blocks C M i j + (if i = 0 then v j else 0) +
    (if j = 0 then v i else 0)) * ⟪z i, P (z j)⟫) =
      (∑ i, ∑ j, blocks C M i j * ⟪z i, P (z j)⟫) + 2 * _
  rw [← hv]
  simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
    ↓reduceIte, two_mul, add_assoc]
  congr 2
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, hh]

variable (ho)

def weighted (m : ℕ) (a : Axis) (C : ℕ → Square 4) (L : Op ho) (x : Vec ho 4) :=
  ∑ k : Fin m, evalForm ho (C k) (L * mode ho a k) x

theorem weighted_pad (m : ℕ) (a : Axis) (C : ℕ → Square 4) (L : Op ho) (x : Vec ho 4) :
    ∑ k : Fin (m + 2), evalForm ho (if k.val < m then C k else 0) (L * mode ho a k) x =
      weighted ho m a C L x := by
  let v := fun k => evalForm ho (C k) (L * mode ho a k) x
  change _ = ∑ k : Fin m, v k
  rw [Fin.sum_univ_eq_sum_range
      (f := fun k => evalForm ho (if k < m then C k else 0) (L * mode ho a k) x),
    Fin.sum_univ_eq_sum_range (f := v), sum_range_succ, sum_range_succ]
  have he (P : Op ho) : evalForm ho 0 P x = 0 := by simp [evalForm]
  simp only [Nat.lt_irrefl, Nat.not_succ_lt_self, ↓reduceIte, he, add_zero]
  exact sum_congr rfl fun k hk => by rw [ite_eq_left (mem_range.mp hk)]

theorem metric_sum (m : ℕ) (a : Axis) (M : Square 8) (L : Op ho) (y : Vec ho 8) :
    ∑ k : Fin (m + 2), evalForm ho (if k.val = 0 then M else 0) (L * mode ho a k) y =
      evalForm ho M L y := by
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simp only [Fin.val_zero, ↓reduceIte, mode_zero, mul_one]
  · intro k _ hk
    rw [ite_eq_right (show k.val ≠ 0 from fun e => hk (Fin.ext e))]
    simp [evalForm]

theorem weighted_split (m : ℕ) (a : Axis) (D T : ℕ → Square 4) (x : Vec ho 4) :
    weighted ho m a (fun k => D k + T k) 1 x - weighted ho m a T (offLine ho a) x =
      weighted ho m a D 1 x + weighted ho m a T (axisQ ho a) x := by
  simp only [weighted, evalForm, offLine, sub_mul, _root_.sub_apply, inner_sub_right,
    Matrix.add_apply, add_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

def constant {R : Type} [CommRing R] (U : Mat R 4) (k : ℕ) : Mat R 4 :=
  if k = 0 then -U else 0

theorem weighted_one {m : ℕ} (hm : 0 < m) (a : Axis) (U : Square 4) (x : Vec ho 4) :
    weighted ho m a (constant U) (lineMean ho a) x =
      -evalForm ho U (lineMean ho a) x := by
  rw [weighted, sum_eq_single_of_mem (⟨0,hm⟩ : Fin m) (mem_univ _)]
  · simp [constant, mode_zero, evalForm, neg_mul, sum_neg_distrib]
  · intro k _ hk
    rw [constant, ite_eq_right (show k.val ≠ 0 from fun e => hk (Fin.ext e))]
    simp [evalForm]

theorem neg_series {d : ℕ} (a : Axis) (A : ℕ → Square 12) (L : Op ho) (x : Vec ho 12) :
    lineSeries (d := d) ho a (fun k => -A k) L x =
      -lineSeries (d := d) ho a (fun k => A k) L x := by
  simp only [lineSeries, PairCert.series, evalForm, Matrix.neg_apply, neg_mul, sum_neg_distrib]

end

end Paley.Higher.WideCert
