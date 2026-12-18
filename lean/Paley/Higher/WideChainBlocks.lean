/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.WidePolynomialCheck
public import Paley.Higher.LobattoQuadratureBound
import Mathlib.Tactic

/-!
# Ten weighted blocks for an affine pencil

Use the Jacobi weights of the order-ten Lobatto rule to clear the square roots in
the signed pencil. The subtracted term occurs only at block zero.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open scoped Kronecker

noncomputable section

def blockDen : ℤ := 45157202373890185000863006720

def blockNum : ℕ → ℤ
  | 0 => 45157202373890185000863006720
  | 1 => 22578601186945092500431503360
  | 2 => 16933950890208819375323627520
  | 3 => 14111625741840682812769689600
  | 4 => 12582866286474608841386306560
  | 5 => 11545073810043408626197202304
  | 6 => 10849960843449118450028471040
  | 7 => 10317521887663046760717328080
  | 8 => 9922611576092704069054438965
  | 9 => 24641045746216666448414587400
  | _ => 0

def band (A B T : ℕ → Table) (k : ℕ) : Table := fun i j =>
  let a := i / 12
  let b := j / 12
  let x := i % 12
  let y := j % 12
  if a = b then blockNum a * A k x y - (if a = 0 then blockDen * T k x y else 0)
  else if a + 1 = b ∨ b + 1 = a then -(blockNum (max a b) * B k x y)
  else 0

def poly (n d : ℕ) (q : ℤ) (A : ℕ → Table) (s : ℝ) : Square n :=
  chebEval d (fun k => scaled n (A k) q) s

def chain (A B T : Square 12) : Square 120 :=
  of fun i j =>
    let a := i.val / 12
    let b := j.val / 12
    let x : Fin 12 := ⟨i.val % 12, Nat.mod_lt _ (by decide)⟩
    let y : Fin 12 := ⟨j.val % 12, Nat.mod_lt _ (by decide)⟩
    let w := (lobattoBlocks 10).1
    let u := (lobattoBlocks 10).2
    if a = b then
      (w[a]! : ℚ) * A x y - (if a = 0 then T x y else 0)
    else if a + 1 = b ∨ b + 1 = a then
      -((u[max a b]! : ℚ) * B x y)
    else 0

private theorem weights_clear : ∀ i : Fin 10,
    (lobattoBlocks 10).1[i.val]! = (blockNum i : ℚ) / blockDen ∧
    (i.val ≠ 0 → (lobattoBlocks 10).2[i.val]! = (blockNum i : ℚ) / blockDen) := by
  decide +kernel

theorem chain_eq (d : ℕ) (q : ℤ) (A B T : ℕ → Table) (s : ℝ) :
    chain (poly 12 d q A s) (poly 12 d q B s) (poly 12 d q T s) =
      poly 120 d (blockDen * q) (band A B T) s := by
  have hb : (blockDen : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by decide +kernel)
  ext i j
  simp only [chain, of_apply, poly, chebEval, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, scaled, band]
  by_cases h : i.val / 12 = j.val / 12
  · simp only [ite_eq_left h]
    rw [(weights_clear ⟨i.val / 12, by omega⟩).1]
    simp only [Rat.cast_div, Rat.cast_intCast, Int.cast_mul, Int.cast_sub, Finset.mul_sum]
    split
    · rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [Int.cast_mul]
      field_simp
    · rw [sub_zero]
      refine sum_congr rfl fun k _ => ?_
      simp only [Int.cast_zero, sub_zero]
      ring
  simp only [ite_eq_right h]
  split
  · next h' =>
      have hu := (weights_clear ⟨max (i.val / 12) (j.val / 12), by omega⟩).2 (by
        simp only [ne_eq]; omega)
      rw [hu, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [Rat.cast_div, Rat.cast_intCast, Int.cast_neg, Int.cast_mul]
      ring
  · simp only [Int.cast_zero, zero_div, mul_zero, sum_const_zero]

end

end Paley.Higher.WideCert
