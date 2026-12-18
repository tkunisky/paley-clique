/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedLineCommutation

import Mathlib.Tactic

/-!
# The two orientations of a line

Test an operator-valued cosine polynomial at the average of two involutions.
Use the two alternating walks at once. A shift exchanges their initial
colors while preserving the sum of the two bilinear forms.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open Finset

theorem zig_cons (i j : Color) (n : ℕ) :
    zig i j (n+1) = i :: zig j i n := by
  rw [zig, zig, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  dsimp only [Function.comp_apply]
  split_ifs <;> first | rfl | omega

theorem doubled_test {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (B : Fin n → LinearMap.BilinForm ℝ E) (hs : ∀ k x y, B k x y = B k y x)
    (hp : ∀ θ x, 0 ≤ ∑ k : Fin n, phase k θ * B k x x)
    (x y : ℕ → E)
    (h : ∀ k i j, B k (x (i + 1)) (x (j + 1)) + B k (y (i + 1)) (y (j + 1)) =
      B k (x i) (x j) + B k (y i) (y j)) :
    0 ≤ ∑ k, (B k (x 0) (x k) + B k (y 0) (y k)) := by
  let F := LinearMap.fst ℝ E E
  let G := LinearMap.snd ℝ E E
  let D (k : Fin n) := (B k).comp F F + (B k).comp G G
  have hd (θ : ℝ) (v : E × E) : 0 ≤ ∑ k : Fin n, phase k θ * D k v v := by
    change 0 ≤ ∑ k : Fin n, phase k θ * (B k v.1 v.1 + B k v.2 v.2)
    simp only [mul_add, sum_add_distrib]
    exact add_nonneg (hp _ _) (hp _ _)
  have hh := vector_cosine_test D hd (fun i => (x i, y i)) h
  have he (k : Fin n) : D k (x k, y k) (x 0, y 0) = D k (x 0, y 0) (x k, y k) :=
    congrArg₂ (· + ·) (hs k _ _) (hs k _ _)
  simp_rw [he, sum_add_distrib] at hh
  exact nonneg_of_mul_nonneg_right (a := (2 : ℝ)) (by rw [two_mul]; exact hh) (by norm_num)

variable {ho}

def move (w : Walk) (x : Inputs ho) : Inputs ho := fun i => travel ho w (x i)

def advance (i : Color) (x : Inputs ho) : Inputs ho := fun a => step ho i (x a)

theorem move_cons (i : Color) (w : Walk) (x : Inputs ho) :
    move (i :: w) x = advance i (move w x) := by
  funext j
  rw [move, travel_cons, mul_apply_eq_comp]; rfl

theorem move_nil (x : Inputs ho) : move [] x = x := by
  funext i
  rw [move, travel_nil, one_apply_eq_self]

theorem alternating_test {n : ℕ} (B : Fin n → LinearMap.BilinForm ℝ (Inputs ho))
    (hs : ∀ k x y, B k x y = B k y x)
    (hp : ∀ θ x, 0 ≤ ∑ k : Fin n, phase k θ * B k x x)
    (i j : Color)
    (hi : ∀ k x y, B k (advance i x) (advance i y) = B k x y)
    (hj : ∀ k x y, B k (advance j x) (advance j y) = B k x y)
    (x : Inputs ho) :
    0 ≤ ∑ k, (B k x (move (zig i j k) x) + B k x (move (zig j i k) x)) := by
  have h := doubled_test B hs hp (fun n => move (zig i j n) x) (fun n => move (zig j i n) x)
    (fun k a b => by simp only [zig_cons, move_cons, hi, hj, add_comm])
  have e (i j : Color) : zig i j 0 = [] := rfl
  simpa only [e, move_nil] using h

def cross (M : Square 2) (L : Op ho) : LinearMap.BilinForm ℝ (Inputs ho) :=
  LinearMap.mk₂ ℝ (fun (x y : Inputs ho) => ∑ a, ∑ b, M a b * ⟪x a,L (y b)⟫)
    (fun _ _ _ => by simp [inner_add_left, mul_add, sum_add_distrib])
    (fun c _ _ => by simp [real_inner_smul_left]; ring)
    (fun _ _ _ => by simp [inner_add_right, mul_add, sum_add_distrib])
    (fun c _ _ => by simp [real_inner_smul_right]; ring)

theorem cross_apply (M : Square 2) (L : Op ho) (x y : Inputs ho) :
    cross M L x y = ∑ a, ∑ b, M a b * ⟪x a,L (y b)⟫ := rfl

theorem cross_symm {M : Square 2} {L : Op ho} (h : M.IsSymm) (hl : SymOp L)
    (x y : Inputs ho) : cross M L x y = cross M L y x := by
  rw [cross_apply, cross_apply, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [h.apply, real_inner_comm, hl]

theorem cross_advance (M : Square 2) {L : Op ho} {i : Color} (hl : Commute L (step ho i))
    (x y : Inputs ho) : cross M L (advance i x) (advance i y) = cross M L x y := by
  rw [cross_apply, cross_apply]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [advance, advance, ← mul_apply_eq_comp L _, hl.eq, mul_apply_eq_comp, step_inner]

end

end Paley.Higher.SignedLines
