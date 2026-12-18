/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15TreeGeometry
public import Paley.Higher.Row13BranchDistance
import Mathlib.Tactic

/-!
# Forms on triples of vectors in the tree

Use the original order of the three coordinates at each word. A selector
identifies the rows and columns on which each separator acts.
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

open Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def qform (n : ℕ) (A : Table) (x : ℕ → H) :=
  ∑ i ∈ range n, ∑ j ∈ range n, ((A i j : ℝ) / treeDen) * ⟪x i, x j⟫

theorem qform_eq (n : ℕ) (A : Table) (x : ℕ → H) :
    qform n A x = quad (scaled n A treeDen) (fun i => x i) := by
  simp only [qform, sum_range, quad, scaled, Matrix.of_apply]

theorem qform_pos {n : ℕ} {A : Table} (h : (scaled n A treeDen).PosSemidef) (x : ℕ → H) :
    0 ≤ qform n A x := by rw [qform_eq]; exact quad_pos h _

theorem qform_congr {n : ℕ} (A : Table) {x y : ℕ → H}
    (h : ∀ i : Fin n, ∀ j : Fin n, ⟪x i, x j⟫ = ⟪y i, y j⟫) :
    qform n A x = qform n A y := by
  simp only [qform, sum_range, h]

theorem qform_add (n : ℕ) (A B : Table) (x : ℕ → H) :
    qform n (A + B) x = qform n A x + qform n B x := by
  simp only [qform, Pi.add_apply, Int.cast_add, add_div, add_mul, sum_add_distrib]

theorem qform_sub (n : ℕ) (A B : Table) (x : ℕ → H) :
    qform n (A - B) x = qform n A x - qform n B x := by
  simp only [qform, Pi.sub_apply, Int.cast_sub, sub_div, sub_mul, sum_sub_distrib]

theorem qform_embed {m n : ℕ} {f g : ℕ → ℕ} (h : Selects m n f g)
    (A : Table) (x : ℕ → H) :
    qform n (embed m g A) x = qform m A (fun i => x (f i)) := by
  let F (i a j b : ℕ) := (A a b : ℝ) / treeDen * ⟪x i, x j⟫
  calc
    _ = ∑ i ∈ range n, if g i < m then ∑ j ∈ range n,
          if g j < m then F i (g i) j (g j) else 0 else 0 := by
          apply sum_congr rfl
          intro i _
          split <;> rename_i hi
          · apply sum_congr rfl
            intro j _
            by_cases hj : g j < m <;> simp [embed, hi, hj, F]
          · simp [embed, hi]
    _ = _ := by
      rw [h.sum (fun i a => ∑ j ∈ range n, if g j < m then F i a j (g j) else 0)]
      exact sum_congr rfl fun i _ => h.sum (F (f i) i)

def prevIndex (i : ℕ) := 279 + i

theorem selects_root : Selects 15 555 rootIndex rootSlot := by decide +kernel
theorem selects_keep : Selects 138 417 (slot keepNodes) (slot keepInv) := by decide +kernel
theorem selects_next : Selects 138 417 (slot nextNodes) (slot nextInv) := by decide +kernel
theorem selects_past : Selects 138 417 prevIndex pastIndex := by decide +kernel

theorem selects_sep {n k : ℕ} (h : 3 + 138 * k + 138 ≤ n) :
    Selects 138 n (start k) (localIndex k) := by
  unfold Selects start localIndex
  constructor
  · intro j
    split <;> omega
  · intro i; split <;> omega

theorem qform_sep {n k : ℕ} (h : 3 + 138 * k + 138 ≤ n) (x : ℕ → H) :
    qform n (sep k) x = qform 138 sepNum (fun i => x (start k i)) :=
  qform_embed (selects_sep h) _ _

theorem paired_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n * 3), f i = ∑ a : Fin 3, ∑ r : Fin n, f (3 * r.val + a.val) := by
  rw [sum_range, ← Equiv.sum_comp (finProdFinEquiv (m := n) (n := 3)), Fintype.sum_prod_type,
    Finset.sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun r _ => congrArg f (by
    change a.val + 3 * r.val = _
    omega)

theorem qform_pair (n : ℕ) (A : Table) (x : ℕ → H) :
    qform (n * 3) A x =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
        ((A (3 * i + a) (3 * j + b) : ℝ) / treeDen) *
          ⟪x (3 * i + a), x (3 * j + b)⟫ := by
  simp only [qform, paired_sum]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

end

end Paley.Higher.ResidualTree
