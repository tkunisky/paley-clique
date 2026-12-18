/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13MoveHistory

import Mathlib.Tactic

/-!
# Interpreting the certified integer matrices on Hilbert vectors

Keep the original indexing by consecutive pairs of coordinates.
The embedding lemma reads a sparse block by its list of selected rows.
In particular no positivity of the separator or history matrices is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

open Cholesky Row13Tree Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → H) : ℝ :=
  ∑ i, ∑ j, A i j * ⟪x i, x j⟫

theorem quad_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Column n H) :
    quad A x = ⟪x, matrixLift A x⟫ := by
  simp only [quad, PiLp.inner_apply, matrixLift, inner_sum,
    real_inner_smul_right]

theorem quad_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef) (x : Fin n → H) :
    0 ≤ quad A x := (quad_inner A (WithLp.toLp 2 x)).symm ▸ matrixLift_pos h (WithLp.toLp 2 x)

def qform (n : ℕ) (A : Table) (x : ℕ → H) :=
  ∑ i ∈ range n, ∑ j ∈ range n, ((A i j : ℝ) / row13Den) * ⟪x i, x j⟫

theorem qform_eq (n : ℕ) (A : Table) (x : ℕ → H) :
    qform n A x = quad (scaled n A row13Den) (fun i => x i) := by
  simp only [qform, sum_range, quad, scaled, Matrix.of_apply]

theorem qform_pos {n : ℕ} {A : Table} (h : (scaled n A row13Den).PosDef) (x : ℕ → H) :
    0 ≤ qform n A x := by rw [qform_eq]; exact quad_pos h.posSemidef _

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

def Selects (m n : ℕ) (f g : ℕ → ℕ) : Prop :=
  (∀ j : Fin m, f j < n ∧ g (f j) = j) ∧
    (∀ i : Fin n, g i < m → f (g i) = i)

instance (m n : ℕ) (f g : ℕ → ℕ) : Decidable (Selects m n f g) := by
  unfold Selects; infer_instance

theorem Selects.sum {m n : ℕ} {f g : ℕ → ℕ} (h : Selects m n f g) (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ range n, if g i < m then F i (g i) else 0) = ∑ j ∈ range m, F (f j) j := by
  rw [← sum_filter]
  refine sum_nbij' g f (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
    (fun j hj => ?_) (fun i hi => ?_) (fun j hj => (h.1 ⟨j, mem_range.mp hj⟩).2)
    (fun i hi => ?_)
  · obtain ⟨hf, he⟩ := h.1 ⟨j, mem_range.mp hj⟩
    exact mem_filter.mpr ⟨mem_range.mpr hf, he.symm ▸ mem_range.mp hj⟩
  · obtain ⟨hi, hg⟩ := mem_filter.mp hi
    exact h.2 ⟨i, mem_range.mp hi⟩ hg
  · obtain ⟨hi, hg⟩ := mem_filter.mp hi
    exact (congrArg (fun j => F j (g i)) (h.2 ⟨i, mem_range.mp hi⟩ hg)).symm

theorem qform_embed {m n : ℕ} {f g : ℕ → ℕ} (h : Selects m n f g)
    (A : Table) (x : ℕ → H) :
    qform n (embed m g A) x = qform m A (fun i => x (f i)) := by
  let F (i a j b : ℕ) := (A a b : ℝ) / row13Den * ⟪x i, x j⟫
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

def readSlot (ix i : ℕ) := ((ix >>> (7 * i)) &&& 127)
def prevIndex (i : ℕ) := 114 + i

theorem selects_root : Selects 10 226 rootIndex rootSlot := by decide +kernel
theorem selects_keep : Selects 56 170 (slot keepNodes) (slot keepInv) := by decide +kernel
theorem selects_next : Selects 56 170 (slot nextNodes) (slot nextInv) := by decide +kernel
theorem selects_past : Selects 56 170 prevIndex pastIndex := by decide +kernel

theorem selects_sep {n k : ℕ} (h : 2 + 56 * k + 56 ≤ n) :
    Selects 56 n (start k) (localIndex k) := by
  unfold Selects start localIndex
  constructor
  · intro j
    split <;> omega
  · intro i; split <;> omega

theorem qform_sep {n k : ℕ} (h : 2 + 56 * k + 56 ≤ n) (x : ℕ → H) :
    qform n (sep k) x = qform 56 sepNum (fun i => x (start k i)) :=
  qform_embed (selects_sep h) _ _

theorem paired_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n * 2), f i = ∑ a : Fin 2, ∑ r : Fin n, f (2 * r.val + a.val) := by
  rw [sum_range, ← Equiv.sum_comp (finProdFinEquiv (m := n) (n := 2)), Fintype.sum_prod_type,
    Finset.sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun r _ => congrArg f (by
    change a.val + 2 * r.val = _
    omega)

theorem qform_pair (n : ℕ) (A : Table) (x : ℕ → H) :
    qform (n * 2) A x =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ i : Fin n, ∑ j : Fin n,
        ((A (2 * i + a) (2 * j + b) : ℝ) / row13Den) *
          ⟪x (2 * i + a), x (2 * j + b)⟫ := by
  simp only [qform, paired_sum]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

end

end Paley.Higher.SignedLines
