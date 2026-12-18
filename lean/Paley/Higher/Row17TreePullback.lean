/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row17TreeGeometry

import Mathlib.Tactic

/-!
Pullback along repeated and missing coordinates
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open Row13Tree (chunks embed)

noncomputable section

open AnchorTree (inBatches batches_sound every_iff)

def pullback (n m : ℕ) (A B : Table) (tags : ℕ) : Bool :=
  inBatches n fun i => every n fun j =>
    decide (A i j = embed m (readIndex tags) B i j)

theorem pullback_pos {m n : ℕ} {A B : Table} {tags : ℕ}
    (he : pullback n m A B tags = true) (hp : (scaled m B treeDen).PosDef) :
    (scaled n A treeDen).PosSemidef := by
  let g := readIndex tags
  let X : Matrix (Fin n) (Fin m) ℝ := of fun i j =>
    if h : g i < m then (if (⟨g i,h⟩ : Fin m) = j then 1 else 0) else 0
  have h := batches_sound he
  simp only [every_iff, decide_eq_true_eq] at h
  have hx : scaled n A treeDen = X * scaled m B treeDen * Xᴴ := by
    ext i j
    have hi := h i i.isLt j j.isLt
    change A i j = embed m g B i j at hi
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    by_cases hi' : g i < m <;> by_cases hj' : g j < m <;>
      simp [X, scaled, hi, embed, hi', hj']
  rw [hx]
  exact hp.posSemidef.mul_mul_conjTranspose_same X

end

end Paley.Higher.ExchangeTree
