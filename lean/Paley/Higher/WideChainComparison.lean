/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.WideChainBlocks
public import Paley.Higher.Row13SignedPointwise
import all Paley.Higher.LobattoQuadratureBound
import Mathlib.Tactic

/-!
# The twelve-coordinate signed comparison

Apply the same change of basis as for the five inputs in `LobattoQuadratureBound`.
The positive toll on the eight auxiliary coordinates will be discarded after this step.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open scoped Kronecker

noncomputable section

open SignedLines Row13Tree Paley.FreeProb.Rows7To12ModelComparisonsPush
open scoped RealInnerProductSpace

private abbrev RowIndex := Fin 10 × Fin 12

private def firstBlock : Matrix (Fin 12) RowIndex ℝ :=
  (1 : Matrix RowIndex RowIndex ℝ).submatrix (fun i => (0, i)) (Equiv.refl _)

private theorem firstBlock_corner (M : Matrix RowIndex RowIndex ℝ) :
    firstBlock * M * firstBlockᴴ = M.submatrix (fun i => (0, i)) (fun i => (0, i)) := by
  rw [firstBlock, conjTranspose_submatrix, conjTranspose_one, one_submatrix_mul,
    mul_submatrix_one]
  rfl

private theorem firstBlock_embed (T : Matrix (Fin 12) (Fin 12) ℝ) (a b : Fin 10) (i j : Fin 12) :
    (firstBlockᴴ * T * firstBlock) (a, i) (b, j) =
      if a = 0 ∧ b = 0 then T i j else 0 := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [Matrix.mul_apply, firstBlock, Matrix.one_apply, ha, hb, Ne.symm]

private theorem firstBlock_scale :
    firstBlock * (weightsRoot ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) ℝ)) = firstBlock := by
  have hw : lobattoWeight 10 0 = 1 := by decide +kernel
  rw [firstBlock, one_submatrix_mul]
  ext i ⟨a, j⟩
  by_cases ha : a = 0
  · subst a
    simp [weightsRoot, hw, Matrix.one_apply]
  · simp [weightsRoot, Matrix.one_apply, Ne.symm ha]

private def chainIndex : RowIndex ≃ Fin 120 := finProdFinEquiv

private theorem scale_chain (A B T : Square 12) :
    let Q := weightsRoot ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) ℝ)
    Qᴴ * (((1 : Square 10) ⊗ₖ A - lobattoOperator 10 ⊗ₖ B) - firstBlockᴴ * T * firstBlock) * Q =
      (chain A B T).submatrix chainIndex chainIndex := by
  let Q := weightsRoot ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) ℝ)
  have hc : Qᴴ * (firstBlockᴴ * T * firstBlock) * Q = firstBlockᴴ * T *
      firstBlock := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul]
    unfold Q
    rw [firstBlock_scale, Matrix.mul_assoc, firstBlock_scale]
  have hw : weightsRootᴴ = weightsRoot := by
    rw [weightsRoot, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  dsimp only
  rw [Matrix.mul_sub, Matrix.sub_mul, hc, conjTranspose_kronecker, hw,
    conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, weightsRoot_sq, scaled_edges]
  ext ⟨a, i⟩ ⟨b, j⟩
  have hd (a : Fin 10) (i : Fin 12) : (chainIndex (a, i)).val / 12 = a.val := by
    change (i.val + 12 * a.val) / 12 = a.val
    omega
  have hm (a : Fin 10) (i : Fin 12) : (chainIndex (a, i)).val % 12 = i.val := by
    change (i.val + 12 * a.val) % 12 = i.val
    omega
  simp only [Matrix.sub_apply, kronecker_apply, of_apply,
    firstBlock_embed, submatrix_apply, chain, hd, hm, Fin.eta,
    scaledEdge, lobattoWeight, diagonal_apply]
  by_cases hab : a = b
  · subst b
    simp
  · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hz : ¬(a = 0 ∧ b = 0) := fun h => hab (h.1.trans h.2.symm)
    simp only [hab, hne, hz, ↓reduceIte, zero_mul, sub_zero, zero_sub]
    split <;> simp

theorem corner {A B T : Square 12} (ht : T.PosDef) (hs : (chain A B T).PosDef) :
    ((1 : Square 10) ⊗ₖ A - lobattoOperator 10 ⊗ₖ B).PosDef ∧
      (T⁻¹ - (((1 : Square 10) ⊗ₖ A - lobattoOperator 10 ⊗ₖ B)⁻¹).submatrix
        (fun i => (0, i)) (fun i => (0, i))).PosDef := by
  have hu := weightsRoot_unit.kronecker (isUnit_one : IsUnit (1 : Matrix (Fin 12) (Fin 12) ℝ))
  rw [← firstBlock_corner]
  apply signed_inverse_corner firstBlock ht
  apply hu.posDef_star_left_conjugate_iff.mp
  rw [star_eq_conjTranspose, scale_chain]
  exact hs.submatrix chainIndex.injective

theorem pointwise (ho : Paley.FreeProb.Rows6To23.OpenWordCancellationStmt)
    {A B T : Square 12} (ht : T.PosDef) (hs : (chain A B T).PosDef)
    (x : Column 12 (Space ho)) :
    ⟪x, matrixLift T (diagAct (lineAway ho) x)⟫ ≤
      ⟪x, matrixLift A x⟫ - ⟪x, matrixLift B (diagAct (signedMean ho) x)⟫ := by
  obtain ⟨hk, hstrict⟩ := corner ht hs
  have hnode := posDef_at_lobatto_node (lobattoOperator_isHermitian 10) hk
  obtain ⟨i, hi⟩ := lobatto_endpoints.1
  obtain ⟨j, hj⟩ := lobatto_endpoints.2
  have hp := hnode i
  have hm := hnode j
  rw [hi, neg_smul, sub_neg_eq_add] at hp
  rw [hj] at hm
  exact pencil_bound ho ht hm hp hstrict x

end

end Paley.Higher.WideCert
