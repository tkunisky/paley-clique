/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Paley.Tree.FiniteFaceTest

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix tests for one and two clique weights

Finite real quadratic forms for `lem:projection`, `cor:matrix`, `lem:copies` and `eq:outer`
of the December 12 paper. The compression bounds are inputs to the projection argument.
The certificate checks here concern scalar parameters and the two constant weight matrices.
-/

open Matrix

public section

namespace Paley.Tree

section Precision

/-- The precision in `cor:matrix`, after expanding the row product.
The tree relation is the only algebraic constraint on the two pair kernels. -/
theorem tree_precision_reduction {E : Type*} [Ring E] [Algebra ℝ E]
    (X B₀ B₁ : E) (hX : X * X = (1 / 4 : ℝ) • (1 : E) + B₀)
    (b lam γ η u m₀ m₁ m₂ : ℝ) (hr : 1 + η ^ 2 * m₀ ≠ 0) :
    let B := fun s : ℝ => (1 - s) • B₀ + s • B₁
    let D₀ := B b + lam • X
    let D₁ := (γ / 2) • (1 : E) + η • X
    let r := 1 + η ^ 2 * m₀
    let b' := b / r
    let lam' := (lam + η * (γ * m₀ + 2 * m₁)) / r
    let z' := (u - m₂ - γ * m₁ - (γ ^ 2 + η ^ 2) * m₀ / 4) / r
    u • (1 : E) - D₀ - (m₂ • (1 : E) + (2 * m₁) • D₁ + m₀ • (D₁ * D₁)) =
      r • (z' • (1 : E) - B b' - lam' • X) := by
  dsimp only
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hX]
  match_scalars <;> simp only [mul_neg, mul_sub, mul_div_cancel₀ _ hr] <;> ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conjugation by the exchange matrix swaps both pairs of blocks. -/
theorem tree_exchange_blocks (A B C D : Matrix ι ι ℝ) :
    let J := fromBlocks (0 : Matrix ι ι ℝ) 1 1 0
    J * fromBlocks A B C D * J = fromBlocks D C B A := by
  simp [fromBlocks_multiply]

/-- Multiplying out the exchanged coefficient matrix `JMJ` against `F = (I,D)`. -/
theorem tree_exchange_row (D : Matrix ι ι ℝ) (hD : Dᵀ = D) (m₀ m₁ m₂ : ℝ) :
    let F := fromCols (1 : Matrix ι ι ℝ) D
    F * fromBlocks (m₂ • (1 : Matrix ι ι ℝ)) (m₁ • (1 : Matrix ι ι ℝ))
        (m₁ • (1 : Matrix ι ι ℝ)) (m₀ • (1 : Matrix ι ι ℝ)) * Fᵀ =
      m₂ • (1 : Matrix ι ι ℝ) + (2 * m₁) • D + m₀ • (D * D) := by
  dsimp only
  rw [transpose_fromCols, transpose_one, hD, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul]
  module

/-- Cancel the common precision term in the conclusion of the two-projection test
with `G = JZ - JMJ`. Here `C` stands for the exchanged matrix `JMJ`. -/
theorem tree_matrix_test (D₀ D₁ Z : Matrix ι ι ℝ) (hD : D₁ᵀ = D₁)
    (C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (u : ℝ) :
    let F := fromCols (1 : Matrix ι ι ℝ) D₁
    let G := fromBlocks 0 Z Z 0 - C
    (∀ v, v ⬝ᵥ (F * G * Fᵀ) *ᵥ v ≤
      v ⬝ᵥ (u • (1 : Matrix ι ι ℝ) - D₀ - F * C * Fᵀ) *ᵥ v) →
    ∀ v, v ⬝ᵥ (D₀ + Z * D₁ + D₁ * Z) *ᵥ v ≤ u * (v ⬝ᵥ v) := by
  intro F G h v
  have he : F * fromBlocks 0 Z Z 0 * Fᵀ = D₁ * Z + Z * D₁ := by
    unfold F
    rw [transpose_fromCols, transpose_one, hD, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp
  have hv := h v
  rw [show G = fromBlocks 0 Z Z 0 - C from rfl, Matrix.mul_sub, Matrix.sub_mul, he] at hv
  simp only [sub_mulVec, dotProduct_sub, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul] at hv ⊢
  linarith

end Precision

section Projections

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem symm_dot (A : Matrix ι ι ℝ) (hA : Aᵀ = A) (x y : ι → ℝ) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  simpa only [hA] using dotProduct_transpose_mulVec A x y

variable [DecidableEq κ]

private theorem projected_energy {M R P : Matrix κ κ ℝ}
    (hMR : M * R = 1) (hP : Pᵀ = P) (hPP : P * P = P) (hPM : P * M = M * P)
    (v : κ → ℝ) :
    let w := P *ᵥ R *ᵥ v
    P *ᵥ w = w ∧ w ⬝ᵥ M *ᵥ w = v ⬝ᵥ w := by
  intro w
  have hw : P *ᵥ w = w := by
    unfold w
    rw [mulVec_mulVec _ P P, hPP]
  have hMw : M *ᵥ w = P *ᵥ v := by
    unfold w
    rw [mulVec_mulVec _ M P, ← hPM, ← mulVec_mulVec, mulVec_mulVec v, hMR, one_mulVec]
  exact ⟨hw, by rw [hMw, symm_dot P hP, hw]⟩

/-- First compression argument of `lem:projection`. Completing the square for `A` at
`x - L F P R Fᵀ x` suffices. Here `L` and `R` are right inverses of `A` and `M`. -/
theorem projection_contraction [DecidableEq ι] {A L : Matrix ι ι ℝ}
    {M R P : Matrix κ κ ℝ} {F : Matrix ι κ ℝ}
    (hA : Aᵀ = A) (hpos : ∀ x, 0 ≤ x ⬝ᵥ A *ᵥ x) (hAL : A * L = 1)
    (hMR : M * R = 1) (hP : Pᵀ = P) (hPP : P * P = P) (hPM : P * M = M * P)
    (hcomp : ∀ w, P *ᵥ w = w → w ⬝ᵥ Fᵀ *ᵥ L *ᵥ F *ᵥ w ≤ w ⬝ᵥ M *ᵥ w)
    (x : ι → ℝ) :
    x ⬝ᵥ (F * P * R * Fᵀ) *ᵥ x ≤ x ⬝ᵥ A *ᵥ x := by
  let w := P *ᵥ R *ᵥ Fᵀ *ᵥ x
  let y := L *ᵥ F *ᵥ w
  obtain ⟨hw, he⟩ := projected_energy hMR hP hPP hPM (Fᵀ *ᵥ x)
  have hbound := hcomp w hw
  rw [he, dotProduct_transpose_mulVec, dotProduct_comm (Fᵀ *ᵥ x),
    dotProduct_transpose_mulVec] at hbound
  have hAy : A *ᵥ y = F *ᵥ w := by
    unfold y
    rw [mulVec_mulVec _ A L, hAL, one_mulVec]
  have hs := hpos (x - y)
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, symm_dot A hA y x, hAy] at hs
  simp only [← mulVec_mulVec]
  change x ⬝ᵥ F *ᵥ w ≤ _
  change y ⬝ᵥ F *ᵥ w ≤ x ⬝ᵥ F *ᵥ w at hbound
  linarith

/-- The second projection gives `G ≤ P₁ R` because the excess projection onto the
vacuum contributes a nonnegative energy. -/
theorem second_projection_le {M R G P₁ P₂ V : Matrix κ κ ℝ}
    (hMR : M * R = 1) (hM : ∀ x, 0 ≤ x ⬝ᵥ M *ᵥ x)
    (hsum : P₁ + P₂ = 1 + V) (hV : Vᵀ = V) (hVV : V * V = V) (hVM : V * M = M * V)
    (h₂ : ∀ x, x ⬝ᵥ (P₂ * R) *ᵥ x ≤ x ⬝ᵥ (R - G) *ᵥ x) (v : κ → ℝ) :
    v ⬝ᵥ G *ᵥ v ≤ v ⬝ᵥ (P₁ * R) *ᵥ v := by
  have hv := hM (V *ᵥ R *ᵥ v)
  rw [(projected_energy hMR hV hVV hVM v).2, mulVec_mulVec] at hv
  have he := congrArg (fun T => v ⬝ᵥ (T * R) *ᵥ v) hsum
  simp only [Matrix.add_mul, Matrix.one_mul, add_mulVec, dotProduct_add] at he
  have h := h₂ v
  rw [sub_mulVec, dotProduct_sub] at h
  linarith

/-- The finite two-projections lemma. The two compressed inverse bounds correspond to
the two trace tests in the free product. -/
theorem two_projections [DecidableEq ι] {A L : Matrix ι ι ℝ} {F : Matrix ι κ ℝ}
    {M R G T P₁ P₂ V : Matrix κ κ ℝ}
    (hA : Aᵀ = A) (hpos : ∀ x, 0 ≤ x ⬝ᵥ A *ᵥ x) (hAL : A * L = 1)
    (hMR : M * R = 1) (hM : ∀ x, 0 ≤ x ⬝ᵥ M *ᵥ x)
    (hB : (R - G)ᵀ = R - G) (hBpos : ∀ v, 0 ≤ v ⬝ᵥ (R - G) *ᵥ v)
    (hBT : (R - G) * T = 1)
    (h₁ : P₁ᵀ = P₁) (hi₁ : P₁ * P₁ = P₁) (hc₁ : P₁ * M = M * P₁)
    (h₂ : P₂ᵀ = P₂) (hi₂ : P₂ * P₂ = P₂) (hc₂ : P₂ * M = M * P₂)
    (hsum : P₁ + P₂ = 1 + V) (hV : Vᵀ = V) (hVV : V * V = V)
    (ht₁ : ∀ w, P₁ *ᵥ w = w → w ⬝ᵥ Fᵀ *ᵥ L *ᵥ F *ᵥ w ≤ w ⬝ᵥ M *ᵥ w)
    (ht₂ : ∀ w, P₂ *ᵥ w = w → w ⬝ᵥ T *ᵥ w ≤ w ⬝ᵥ M *ᵥ w)
    (x : ι → ℝ) :
    x ⬝ᵥ (F * G * Fᵀ) *ᵥ x ≤ x ⬝ᵥ A *ᵥ x := by
  have hVM : V * M = M * V := by
    rw [show V = (P₁ + P₂) - 1 by rw [hsum, add_sub_cancel_left]]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, hc₁, hc₂,
      Matrix.one_mul, Matrix.mul_one]
  have hsecond := projection_contraction (F := 1) hB hBpos hBT hMR h₂ hi₂ hc₂
    (by simpa only [transpose_one, one_mulVec] using ht₂)
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one] at hsecond
  have hg := second_projection_le hMR hM hsum hV hVV hVM hsecond (Fᵀ *ᵥ x)
  refine le_trans ?_ (projection_contraction hA hpos hAL hMR h₁ hi₁ hc₁ ht₁ x)
  simp only [← mulVec_mulVec, dotProduct_mulVec x F, ← mulVec_transpose] at hg ⊢
  exact hg

end Projections

noncomputable section

section Blocks

/-- A block matrix in source-major order, with the two weights adjacent in each source. -/
@[expose] def twoCopiesBlock (A B C D : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![A 0 0, A 0 1, B 0 0, B 0 1;
     A 1 0, A 1 1, B 1 0, B 1 1;
     C 0 0, C 0 1, D 0 0, D 0 1;
     C 1 0, C 1 1, D 1 0, D 1 1]

/-- Kronecker product with row and column indices flattened in lexicographic order. -/
@[expose] def twoCopiesTensor (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  twoCopiesBlock (A 0 0 • B) (A 0 1 • B) (A 1 0 • B) (A 1 1 • B)

/-- Entry formula for the flattened Kronecker product. -/
theorem twoCopiesTensor_apply (A B : Matrix (Fin 2) (Fin 2) ℝ) (i j k l : Fin 2) :
    let idx : Fin 2 → Fin 2 → Fin 4 := ![![0, 1], ![2, 3]]
    twoCopiesTensor A B (idx i k) (idx j l) = A i j * B k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl

/-- Rounded lower-edge precision of `lem:copies`. -/
@[expose] def twoCopiesRminus : Matrix (Fin 2) (Fin 2) ℝ :=
  !![121525 / 100000, 0; 0, 56457 / 10000]

/-- The sum of the two tensor precisions in `lem:copies`. -/
@[expose] def twoCopiesR (Rplus P N : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  twoCopiesTensor Rplus P + twoCopiesTensor twoCopiesRminus N

/-- The matrix of the two tree energies on clique-supported inputs. -/
@[expose] def twoCopiesH (z lam : ℝ) (P N : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  twoCopiesBlock ((z + 1 / 4) • P + N) ((-lam / 2) • P) ((-lam / 2) • P) (N - P)

/-- All four blocks of the common coefficient `R - H₀` used in both outer tests. -/
theorem twoCopies_precision_blocks (A P N : Matrix (Fin 2) (Fin 2) ℝ) (z lam : ℝ) :
    twoCopiesR A P N - twoCopiesH z lam P N =
      twoCopiesBlock ((A 0 0 - z - 1 / 4) • P + (121525 / 100000 - 1 : ℝ) • N)
        ((A 0 1 + lam / 2) • P) ((A 1 0 + lam / 2) • P)
        ((A 1 1 + 1) • P + (56457 / 10000 - 1 : ℝ) • N) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoCopiesR, twoCopiesTensor, twoCopiesRminus, twoCopiesH, twoCopiesBlock] <;> ring

/-- The outer operator, with `S` denoting the inverse of `Q`. -/
@[expose] def twoCopiesG {ι : Type*} [Fintype ι] (R S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  R - R * S * R

/-- Interior embedding of the two coordinates `(1,m)`. -/
@[expose] def twoCopiesW (c t : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 0; t - c, 0; c, 0; 0, c]

/-- Exterior embedding of `(w,w')`. -/
@[expose] def twoCopiesY : Matrix (Fin 4) (Fin 2) ℝ :=
  !![0, 0; 0, 0; 1, 0; 0, 1]

/-- The affine function of the local vertex value in `thm:two`. -/
@[expose] def twoCopiesKScalar (c α p₀ a x t : ℝ) : ℝ :=
  a * (1 - c ^ 2 + 3 * c * (t - c)) / 4 + x * (1 - c ^ 2) * (t - c) / 2 - α * (t - c) - p₀

/-- Interior correction in `eq:outer`. -/
@[expose] def twoCopiesK (c α p₀ a x y h t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let cross := (-y + (3 * c * x / 2 - h) * (t - c)) / 2
  !![twoCopiesKScalar c α p₀ a x t + y * (t - c), cross; cross, h]

/-- Exterior correction, subtracted in the second block test. -/
@[expose] def twoCopiesB (a β x t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a + β * t, x; x, 0]

/-- The inverse of `R-G` in the second projection argument is `M Q M`. -/
theorem twoCopies_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R M Q S : Matrix ι ι ℝ} (hRM : R * M = 1) (hSQ : S * Q = 1) :
    (R - twoCopiesG R S) * (M * Q * M) = 1 := by
  rw [twoCopiesG, sub_sub_cancel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ R M,
    hRM, Matrix.mul_one, Matrix.mul_assoc R S Q, hSQ, Matrix.mul_one, hRM]

/-- Second compression in `lem:copies`. A bound on the compression of `Q` suffices
to bound `G`, by completing the square in the `Q` form. -/
theorem twoCopiesG_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R Q S P : Matrix ι ι ℝ}
    (hR : Rᵀ = R) (hQ : Qᵀ = Q) (hpos : ∀ x, 0 ≤ x ⬝ᵥ Q *ᵥ x) (hQS : Q * S = 1)
    (hP : Pᵀ = P) (hPP : P * P = P) (hPR : P * R = R * P)
    (ht : ∀ w, P *ᵥ w = w → w ⬝ᵥ Q *ᵥ w ≤ w ⬝ᵥ R *ᵥ w) (v : ι → ℝ) :
    v ⬝ᵥ (P * R) *ᵥ v ≤ v ⬝ᵥ (R - twoCopiesG R S) *ᵥ v := by
  let y := S *ᵥ R *ᵥ v
  have hQy : Q *ᵥ y = R *ᵥ v := by
    unfold y
    rw [mulVec_mulVec _ Q S, hQS, one_mulVec]
  have hp := ht (P *ᵥ v) (by rw [mulVec_mulVec, hPP])
  rw [mulVec_mulVec v R P, ← hPR, ← mulVec_mulVec, symm_dot P hP (P *ᵥ v),
    mulVec_mulVec v P P, hPP, dotProduct_comm (R *ᵥ v)] at hp
  have hs := hpos (y - P *ᵥ v)
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, symm_dot Q hQ y (P *ᵥ v),
    hQy] at hs
  rw [twoCopiesG, sub_sub_cancel, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    symm_dot P hP, dotProduct_comm (R *ᵥ v), symm_dot R hR v]
  change (P *ᵥ v) ⬝ᵥ R *ᵥ v ≤ y ⬝ᵥ R *ᵥ v
  linarith

/-- The interior row of the stacked test vector. -/
theorem twoCopiesW_mulVec (c t m : ℝ) :
    twoCopiesW c t *ᵥ ![1, m] = ![1, t - c, c, c * m] := by
  ext i
  fin_cases i <;> simp [twoCopiesW, mulVec, dotProduct, Fin.sum_univ_two]

/-- The exterior row of the stacked test vector. -/
theorem twoCopiesY_mulVec (w w' : ℝ) :
    twoCopiesY *ᵥ ![w, w'] = ![0, 0, w, w'] := by
  ext i
  fin_cases i <;> simp [twoCopiesY, mulVec, dotProduct, Fin.sum_univ_two]

/-- Pointwise quadratic form for the interior matrix, ready to average with
`E[D] = E[m]` and `E[mD] = E[m²]`. -/
theorem twoCopiesK_quad (c α p₀ a x y h t m : ℝ) :
    ![1, m] ⬝ᵥ twoCopiesK c α p₀ a x y h t *ᵥ ![1, m] =
      twoCopiesKScalar c α p₀ a x t + y * (t - c - m) +
        (3 * c * x / 2 - h) * (m * (t - c)) + h * m ^ 2 := by
  rw [← twoWeight_interior_quad_identity]
  simp [twoCopiesK, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Pointwise quadratic form for the exterior matrix. -/
theorem twoCopiesB_quad (a β x t w w' : ℝ) :
    ![w, w'] ⬝ᵥ twoCopiesB a β x t *ᵥ ![w, w'] =
      a * w ^ 2 + β * (t * w ^ 2) + 2 * x * (w * w') := by
  simp [twoCopiesB, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The lower right block of the interior test, using `W = (L; cI)`. -/
theorem twoCopies_interior_block (A B C D K : Matrix (Fin 2) (Fin 2) ℝ) (c t : ℝ) :
    let W := twoCopiesW c t
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; t - c, 0]
    Wᵀ * twoCopiesBlock A B C D * W + K =
      Lᵀ * A * L + c • (Lᵀ * B + C * L) + c ^ 2 • D + K := by
  dsimp only
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoCopiesW, twoCopiesBlock, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;>
    ring

/-- Restriction of the tree energy to the two exterior coordinates. -/
theorem twoCopiesY_H (z lam : ℝ) (P N : Matrix (Fin 2) (Fin 2) ℝ) :
    twoCopiesYᵀ * twoCopiesH z lam P N * twoCopiesY = N - P := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoCopiesY, twoCopiesH, twoCopiesBlock, Matrix.mul_apply, Fin.sum_univ_four]

/-- The lower right block of the exterior test in the coordinates of `five.json`. -/
theorem twoCopies_exterior_block (R : Matrix (Fin 4) (Fin 4) ℝ)
    (P N : Matrix (Fin 2) (Fin 2) ℝ) (z lam a β x t : ℝ) :
    twoCopiesYᵀ * (R - twoCopiesH z lam P N) * twoCopiesY - twoCopiesB a β x t =
      R.submatrix ![2, 3] ![2, 3] + (P - N) - twoCopiesB a β x t := by
  congr 1
  rw [Matrix.mul_sub, Matrix.sub_mul, twoCopiesY_H, sub_eq_add_neg, neg_sub]
  congr 1
  ext i j
  rw [Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [twoCopiesY, Matrix.mul_apply, Fin.sum_univ_four]

end Blocks

section Clique

/-- Stack two weights and their images under `X` at one vertex. -/
@[expose] def twoCopiesRow (v w : Fin 2 → ℝ) : Fin 4 → ℝ := ![v 0, v 1, w 0, w 1]

/-- Expand the four-coordinate form in the two weight indices. -/
theorem twoCopiesBlock_quad (A B C D : Matrix (Fin 2) (Fin 2) ℝ) (v w : Fin 2 → ℝ) :
    twoCopiesRow v w ⬝ᵥ twoCopiesBlock A B C D *ᵥ twoCopiesRow v w =
      ∑ i, ∑ j, (A i j * (v i * v j) + B i j * (v i * w j) +
        C i j * (w i * v j) + D i j * (w i * w j)) := by
  simp [twoCopiesRow, twoCopiesBlock, dotProduct, mulVec, Fin.sum_univ_two, Fin.sum_univ_four]
  ring

variable {ι : Type*} [Fintype ι]

private theorem block_trace (A B C D : Matrix (Fin 2) (Fin 2) ℝ) (v w : Fin 2 → ι → ℝ) :
    let u := fun s => twoCopiesRow (fun i => v i s) (fun i => w i s)
    ∑ s, u s ⬝ᵥ twoCopiesBlock A B C D *ᵥ u s =
      ∑ i, ∑ j, (A i j * (v i ⬝ᵥ v j) + B i j * (v i ⬝ᵥ w j) +
        C i j * (w i ⬝ᵥ v j) + D i j * (w i ⬝ᵥ w j)) := by
  dsimp only
  simp_rw [twoCopiesBlock_quad]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct]

variable [DecidableEq ι]

/-- Exact clique identity behind `eq:twocol`. For the two columns `v`, the restrictions
of the pair kernels agree, including their mixed entry. The left side sums over all rows,
including the exterior rows of `Xv`. -/
theorem twoCopiesH_quad (X B₀ B₁ : Matrix ι ι ℝ) (hX : Xᵀ = X)
    (hsq : X * X = (1 / 4 : ℝ) • (1 : Matrix ι ι ℝ) + B₀)
    (v : Fin 2 → ι → ℝ) (hpair : ∀ i j, v i ⬝ᵥ B₁ *ᵥ v j = v i ⬝ᵥ B₀ *ᵥ v j)
    (P N : Matrix (Fin 2) (Fin 2) ℝ) (b z lam : ℝ) :
    let Aplus := z • (1 : Matrix ι ι ℝ) - ((1 - b) • B₀ + b • B₁) - lam • X
    let Aminus := 1 + X * X
    let u := fun s => twoCopiesRow (fun i => v i s) (fun i => (X *ᵥ v i) s)
    ∑ s, u s ⬝ᵥ twoCopiesH z lam P N *ᵥ u s =
      ∑ i, ∑ j, (P i j * (v i ⬝ᵥ Aplus *ᵥ v j) + N i j * (v i ⬝ᵥ Aminus *ᵥ v j)) := by
  dsimp only [twoCopiesH]
  rw [block_trace _ _ _ _ v (fun i => X *ᵥ v i)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hmove (y : ι → ℝ) : (X *ᵥ v i) ⬝ᵥ y = v i ⬝ᵥ X *ᵥ y := by
    rw [dotProduct_comm, symm_dot X hX]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hmove,
    mulVec_mulVec, hsq, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, hpair]
  ring

/-- Finite form of `eq:twocol`. Apply the two-copy operator bound to the chosen
columns, then subtract the equal tree energy row by row. -/
theorem twoCopies_twocol (X B₀ B₁ : Matrix ι ι ℝ) (hX : Xᵀ = X)
    (hsq : X * X = (1 / 4 : ℝ) • (1 : Matrix ι ι ℝ) + B₀)
    (v : Fin 2 → ι → ℝ) (hpair : ∀ i j, v i ⬝ᵥ B₁ *ᵥ v j = v i ⬝ᵥ B₀ *ᵥ v j)
    (P N : Matrix (Fin 2) (Fin 2) ℝ) (b z lam : ℝ) (G : ι → Matrix (Fin 4) (Fin 4) ℝ) :
    let Aplus := z • (1 : Matrix ι ι ℝ) - ((1 - b) • B₀ + b • B₁) - lam • X
    let Aminus := 1 + X * X
    let u := fun s => twoCopiesRow (fun i => v i s) (fun i => (X *ᵥ v i) s)
    (∑ s, u s ⬝ᵥ G s *ᵥ u s) ≤
      ∑ i, ∑ j, (P i j * (v i ⬝ᵥ Aplus *ᵥ v j) + N i j * (v i ⬝ᵥ Aminus *ᵥ v j)) →
    ∑ s, u s ⬝ᵥ (G s - twoCopiesH z lam P N) *ᵥ u s ≤ 0 := by
  intro Aplus Aminus u h
  simp only [sub_mulVec, dotProduct_sub, Finset.sum_sub_distrib, sub_nonpos]
  exact h.trans_eq (twoCopiesH_quad X B₀ B₁ hX hsq v hpair P N b z lam).symm

/-- The two exterior moments in `eq:ww`. The full moments use the face identities for
`X² = I/4 + B₀`. The interior contributions are `c²` and `c² E[m]`. -/
theorem twoCopies_exterior_moments {c d J ww ww' : ℝ}
    (hfull : c ^ 2 + ww = 1 / 4 + 3 * c * (c + d) / 4)
    (hmixed : c ^ 2 * d + ww' = d / 4 + 3 * c * (c * d + J) / 4) :
    ww = (1 - c ^ 2 + 3 * c * d) / 4 ∧ ww' = (1 - c ^ 2) * d / 4 + 3 * c * J / 4 := by
  constructor <;> linarith

end Clique

section Outer

/-- The six by six matrix in `eq:outer`, partitioned after the first four rows. -/
@[expose] def twoCopiesOuter (Q R H : Matrix (Fin 4) (Fin 4) ℝ)
    (J : Matrix (Fin 4) (Fin 2) ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ :=
  fromBlocks Q (R * J) (Jᵀ * R) (Jᵀ * (R - H) * J + K)

/-- The two cross terms in the outer block test agree. -/
theorem twoCopiesOuter_quad {Q R H : Matrix (Fin 4) (Fin 4) ℝ}
    {J : Matrix (Fin 4) (Fin 2) ℝ} {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : Rᵀ = R) (y : Fin 4 → ℝ) (x : Fin 2 → ℝ) :
    Sum.elim y x ⬝ᵥ twoCopiesOuter Q R H J K *ᵥ Sum.elim y x =
      y ⬝ᵥ Q *ᵥ y + 2 * (y ⬝ᵥ (R * J) *ᵥ x) + x ⬝ᵥ (Jᵀ * (R - H) * J + K) *ᵥ x := by
  rw [twoCopiesOuter, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  have h : Jᵀ * R = (R * J)ᵀ := by rw [transpose_mul, hR]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, h,
    dotProduct_transpose_mulVec]
  ring

/-- Schur elimination for either choice of `(J,K)` in `eq:outer`, with `S = Q⁻¹`. -/
theorem twoCopies_outer_schur {Q S R H : Matrix (Fin 4) (Fin 4) ℝ}
    {J : Matrix (Fin 4) (Fin 2) ℝ} {K : Matrix (Fin 2) (Fin 2) ℝ} {ε : ℝ}
    (hR : Rᵀ = R) (hQS : Q * S = 1)
    (htest : ∀ y x, ε * (x ⬝ᵥ x) ≤
      Sum.elim y x ⬝ᵥ twoCopiesOuter Q R H J K *ᵥ Sum.elim y x)
    (x : Fin 2 → ℝ) :
    ε * (x ⬝ᵥ x) ≤ (J *ᵥ x) ⬝ᵥ (twoCopiesG R S - H) *ᵥ J *ᵥ x + x ⬝ᵥ K *ᵥ x := by
  let v := J *ᵥ x
  let y := -(S *ᵥ R *ᵥ v)
  have hsolve : Q *ᵥ y = -((R * J) *ᵥ x) := by
    unfold y v
    rw [mulVec_neg, mulVec_mulVec _ Q S, hQS, one_mulVec, mulVec_mulVec]
  simp_rw [twoCopiesOuter_quad hR] at htest
  have hs := blockSchur_quad_ge htest hsolve
  rw [← mulVec_mulVec, symm_dot R hR, add_mulVec, dotProduct_add, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm _ (J *ᵥ x)] at hs
  simp only [y, v, mulVec_neg, dotProduct_neg, twoCopiesG, sub_mulVec, dotProduct_sub,
    ← mulVec_mulVec] at hs ⊢
  linarith

/-- Interior Schur bound at `(1,m)`. Its error term is at least `ε` when `ε ≥ 0`. -/
theorem twoCopies_interior_schur {Q S R H : Matrix (Fin 4) (Fin 4) ℝ}
    {ε c α p₀ a x y h t : ℝ} (hR : Rᵀ = R) (hQS : Q * S = 1)
    (htest : ∀ v u, ε * (u ⬝ᵥ u) ≤ Sum.elim v u ⬝ᵥ
      twoCopiesOuter Q R H (twoCopiesW c t) (twoCopiesK c α p₀ a x y h t) *ᵥ Sum.elim v u)
    (m : ℝ) :
    let w := ![1, t - c, c, c * m]
    ε * (1 + m ^ 2) - (twoCopiesKScalar c α p₀ a x t + y * (t - c - m) +
      (3 * c * x / 2 - h) * (m * (t - c)) + h * m ^ 2) ≤
      w ⬝ᵥ (twoCopiesG R S - H) *ᵥ w := by
  have hs := twoCopies_outer_schur hR hQS htest ![1, m]
  rw [twoCopiesW_mulVec, twoCopiesK_quad,
    show ![1, m] ⬝ᵥ ![1, m] = 1 + m ^ 2 by simp [dotProduct, Fin.sum_univ_two, sq]] at hs
  exact sub_le_iff_le_add.mpr hs

/-- Exterior Schur bound on the two remaining coordinates. -/
theorem twoCopies_exterior_schur {Q S R H : Matrix (Fin 4) (Fin 4) ℝ}
    {ε a β x t : ℝ} (hR : Rᵀ = R) (hQS : Q * S = 1)
    (htest : ∀ v u, ε * (u ⬝ᵥ u) ≤ Sum.elim v u ⬝ᵥ
      twoCopiesOuter Q R H twoCopiesY (-twoCopiesB a β x t) *ᵥ Sum.elim v u)
    (w w' : ℝ) :
    let z := ![0, 0, w, w']
    ε * (w ^ 2 + w' ^ 2) + (a * w ^ 2 + β * (t * w ^ 2) + 2 * x * (w * w')) ≤
      z ⬝ᵥ (twoCopiesG R S - H) *ᵥ z := by
  have hs := twoCopies_outer_schur hR hQS htest ![w, w']
  rw [twoCopiesY_mulVec, neg_mulVec, dotProduct_neg, twoCopiesB_quad, ← sub_eq_add_neg,
    show ![w, w'] ⬝ᵥ ![w, w'] = w ^ 2 + w' ^ 2 by simp [dotProduct, Fin.sum_univ_two, sq]] at hs
  exact le_sub_iff_add_le.mp hs

/-- Averaging the interior correction eliminates `y` and `h` exactly. -/
theorem twoCopiesK_mean {ι : Type*} (E : (ι → ℝ) →ₗ[ℝ] ℝ) (t m : ι → ℝ)
    (c α p₀ a x y h d J : ℝ) (hOne : E 1 = 1)
    (hD : E (fun i => t i - c) = d) (hm : E m = d)
    (hmD : E (fun i => m i * (t i - c)) = J) (hmm : E (fun i => m i ^ 2) = J) :
    E (fun i => ![1, m i] ⬝ᵥ twoCopiesK c α p₀ a x y h (t i) *ᵥ ![1, m i]) =
      a * (1 - c ^ 2 + 3 * c * d) / 4 + x * (1 - c ^ 2) * d / 2 - α * d - p₀ +
        3 * c * x * J / 2 := by
  let D := fun i => t i - c
  have he :
      (fun i => ![1, m i] ⬝ᵥ twoCopiesK c α p₀ a x y h (t i) *ᵥ ![1, m i]) =
      (a * (1 - c ^ 2) / 4 - p₀) • (1 : ι → ℝ) +
        (a * 3 * c / 4 + x * (1 - c ^ 2) / 2 - α) • D + y • (D - m) +
        (3 * c * x / 2 - h) • (fun i => m i * (t i - c)) + h • (fun i => m i ^ 2) := by
    funext i
    simp only [twoCopiesK_quad, twoCopiesKScalar, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, D]
    ring
  rw [he]
  simp only [map_add, map_smul, map_sub, smul_eq_mul, hOne, D, hD, hm, hmD, hmm]
  ring

end Outer

section Certificates

/-- The degree-eight witness in `0248/certificate_fibers_degree8.json`, using the
slightly larger upper edge printed in `thm:refined`. -/
theorem refined_forcing_margin_gt :
    let c : ℝ := 66195 / 100000
    let lam : ℝ := 2088649287 / 500000000000
    let γ : ℝ := 712725187 / 100000000000
    let η : ℝ := 61284508619 / 1000000000000
    let κ : ℝ := 14862 / 10000
    let u : ℝ := 370699345201 / 1000000000000
    1 / 100000 < (3 / 4 + 2 * (η / κ)) * c ^ 2 + (lam + γ / κ) * c - u := by
  norm_num

/-- Exact sign and edge checks for the same outer certificate. -/
theorem refined_parameters :
    let m₀ : ℝ := 4309034766297 / 1000000000000
    let m₁ : ℝ := 6179625943 / 200000000000
    let m₂ : ℝ := 763914401 / 125000000000
    0 < m₀ ∧ m₁ ^ 2 < m₀ * m₂ ∧
      (926748363 / 2500000000 : ℝ) < 370699345201 / 1000000000000 := by
  norm_num

/-- Exact parameters in `0452/five.json`, with the prescribed increase of `p₀`.
The first inequality checks the loss coefficient in the exterior mean bound. -/
theorem twoCopies_five_parameters :
    let c : ℝ := 5 / 8
    let α : ℝ := 6124778533536062 / 10000000000000000
    let p₀ : ℝ := 3734198301219027 / 10000000000000000000 + 1 / 10000000
    let β : ℝ := 7720831598971388 / 100000000000000000
    let L : ℝ := 38 / 100
    c * (4 - c ^ 2) / 16 < L ^ 2 ∧ 0 < p₀ ∧ 0 < β ∧
      (L * β / 2) ^ 2 < p₀ * (α - 3 * c * β / 4) := by
  norm_num

/-- The final scalar implication of `thm:two` with all seven entries of `pars` fixed.
The hypotheses are the face moments, exterior mean and averaged Schur inequalities. -/
theorem twoCopies_five_contradiction {ι : Type*} (E : (ι → ℝ) →ₗ[ℝ] ℝ)
    (t m : ι → ℝ) (d J W₀ Eext Eint ε : ℝ) :
    let c : ℝ := 5 / 8
    let α : ℝ := 6124778533536062 / 10000000000000000
    let p₀ : ℝ := 3734198301219027 / 10000000000000000000 + 1 / 10000000
    let a : ℝ := 9779282588189993 / 10000000000000000
    let β : ℝ := 7720831598971388 / 100000000000000000
    let x : ℝ := 259688208983558 / 1000000000000000
    let y : ℝ := 21724555746525415 / 100000000000000000
    let h : ℝ := 26985940131055475 / 100000000000000000
    E 1 = 1 → E (fun i => t i - c) = d → E m = d →
    E (fun i => m i * (t i - c)) = J → E (fun i => m i ^ 2) = J →
    0 ≤ d → 0 < ε → -3 * c * d / 4 - 38 / 100 * Real.sqrt d ≤ W₀ →
    a * ((1 - c ^ 2 + 3 * c * d) / 4) + β * W₀ +
      2 * x * ((1 - c ^ 2) * d / 4 + 3 * c * J / 4) ≤ Eext →
    -E (fun i => ![1, m i] ⬝ᵥ twoCopiesK c α p₀ a x y h (t i) *ᵥ ![1, m i]) + ε ≤ Eint →
    Eext + Eint ≤ 0 → False := by
  intro c α p₀ a β x y h hOne hD hm hmD hmm hd hε hmean hext hint htotal
  obtain ⟨_, hp, hβ, hdisc⟩ := twoCopies_five_parameters
  rw [twoCopiesK_mean E t m c α p₀ a x y h d J hOne hD hm hmD hmm] at hint
  exact twoWeight_contradiction (a := a) (x := x) (J := J) hp hβ hd hε hdisc.le
    hmean hext hint htotal

private theorem posDef_pair {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro v hv
  have h : 0 < (a * v 0 + b * v 1) ^ 2 + (a * d - b ^ 2) * (v 1) ^ 2 := by
    by_cases h₁ : v 1 = 0
    · have h₀ : v 0 ≠ 0 := by
        intro hz
        apply hv
        ext i
        fin_cases i
        · exact hz
        · exact h₁
      simpa [h₁] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' h₀)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero h₁))
  apply pos_of_mul_pos_right _ ha.le
  simp [star_trivial, mulVec, dotProduct, Fin.sum_univ_two]
  linarith only [h]

/-- Both weight matrices in `0452/five.json` are positive definite after adding
`10⁻⁷` to their diagonals. The first diagonal entry of the raw `P` is strictly below one. -/
theorem twoCopies_five_weights :
    let δ : ℝ := 1 / 10000000
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      !![9999999999999999 / 10000000000000000 + δ, 28118292749314117 / 100000000000000000;
         28118292749314117 / 100000000000000000, 7906384180998385 / 100000000000000000 + δ]
    let N : Matrix (Fin 2) (Fin 2) ℝ :=
      !![3538374133305143 / 1000000000000000000 + δ, 16287590317094782 / 1000000000000000000;
         16287590317094782 / 1000000000000000000, 749738751370643 / 10000000000000000 + δ]
    P.PosDef ∧ N.PosDef := by
  dsimp only
  constructor <;> apply posDef_pair <;> norm_num

end Certificates

end

end Paley.Tree

end
