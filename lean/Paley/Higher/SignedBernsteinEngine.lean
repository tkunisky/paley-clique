/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.LobattoQuadratureBound
public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The two-variable signed test

The monic bases keep both mass tables rational. The Lobatto variable is the mean
of two semicircle variables in [-2,2]. The external Chebyshev parameter runs over
[-1,1]. In the product basis the four coefficients multiply 1, z, k and zk.
The fifth coefficient is the subtraction at the constant vector.
-/

public section

namespace Paley.Higher.FinalSigned

open Matrix MeasureTheory Finset Paley.Tree
open scoped Kronecker Matrix.Norms.Elementwise

/-- Monic norms of the order-seven rule. -/
@[expose] def lobatto7B := diagonal (lobattoWeight 7)

/-- Adjacent entries equal the squared norm at the higher index. -/
@[expose] def lobatto7J : Matrix (Fin 7) (Fin 7) ℚ :=
  of fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then
    (lobattoBlocks 7).2[max i.val j.val]! else 0

@[expose] def lobatto7Inv := diagonal fun i : Fin 7 => (lobattoWeight 7 i)⁻¹

@[expose] def lobatto7J2 := lobatto7J * lobatto7Inv * lobatto7J

theorem lobatto7B_inv : lobatto7B⁻¹ = lobatto7Inv := by
  apply inv_eq_right_inv
  have h : ∀ i j : Fin 7,
      (lobatto7B * lobatto7Inv) i j = (1 : Matrix (Fin 7) (Fin 7) ℚ) i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact Matrix.ext h

theorem lobatto7J2_eq : lobatto7J2 = lobatto7J * lobatto7B⁻¹ * lobatto7J := by
  rw [lobatto7B_inv, lobatto7J2]

theorem lobatto7B_posDef : lobatto7B.PosDef :=
  PosDef.diagonal (by decide +kernel)

theorem lobatto7B_symm : lobatto7B.IsSymm := diagonal_transpose _

theorem lobatto7J_symm : lobatto7J.IsSymm := by
  have h : ∀ i j : Fin 7, lobatto7J j i = lobatto7J i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact IsSymm.ext h

theorem lobatto7J2_symm : lobatto7J2.IsSymm := by
  unfold IsSymm lobatto7J2 lobatto7Inv
  rw [transpose_mul, transpose_mul, diagonal_transpose, lobatto7J_symm.eq, Matrix.mul_assoc]

theorem lobatto7_monic : lobatto7Inv * lobatto7J = lobattoMonic 7 := by
  have h : ∀ i j : Fin 7, (lobatto7Inv * lobatto7J) i j = lobattoMonic 7 i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact Matrix.ext h

private theorem weights_pos : ∀ i : Fin 7, 0 < lobattoWeight 7 i := by
  decide +kernel

-- The rational matrix powers through degree 11 give the return weights at the first site.
set_option maxHeartbeats 4000000 in
-- Reduction expands all twelve powers and the matching Catalan sums.
theorem lobatto7_monic_moments : ∀ k : Fin 12,
    (lobattoMonic 7 ^ k.val) 0 0 = semicircleAvgMoment k.val := by
  decide +kernel

theorem lobatto7_pivots :
    (∀ i : Fin 7, i.val < 6 → 0 < lobattoPivot 7 i) ∧ lobattoPivot 7 6 = 0 := by
  decide +kernel

private def pivotDiag (i : Fin 7) := lobattoWeight 7 i * lobattoPivot 7 i

private def bidiagonal (plus : Bool) : Matrix (Fin 7) (Fin 7) ℚ :=
  of fun i j => if i = j then 1 else if j.val + 1 = i.val then
    (if plus then 1 else -1) * (lobattoJacobi 7)[i.val]! / lobattoPivot 7 j else 0

-- The monic basis gives rational LDL factors for both endpoint tests.
set_option maxHeartbeats 4000000 in
-- The two dense products check 98 rational entries, including the last row.
private theorem endpoint_factor : ∀ plus : Bool, ∀ i j : Fin 7,
    (diagonal (lobattoWeight 7) *
      (if plus then (1 + 1) + lobattoMonic 7 else (1 + 1) - lobattoMonic 7)) i j =
    (bidiagonal plus * diagonal pivotDiag * (bidiagonal plus)ᵀ) i j := by
  decide +kernel

private noncomputable def rootWeight (i : Fin 7) := Real.sqrt (lobattoWeight 7 i : ℝ)

private theorem weight_real (i : Fin 7) : 0 < (lobattoWeight 7 i : ℝ) :=
  Rat.cast_pos.mpr (weights_pos i)

private theorem edge_step (i j : Fin 7) (h : i.val + 1 = j.val) :
    0 ≤ ((lobattoJacobi 7)[j.val]! : ℚ) ∧
    lobattoWeight 7 j = lobattoWeight 7 i * (lobattoJacobi 7)[j.val]! := by
  revert i j
  decide +kernel

private theorem root_step (i j : Fin 7) (h : i.val + 1 = j.val) :
    rootWeight j = rootWeight i * Real.sqrt ((lobattoJacobi 7)[j.val]! : ℚ) := by
  rw [rootWeight, (edge_step i j h).2, Rat.cast_mul, Real.sqrt_mul (weight_real i).le]
  rfl

private noncomputable def liftRat :
    Matrix (Fin 7) (Fin 7) ℚ →+* Square 7 := (Rat.castHom ℝ).mapMatrix

private theorem intertwine : SemiconjBy (diagonal rootWeight)
    (liftRat (lobattoMonic 7)) (lobattoOperator 7) := by
  unfold SemiconjBy
  ext i j
  rw [diagonal_mul, mul_diagonal]
  change rootWeight i * (↑(lobattoMonic 7 i j) : ℝ) = _
  simp only [lobattoMonic, lobattoOperator, of_apply]
  split
  · next h =>
      rw [root_step i j h, mul_left_comm, Real.mul_self_sqrt (Rat.cast_nonneg.mpr
        (edge_step i j h).1)]
  · split
    · next h => rw [root_step j i h, Rat.cast_one, mul_one, mul_comm]
    · rw [Rat.cast_zero, mul_zero, zero_mul]

/-- The moments at the first coordinate agree through degree `2 * 7 - 3`. -/
theorem lobatto7_moments (k : ℕ) (hk : k ≤ 11) :
    (lobattoOperator 7 ^ k) 0 0 = (semicircleAvgMoment k : ℝ) := by
  have h := congrArg (fun A : Square 7 => A 0 0) (intertwine.pow_right k).eq
  rw [← map_pow] at h
  simp only [diagonal_mul, mul_diagonal] at h
  change rootWeight 0 * (↑((lobattoMonic 7 ^ k) 0 0) : ℝ) = _ at h
  rw [show (lobattoMonic 7 ^ k) 0 0 = semicircleAvgMoment k from
    lobatto7_monic_moments ⟨k, Nat.lt_succ_of_le hk⟩, mul_comm] at h
  exact mul_right_cancel₀ (Real.sqrt_pos.mpr (weight_real 0)).ne' h.symm

private theorem lift_diagonal (v : Fin 7 → ℚ) :
    liftRat (diagonal v) = diagonal (fun i => (v i : ℝ)) :=
  diagonal_map (map_zero (Rat.castHom ℝ))

private theorem square_scale :
    liftRat (diagonal (lobattoWeight 7)) = diagonal rootWeight * diagonal rootWeight := by
  rw [lift_diagonal, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => (Real.mul_self_sqrt (weight_real i).le).symm)

/-- Scaling both sides of the Jacobi operator by the square roots of the weights gives
the rational symmetric edge matrix used by the signed test. -/
theorem lobatto7_scaled :
    let D := diagonal fun i : Fin 7 => Real.sqrt (lobattoWeight 7 i : ℝ)
    D * lobattoOperator 7 * D = of fun i j =>
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        (↑((lobattoBlocks 7).2[max i.val j.val]! : ℚ) : ℝ) else 0 := by
  have he : ∀ i j : Fin 7, lobattoWeight 7 i * lobattoMonic 7 i j =
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        (lobattoBlocks 7).2[max i.val j.val]! else 0 := by decide +kernel
  change diagonal rootWeight * lobattoOperator 7 * diagonal rootWeight = _
  rw [Matrix.mul_assoc, ← intertwine.eq, ← Matrix.mul_assoc, ← square_scale, ← map_mul]
  ext i j
  change (↑((diagonal (lobattoWeight 7) * lobattoMonic 7) i j) : ℝ) = _
  rw [diagonal_mul, he, of_apply]
  split <;> simp

private theorem endpoint_psd (plus : Bool) :
    (if plus then (1 + 1) + lobattoOperator 7 else (1 + 1) - lobattoOperator 7).PosSemidef := by
  have hd : (liftRat (diagonal pivotDiag)).PosSemidef := by
    rw [lift_diagonal]
    refine PosSemidef.diagonal fun i => Rat.cast_nonneg.mpr
      (mul_nonneg (weights_pos i).le ?_)
    by_cases hi : i.val < 6
    · exact (lobatto7_pivots.1 i hi).le
    · rw [show i = 6 from Fin.ext (by change i.val = 6; omega), lobatto7_pivots.2]
  have hp := hd.mul_mul_conjTranspose_same (liftRat (bidiagonal plus))
  rw [conjTranspose_eq_transpose_of_trivial] at hp
  have hf := congrArg liftRat (Matrix.ext (endpoint_factor plus))
  rw [map_mul, map_mul, map_mul] at hf
  have hp : (liftRat (diagonal (lobattoWeight 7)) *
      liftRat (if plus then (1 + 1) + lobattoMonic 7 else (1 + 1) - lobattoMonic 7)).PosSemidef :=
    hf.symm ▸ (show (liftRat (bidiagonal plus) * liftRat (diagonal pivotDiag) *
      liftRat (bidiagonal plus)ᵀ).PosSemidef from hp)
  have hu : IsUnit (diagonal rootWeight) := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr
    fun i => isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mpr (weight_real i)).ne')
  apply hu.posSemidef_star_left_conjugate_iff.mp
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  rw [square_scale] at hp
  cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_sub, map_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_assoc, ← intertwine.eq] at hp ⊢ <;> exact hp

/-- Both endpoint pencils are positive semidefinite. -/
theorem lobatto7_support :
    ((2 : ℝ) • (1 : Square 7) - lobattoOperator 7).PosSemidef ∧
    ((2 : ℝ) • (1 : Square 7) + lobattoOperator 7).PosSemidef := by
  rw [two_smul]
  exact ⟨endpoint_psd false, endpoint_psd true⟩

noncomputable section

private theorem spectral_basis {n : ℕ} {J : Square n} (hJ : J.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := hJ.eigenvectorUnitary
    IsUnit U ∧ Uᴴ * U = 1 ∧ Uᴴ * J * U = diagonal hJ.eigenvalues := by
  refine ⟨Unitary.isUnit_coe, Unitary.coe_star_mul_self hJ.eigenvectorUnitary, ?_⟩
  simpa only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
    RCLike.ofReal_real_eq_id, Function.id_comp] using
    hJ.conjStarAlgAut_star_eigenvectorUnitary

theorem lobatto7_eigenvalues_mem (i : Fin 7) :
    (lobattoOperator_isHermitian 7).eigenvalues i ∈ Set.Icc (-2 : ℝ) 2 := by
  obtain ⟨hu, h₁, h₂⟩ := spectral_basis (lobattoOperator_isHermitian 7)
  have hl := hu.posSemidef_star_left_conjugate_iff.mpr lobatto7_support.2
  have hr := hu.posSemidef_star_left_conjugate_iff.mpr lobatto7_support.1
  rw [star_eq_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, h₁, h₂, ← diagonal_one, ← diagonal_smul, diagonal_add,
    posSemidef_diagonal_iff] at hl
  rw [star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, h₁, h₂, ← diagonal_one, ← diagonal_smul, diagonal_sub,
    posSemidef_diagonal_iff] at hr
  specialize hl i
  specialize hr i
  simp only [Pi.smul_apply, smul_eq_mul, mul_one] at hl hr
  exact ⟨by linarith, by linarith⟩

@[expose] def weightsRoot : Matrix (Fin 7) (Fin 7) ℝ :=
  diagonal fun i => Real.sqrt (lobattoWeight 7 i : ℝ)

theorem weightsRoot_unit : IsUnit weightsRoot := by
  exact isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr
    (Real.sqrt_pos.mpr (weight_real i)).ne')

theorem weightsRoot_sq :
    weightsRoot * weightsRoot = diagonal (fun i => (lobattoWeight 7 i : ℝ)) := by
  unfold weightsRoot
  rw [diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (weight_real i).le)

private def endpointVec (b : Bool) (i : Fin 7) : ℚ :=
  (if b then (-1 : ℚ) else 1) ^ i.val *
    (∏ j ∈ univ.filter (· < i), lobattoPivot 7 j) / lobattoWeight 7 i

theorem lobatto7_scaled_edges :
    weightsRoot * lobattoOperator 7 * weightsRoot = lobatto7J.map (Rat.cast : ℚ → ℝ) := by
  refine lobatto7_scaled.trans ?_
  ext i j
  simp only [of_apply, lobatto7J, Matrix.map_apply, apply_ite Rat.cast, Rat.cast_zero]

set_option maxHeartbeats 2000000 in
-- The two tridiagonal recurrences evaluate seven rational sums for each choice of sign.
private theorem endpoint_recurrence : ∀ b : Bool, ∀ i : Fin 7,
    (if b then (-2 : ℚ) else 2) * (lobattoWeight 7 i * endpointVec b i) -
      ∑ j, lobatto7J i j * endpointVec b j =
    if i = 6 then (if b then -1 else 1) * lobattoWeight 7 i * endpointVec b i *
      lobattoPivot 7 6 else 0 := by
  decide +kernel

private theorem endpoint_eigenvalue (b : Bool) :
    ∃ i, (lobattoOperator_isHermitian 7).eigenvalues i = if b then -2 else 2 := by
  let r : ℝ := if b then -2 else 2
  let v : Fin 7 → ℝ := fun i => (endpointVec b i : ℝ)
  have hv : v ≠ 0 := by
    have h : ∀ b, endpointVec b 0 = 1 := by decide +kernel
    intro he
    have he' := congrFun he 0
    simp [v, h] at he'
  change r ∈ Set.range (lobattoOperator_isHermitian 7).eigenvalues
  rw [← (lobattoOperator_isHermitian 7).spectrum_real_eq_range_eigenvalues,
    spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hu
  apply hv
  apply mulVec_injective_of_isUnit ((weightsRoot_unit.mul hu).mul weightsRoot_unit)
  rw [mulVec_zero, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, weightsRoot_sq, lobatto7_scaled_edges, sub_mulVec, smul_mulVec]
  funext i
  have h := endpoint_recurrence b i
  rw [lobatto7_pivots.2, mul_zero, ite_self] at h
  have hh := congrArg (Rat.cast : ℚ → ℝ) h
  simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_sum, Rat.cast_zero, apply_ite Rat.cast,
    Rat.cast_neg, Rat.cast_ofNat] at hh
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, Pi.zero_apply]
  exact hh

/-- The last pivot vanishes at both endpoints, with alternating signs for `-2`. -/
theorem lobatto7_endpoints :
    (∃ i, (lobattoOperator_isHermitian 7).eigenvalues i = -2) ∧
    (∃ i, (lobattoOperator_isHermitian 7).eigenvalues i = 2) :=
  ⟨endpoint_eigenvalue true, endpoint_eigenvalue false⟩

variable {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}

/-- Upper quadrature in the normalization of the signed test. -/
theorem lobatto7_upper_quadrature (hm : (A - (2 : ℝ) • B).PosDef)
    (hp : (A + (2 : ℝ) • B).PosDef) :
    let K := (1 : Matrix (Fin 7) (Fin 7) ℝ) ⊗ₖ A - lobattoOperator 7 ⊗ₖ B
    K.PosDef ∧ ((K⁻¹).submatrix (fun i => (0, i)) (fun i => (0, i)) -
      ∫ y, (A - y • B)⁻¹ ∂semicircleAvgLaw).PosSemidef := by
  refine matrix_lobatto_upper_quadrature (by decide : 2 ≤ 7) (lobattoOperator_isHermitian 7)
    lobatto7_eigenvalues_mem lobatto7_endpoints.1 lobatto7_endpoints.2
    semicircleAvgLaw_support ?_ hm hp
  intro k hk
  rw [semicircleAvgLaw_moments k (by omega), lobatto_moments k (by omega),
    lobatto7_moments k hk]

/-- The same rule pushed forward by halving the variable, on [-1,1]. -/
theorem lobatto7_unit_upper_quadrature (hm : (A - B).PosDef) (hp : (A + B).PosDef) :
    let K := (1 : Matrix (Fin 7) (Fin 7) ℝ) ⊗ₖ A -
      ((2 : ℝ)⁻¹ • lobattoOperator 7) ⊗ₖ B
    K.PosDef ∧ ((K⁻¹).submatrix (fun i => (0, i)) (fun i => (0, i)) -
      ∫ y, (A - (y / 2) • B)⁻¹ ∂semicircleAvgLaw).PosSemidef := by
  have he : (2 : ℝ) • (2 : ℝ)⁻¹ • B = B := smul_inv_smul₀ (by norm_num) _
  simpa only [smul_kronecker, kronecker_smul, smul_smul, div_eq_mul_inv] using
    lobatto7_upper_quadrature (A := A) (B := (2 : ℝ)⁻¹ • B) (he.symm ▸ hm) (he.symm ▸ hp)

end

/-! ## The four-point comparison law -/

@[expose] def kVariance : ℚ := 2608 / 10000
@[expose] def kInnerSq : ℚ := 2177 / 10000
@[expose] def kRadius : ℚ := 32 / 10
@[expose] def kMix : ℚ := -1 / 5

@[expose] def kStepX : ℚ :=
  (kVariance - kInnerSq) * (kRadius ^ 2 - kVariance) / kVariance

@[expose] def kStepY : ℚ := kInnerSq * kRadius ^ 2 / kVariance

@[expose] def kNorm : Fin 4 → ℚ :=
  ![1, kVariance, kVariance * kStepX, kVariance * kStepX * kStepY]

@[expose] def kRule4V := diagonal kNorm

@[expose] def kRule4K : Matrix (Fin 4) (Fin 4) ℚ :=
  of fun i j => if i.val + 1 = j.val then kNorm j
    else if j.val + 1 = i.val then kNorm i else 0

@[expose] def kRule4Inv := diagonal fun i => (kNorm i)⁻¹

@[expose] def kRule4K2 := kRule4K * kRule4Inv * kRule4K

theorem kRule4V_inv : kRule4V⁻¹ = kRule4Inv := by
  have h : ∀ i j : Fin 4,
      (kRule4V * kRule4Inv) i j = (1 : Matrix (Fin 4) (Fin 4) ℚ) i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact inv_eq_right_inv (Matrix.ext h)

theorem kRule4K2_eq : kRule4K2 = kRule4K * kRule4V⁻¹ * kRule4K := by
  rw [kRule4V_inv, kRule4K2]

theorem kRule4V_posDef : kRule4V.PosDef := PosDef.diagonal (by decide +kernel)

theorem kRule4V_symm : kRule4V.IsSymm := diagonal_transpose _

theorem kRule4K_symm : kRule4K.IsSymm := by
  have h : ∀ i j : Fin 4, kRule4K j i = kRule4K i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact IsSymm.ext h

theorem kRule4K2_symm : kRule4K2.IsSymm := by
  unfold IsSymm kRule4K2 kRule4Inv
  rw [transpose_mul, transpose_mul, diagonal_transpose, kRule4K_symm.eq, Matrix.mul_assoc]

/-- The square in the monic basis has an inverse mass between the two factors. -/
theorem kRule4_moments :
    kRule4V 0 0 = 1 ∧ kRule4K 0 0 = 0 ∧ kRule4K2 0 0 = kVariance ∧
      (kRule4K ^ 2 * kRule4V⁻¹) 0 0 = kVariance ^ 2 := by
  rw [kRule4V_inv]
  decide +kernel

@[expose] def kWeight (i : Fin 4) : ℚ :=
  (if i.val < 2 then kRadius ^ 2 - kVariance else kVariance - kInnerSq) /
    (2 * (kRadius ^ 2 - kInnerSq))

theorem kWeight_pos : ∀ i, 0 < kWeight i := by decide +kernel

theorem kWeight_sum : ∑ i, kWeight i = 1 := by decide +kernel

noncomputable section

@[expose] def kNode : Fin 4 → ℝ :=
  ![-Real.sqrt kInnerSq, Real.sqrt kInnerSq, -kRadius, kRadius]

theorem kNode_support (i : Fin 4) : kNode i ∈ Set.Icc (-(kRadius : ℝ)) kRadius := by
  have ha : Real.sqrt kInnerSq ≤ (kRadius : ℝ) := by
    rw [Real.sqrt_le_iff]
    norm_num [kInnerSq, kRadius]
  have hb : 0 ≤ (kRadius : ℝ) := by norm_num [kRadius]
  have hc := Real.sqrt_nonneg (kInnerSq : ℝ)
  fin_cases i
  · exact ⟨neg_le_neg ha, (neg_nonpos.mpr hc).trans hb⟩
  · exact ⟨(neg_nonpos.mpr hb).trans hc, ha⟩
  · exact ⟨le_rfl, (neg_nonpos.mpr hb).trans hb⟩
  · exact ⟨(neg_nonpos.mpr hb).trans hb, le_rfl⟩

/-- Evaluation of the monic orthogonal polynomials at the four atoms. -/
@[expose] def kBasis : Matrix (Fin 4) (Fin 4) ℝ :=
  of fun i => ![1, kNode i, kNode i ^ 2 - kVariance,
    kNode i * (kNode i ^ 2 - kVariance - kStepX)]

@[expose] def kMonic : Matrix (Fin 4) (Fin 4) ℝ :=
  (kRule4Inv * kRule4K).map (Rat.cast : ℚ → ℝ)

private theorem kMonic_eq : kMonic =
    !![0, (kVariance : ℝ), 0, 0; 1, 0, (kStepX : ℝ), 0; 0, 1, 0, (kStepY : ℝ); 0, 0, 1, 0] := by
  have h : ∀ i j : Fin 4, (kRule4Inv * kRule4K) i j =
      !![0, kVariance, 0, 0; 1, 0, kStepX, 0; 0, 1, 0, kStepY; 0, 0, 1, 0] i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  rw [kMonic, Matrix.map_apply, h]
  fin_cases i <;> fin_cases j <;> norm_num

private theorem kNode_poly (i : Fin 4) :
    (kNode i ^ 2 - kInnerSq) * (kNode i ^ 2 - (kRadius : ℝ) ^ 2) = 0 := by
  have ha : (0 : ℝ) ≤ kInnerSq := by norm_num [kInnerSq]
  fin_cases i <;> simp [kNode, Real.sq_sqrt ha]

theorem kRule4_diagonalizes : SemiconjBy kBasis kMonic (diagonal kNode) := by
  unfold SemiconjBy
  rw [kMonic_eq]
  ext i j
  rw [diagonal_mul, Matrix.mul_apply]
  fin_cases j <;> norm_num [Fin.sum_univ_succ, kBasis]
  all_goals
    have h := kNode_poly i
    norm_num [kStepX, kStepY, kVariance, kInnerSq, kRadius] at h ⊢
    rcases h with h | h <;> nlinarith [congrArg (fun x => kNode i ^ 2 * x) h]

/-- The positive discrete distribution of the second variable. -/
@[expose] def kRule4Law : Measure ℝ :=
  ∑ i, ENNReal.ofReal (kWeight i) • Measure.dirac (kNode i)

theorem integral_kRule4Law (f : ℝ → ℝ) :
    (∫ x, f x ∂kRule4Law) = ∑ i, (kWeight i : ℝ) * f (kNode i) := by
  unfold kRule4Law
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (Rat.cast_nonneg.mpr (kWeight_pos i).le), smul_eq_mul]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

instance : IsProbabilityMeasure kRule4Law := by
  constructor
  simp only [kRule4Law, _root_.sum_apply, _root_.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Rat.cast_nonneg.mpr (kWeight_pos i).le),
    ← Rat.cast_sum, kWeight_sum, Rat.cast_one, ENNReal.ofReal_one]

theorem kRule4Law_support :
    ∀ᵐ x ∂kRule4Law, x ∈ Set.Icc (-(kRadius : ℝ)) kRadius := by
  rw [ae_iff]
  change kRule4Law (Set.Icc (-(kRadius : ℝ)) kRadius)ᶜ = 0
  simp only [kRule4Law, _root_.sum_apply, _root_.smul_apply]
  exact sum_eq_zero fun i _ => by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem
      (Set.notMem_compl_iff.mpr (kNode_support i)), smul_zero]

set_option maxHeartbeats 3000000 in
-- Evaluate the sixteen inner products in the two symmetric pairs of atoms.
theorem kBasis_gram :
    kBasisᵀ * diagonal (fun i => (kWeight i : ℝ)) * kBasis =
      diagonal (fun i => (kNorm i : ℝ)) := by
  have ha : (0 : ℝ) ≤ kInnerSq := by norm_num [kInnerSq]
  ext i j
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;>
    simp [kBasis, kNode, Real.sq_sqrt ha, kNorm] <;>
    norm_num [kWeight, kVariance, kStepX, kStepY, kRadius, kInnerSq] <;> ring_nf
  all_goals
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10000)]
    norm_num [Real.sq_sqrt]

theorem kBasis_unit : IsUnit kBasis := by
  have hu : IsUnit (diagonal (fun i => (kNorm i : ℝ))) :=
    isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr
      (Rat.cast_pos.mpr ((show ∀ i, 0 < kNorm i by decide +kernel) i)).ne')
  rw [← kBasis_gram, isUnit_iff_isUnit_det, det_mul] at hu
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hu)

theorem kRule4_spectrum : spectrum ℝ kMonic = Set.range kNode := by
  obtain ⟨u, hu⟩ := kBasis_unit
  rw [← spectrum.units_conjugate (u := u), hu, kRule4_diagonalizes.eq, Matrix.mul_assoc,
    ← hu, Units.mul_inv, Matrix.mul_one, spectrum_diagonal]

/-- All moments, including the odd ones, agree with powers in the monic basis. -/
theorem kRule4Law_moments (n : ℕ) :
    (∫ x, x ^ n ∂kRule4Law) = (kMonic ^ n) 0 0 := by
  let D := diagonal (fun i => (kWeight i : ℝ))
  have h := congrArg (fun Z => (kBasisᵀ * D * Z) 0 0) (kRule4_diagonalizes.pow_right n).eq
  change (kBasisᵀ * D * (kBasis * kMonic ^ n)) 0 0 =
    (kBasisᵀ * D * (diagonal kNode ^ n * kBasis)) 0 0 at h
  rw [← Matrix.mul_assoc, show kBasisᵀ * D * kBasis = _ from kBasis_gram,
    diagonal_mul, show kNorm 0 = 1 by decide +kernel, Rat.cast_one, one_mul,
    diagonal_pow, Matrix.mul_apply] at h
  rw [integral_kRule4Law, h]
  simp [D, mul_diagonal, diagonal_mul, kBasis, Function.swap]

end

/-! ## Product masses -/

/-- Ordered by the k coordinate first, then the Lobatto coordinate. -/
abbrev Site := Fin 4 × Fin 7

@[expose] def mass : Fin 9 → Matrix Site Site ℚ :=
  ![kRule4V ⊗ₖ lobatto7B, kRule4V ⊗ₖ lobatto7J, kRule4V ⊗ₖ lobatto7J2,
    kRule4K ⊗ₖ lobatto7B, kRule4K ⊗ₖ lobatto7J, kRule4K ⊗ₖ lobatto7J2,
    kRule4K2 ⊗ₖ lobatto7B, kRule4K2 ⊗ₖ lobatto7J, kRule4K2 ⊗ₖ lobatto7J2]

@[expose] def idx : Fin 4 → Fin 9 := ![0, 1, 3, 4]

private theorem product_basis {n : ℕ} {V K L : Matrix (Fin n) (Fin n) ℚ}
    (hV : V.PosDef) (hL : L = K * V⁻¹ * K) :
    V * V⁻¹ * V = V ∧ V * V⁻¹ * K = K ∧ K * V⁻¹ * V = K ∧ K * V⁻¹ * K = L := by
  let _ := hV.isUnit.invertible
  rw [mul_inv_of_invertible, Matrix.one_mul, Matrix.one_mul, inv_mul_cancel_right_of_invertible]
  exact ⟨rfl, rfl, rfl, hL.symm⟩

set_option maxHeartbeats 1200000 in
-- Split only the four bilinear monomials, never the 28 by 28 matrix.
theorem mass_mul (i j : Fin 4) :
    mass (idx i) * (mass 0)⁻¹ * mass (idx j) = mass (idx i + idx j) := by
  obtain ⟨v₀, v₁, v₂, v₃⟩ := product_basis kRule4V_posDef kRule4K2_eq
  obtain ⟨b₀, b₁, b₂, b₃⟩ := product_basis lobatto7B_posDef lobatto7J2_eq
  fin_cases i <;> fin_cases j <;>
    simp [idx, mass, inv_kronecker, ← mul_kronecker_mul, v₀, v₁, v₂, v₃, b₀, b₁, b₂, b₃]

theorem mass_zero_unit : IsUnit (mass 0) :=
  kRule4V_posDef.isUnit.kronecker lobatto7B_posDef.isUnit

private theorem symm_kronecker {n m : ℕ} {V : Matrix (Fin n) (Fin n) ℚ}
    {B : Matrix (Fin m) (Fin m) ℚ} (hv : V.IsSymm) (hb : B.IsSymm) :
    (V ⊗ₖ B).IsSymm :=
  IsSymm.ext fun _ _ => congrArg₂ (· * ·) (hv.apply _ _) (hb.apply _ _)

theorem mass_symm (i : Fin 4) : (mass (idx i)).IsSymm := by
  fin_cases i
  · exact symm_kronecker kRule4V_symm lobatto7B_symm
  · exact symm_kronecker kRule4V_symm lobatto7J_symm
  · exact symm_kronecker kRule4K_symm lobatto7B_symm
  · exact symm_kronecker kRule4K_symm lobatto7J_symm

@[expose] def massOver (R : Type*) [Field R] [CharZero R] (i : Fin 9) :
    Matrix Site Site R := (Rat.castHom R).mapMatrix (mass i)

theorem massOver_mul (R : Type*) [Field R] [CharZero R] (i j : Fin 4) :
    massOver R (idx i) * (massOver R 0)⁻¹ * massOver R (idx j) =
      massOver R (idx i + idx j) := by
  let f : Matrix Site Site ℚ →+* Matrix Site Site R := (Rat.castHom R).mapMatrix
  have hi : (massOver R 0)⁻¹ = f (mass 0)⁻¹ := by
    apply inv_eq_right_inv
    change f (mass 0) * f (mass 0)⁻¹ = 1
    let _ := mass_zero_unit.invertible
    rw [← map_mul, mul_inv_of_invertible, map_one]
  rw [hi]
  simpa only [map_mul, massOver, f] using congrArg f (mass_mul i j)

theorem massOver_symm (R : Type*) [Field R] [CharZero R] (i : Fin 4) :
    (massOver R (idx i)).IsSymm :=
  IsSymm.ext fun a b => congrArg (Rat.cast : ℚ → R) ((mass_symm i).apply a b)

theorem massOver_posDef : (massOver ℝ 0).PosDef := by
  have he : massOver ℝ 0 =
      diagonal (fun i => (kNorm i : ℝ)) ⊗ₖ diagonal (fun i => (lobattoWeight 7 i : ℝ)) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    change (↑((kRule4V ⊗ₖ lobatto7B) (i, j) (k, l) : ℚ) : ℝ) = _
    simp [kRule4V, lobatto7B, diagonal_apply, apply_ite Rat.cast]
  rw [he]
  exact (PosDef.diagonal (fun i => Rat.cast_pos.mpr
    ((show ∀ j, 0 < kNorm j by decide +kernel) i))).kronecker (PosDef.diagonal weight_real)

/-! ## Exact elimination of the last nine coordinates -/

abbrev SignedRow (R : Type*) := Fin 5 → Matrix (Fin 15) (Fin 15) R
abbrev Front := Site × Fin 6
abbrev Back := Site × Fin 9

@[expose] def front (i : Fin 6) : Fin 15 := Fin.castAdd 9 i
@[expose] def back (i : Fin 9) : Fin 15 := Fin.natAdd 6 i

section Blocks

variable {R : Type*}

@[expose] def signedX (r : SignedRow R) := (r 0).submatrix back back
@[expose] def signedY (r : SignedRow R) (i : Fin 5) := (r i).submatrix front front

@[expose] def signedQ (r : SignedRow R) : Matrix (Fin 4) (Fin 9) R :=
  of fun i j => r i.castSucc (front 0) (back j)

@[expose] def borderRow [Zero R] (r : SignedRow R) (i : Fin 4) :
    Matrix (Fin 6) (Fin 9) R :=
  of fun a b => if a = 0 then signedQ r i b else 0

@[expose] def vacuum (ι R : Type*) [Zero ι] [DecidableEq ι] [Zero R] [One R] :
    Matrix ι ι R := of fun i j => if i = 0 ∧ j = 0 then 1 else 0

variable [Field R] [CharZero R]

@[expose] def signedTop (r : SignedRow R) : Matrix Front Front R :=
  (∑ i : Fin 4, massOver R (idx i) ⊗ₖ signedY r i.castSucc) -
    vacuum Site R ⊗ₖ signedY r 4

@[expose] def signedBorder (r : SignedRow R) : Matrix Front Back R :=
  ∑ i : Fin 4, massOver R (idx i) ⊗ₖ borderRow r i

/-- The 420 by 420 operator in the order putting all residuals last. -/
@[expose] def signedFull (r : SignedRow R) : Matrix (Front ⊕ Back) (Front ⊕ Back) R :=
  fromBlocks (signedTop r) (signedBorder r) (signedBorder r)ᵀ
    (massOver R 0 ⊗ₖ signedX r)

/-- The four by four correction can be supplied separately in rational arithmetic. -/
@[expose] def signedCorrection (G : Matrix (Fin 4) (Fin 4) R) : Matrix Site Site R :=
  ∑ i, ∑ j, G i j • massOver R (idx i + idx j)

@[expose] def signedSchurWith (r : SignedRow R) (G : Matrix (Fin 4) (Fin 4) R) :
    Matrix Front Front R :=
  signedTop r - signedCorrection G ⊗ₖ vacuum (Fin 6) R

@[expose] noncomputable def signedSchur (r : SignedRow R) :=
  signedSchurWith r (signedQ r * (signedX r)⁻¹ * (signedQ r)ᵀ)

omit [CharZero R] in
private theorem border_mul (r : SignedRow R) (i j : Fin 4) (W : Matrix (Fin 9) (Fin 9) R) :
    borderRow r i * W * (borderRow r j)ᵀ =
      (signedQ r * W * (signedQ r)ᵀ) i j • vacuum (Fin 6) R := by
  ext a b
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [Matrix.mul_apply, borderRow, ha, hb, vacuum]

private theorem border_transpose (r : SignedRow R) :
    (signedBorder r)ᵀ = ∑ i, massOver R (idx i) ⊗ₖ (borderRow r i)ᵀ := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [transpose_apply, signedBorder, Matrix.sum_apply, kronecker_apply,
    (massOver_symm R _).apply a b]

theorem signed_elimination (r : SignedRow R) :
    signedSchur r = signedTop r - signedBorder r * (massOver R 0 ⊗ₖ signedX r)⁻¹ *
      (signedBorder r)ᵀ := by
  rw [signedSchur, signedSchurWith, border_transpose, signedBorder, inv_kronecker]
  congr 1
  simp only [Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul, massOver_mul, border_mul,
    kronecker_smul]
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [signedCorrection, kronecker_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

end Blocks

private theorem block_iff {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {D : Matrix κ κ ℝ} (hD : D.PosDef) :
    (fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := hD.isUnit.invertible
  rw [← conjTranspose_eq_transpose_of_trivial]
  have hp := PosDef.fromBlocks₂₂ A B hD
  have hu := isUnit_fromBlocks_iff_of_invertible₂₂ (A := A) (B := B) (C := Bᴴ) (D := D)
  rw [invOf_eq_nonsing_inv] at hu
  exact ⟨fun h => ((hp.mp h.posSemidef).posDef_iff_isUnit).mpr (hu.mp h.isUnit),
    fun h => ((hp.mpr h.posSemidef).posDef_iff_isUnit).mpr (hu.mpr h.isUnit)⟩

private theorem signedX_of_full {r : SignedRow ℝ} (h : (signedFull r).PosDef) :
    (signedX r).PosDef := by
  have he : (signedFull r).submatrix (fun i => Sum.inr (0, i)) (fun j => Sum.inr (0, j)) =
      signedX r := by
    have h0 : massOver ℝ 0 0 0 = 1 := by
      change (↑(mass 0 0 0) : ℝ) = 1
      rw [show mass 0 0 0 = 1 by decide +kernel, Rat.cast_one]
    ext i j
    simp only [submatrix_apply, signedFull, fromBlocks_apply₂₂, kronecker_apply, h0, one_mul]
  rw [← he]
  exact h.submatrix fun _ _ heq => (Prod.mk.inj (Sum.inr.inj heq)).2

/-- The same residual block occurs at all 28 sites. -/
theorem signed_schur_posDef_iff (r : SignedRow ℝ) :
    (signedFull r).PosDef ↔ (signedX r).PosDef ∧ (signedSchur r).PosDef := by
  rw [signed_elimination]
  constructor
  · intro h
    have hx := signedX_of_full h
    exact ⟨hx, (block_iff _ _ (massOver_posDef.kronecker hx)).mp h⟩
  · rintro ⟨hx, h⟩
    exact (block_iff _ _ (massOver_posDef.kronecker hx)).mpr h

theorem signed_full_posDef_of_schur {r : SignedRow ℝ}
    (hx : (signedX r).PosDef) (hs : (signedSchur r).PosDef) : (signedFull r).PosDef :=
  (signed_schur_posDef_iff r).mpr ⟨hx, hs⟩

/-- The two zero rectangles of the test and symmetry across the cut.
The fifth matrix is used only through its leading six by six block. -/
@[expose] def SignedSparse {R : Type*} [Zero R] (r : SignedRow R) : Prop :=
  (∀ i : Fin 4, i ≠ 0 → ∀ a b, r i.castSucc (back a) (back b) = 0) ∧
  (∀ i : Fin 4, ∀ a, a ≠ 0 → ∀ b, r i.castSucc (front a) (back b) = 0) ∧
  (∀ i : Fin 4, ∀ a b, r i.castSucc (back b) (front a) = r i.castSucc (front a) (back b))

@[expose] def padT {R : Type*} [Zero R] (T : Matrix (Fin 6) (Fin 6) R) :
    Matrix (Fin 15) (Fin 15) R :=
  of fun i j => if hi : i.val < 6 then if hj : j.val < 6 then
    T ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

/-- The original tensor in site-major order, before any elimination. -/
@[expose] def signedOperator {R : Type*} [Field R] [CharZero R] (r : SignedRow R) :
    Matrix (Site × Fin 15) (Site × Fin 15) R :=
  (∑ i : Fin 4, massOver R (idx i) ⊗ₖ r i.castSucc) -
    vacuum Site R ⊗ₖ padT (signedY r 4)

@[expose] def splitSites : Front ⊕ Back ≃ Site × Fin 15 :=
  (Equiv.prodSumDistrib _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv)

private theorem border_eq {R : Type*} [Zero R] {r : SignedRow R} (h : SignedSparse r)
    (i : Fin 4) (x : Fin 6) (y : Fin 9) :
    r i.castSucc (front x) (back y) = borderRow r i x y := by
  by_cases hx : x = 0
  · subst x
    simp [borderRow, signedQ]
  · simp [borderRow, hx, h.2.1 i x hx]

theorem signedOperator_split {R : Type*} [Field R] [CharZero R] {r : SignedRow R}
    (h : SignedSparse r) :
    (signedOperator r).submatrix splitSites splitSites = signedFull r := by
  have left (a : Site) (x : Fin 6) : splitSites (.inl (a, x)) = (a, front x) := rfl
  have right (a : Site) (x : Fin 9) : splitSites (.inr (a, x)) = (a, back x) := rfl
  have ff (a b : Fin 6) : padT (signedY r 4) (front a) (front b) =
      signedY r 4 a b := by simp [padT, front]
  have fb (a b) : padT (signedY r 4) (front a) (back b) = 0 := by simp [padT, back]
  have bf (a b) : padT (signedY r 4) (back a) b = 0 := by simp [padT, back]
  ext (⟨a, x⟩ | ⟨a, x⟩) (⟨b, y⟩ | ⟨b, y⟩) <;>
    simp only [submatrix_apply, left, right, signedOperator, Matrix.sub_apply, signedFull,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      signedTop, signedBorder, transpose_apply, Matrix.sum_apply, kronecker_apply,
      ff, fb, bf, mul_zero, sub_zero]
  · rfl
  · simp only [border_eq h]
  · simp only [h.2.2, border_eq h, (massOver_symm R _).apply a b]
  · rw [sum_eq_single (0 : Fin 4)]
    · rfl
    · exact fun i _ hi => by rw [h.1 i hi, mul_zero]
    · simp

theorem signedOperator_posDef_iff {r : SignedRow ℝ} (h : SignedSparse r) :
    (signedOperator r).PosDef ↔ (signedX r).PosDef ∧ (signedSchur r).PosDef := by
  rw [← signed_schur_posDef_iff, ← signedOperator_split h]
  refine ⟨fun hp => hp.submatrix splitSites.injective, fun hp => ?_⟩
  simpa using hp.submatrix splitSites.symm.injective

/-! ## Convexity and subdivision -/

theorem signedFull_add (r t : SignedRow ℝ) :
    signedFull (r + t) = signedFull r + signedFull t := by
  ext (⟨a, x⟩ | ⟨a, x⟩) (⟨b, y⟩ | ⟨b, y⟩) <;>
    simp [signedFull, signedTop, signedX, signedY, signedBorder, borderRow, signedQ,
      mul_add, sum_add_distrib, ite_add_zero]
  abel

theorem signedFull_smul (w : ℝ) (r : SignedRow ℝ) :
    signedFull (w • r) = w • signedFull r := by
  ext (⟨a, x⟩ | ⟨a, x⟩) (⟨b, y⟩ | ⟨b, y⟩) <;>
    simp [signedFull, signedTop, signedX, signedY, signedBorder, borderRow, signedQ,
      mul_sub, Finset.mul_sum, mul_left_comm w]

/-- The row map is linear before elimination, even when the residual block varies. -/
@[expose] noncomputable def signedLinear :
    SignedRow ℝ →ₗ[ℝ] Matrix (Front ⊕ Back) (Front ⊕ Back) ℝ where
  toFun := signedFull
  map_add' := signedFull_add
  map_smul' := signedFull_smul

theorem signed_convex {ι : Type*} [Fintype ι] (C : ι → SignedRow ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∑ i, w i = 1)
    (h : ∀ i, (signedX (C i)).PosDef ∧ (signedSchur (C i)).PosDef) :
    let r := ∑ i, w i • C i
    (signedX r).PosDef ∧ (signedSchur r).PosDef := by
  classical
  apply (signed_schur_posDef_iff _).mp
  change (signedLinear (∑ i, w i • C i)).PosDef
  rw [map_sum]
  simp only [map_smul]
  obtain ⟨i, hi, hn⟩ := exists_ne_zero_of_sum_ne_zero (hu.trans_ne one_ne_zero)
  have hp (j : ι) : (signedLinear (C j)).PosDef := (signed_schur_posDef_iff _).mpr (h j)
  rw [← add_sum_erase _ _ hi]
  refine ((hp i).smul (lt_of_le_of_ne (hw i) (Ne.symm hn))).add_posSemidef ?_
  exact posSemidef_sum _ fun j _ => (hp j).posSemidef.smul (hw j)

@[expose] noncomputable def signedBernstein {d : ℕ} (C : Fin (d + 1) → SignedRow ℝ)
    (a b s : ℝ) : SignedRow ℝ :=
  ∑ i : Fin (d + 1), bernsteinBasis d i ((s - a) / (b - a)) • C i

/-- Control tests imply the Schur condition at every point, with no assumption that
the inverse of the residual matrix is a polynomial. This works on any subinterval. -/
theorem signed_bernstein_posDef {d : ℕ} (C : Fin (d + 1) → SignedRow ℝ)
    (h : ∀ i, (signedX (C i)).PosDef ∧ (signedSchur (C i)).PosDef)
    {a b s : ℝ} (hab : a < b) (hs : s ∈ Set.Icc a b) :
    (signedX (signedBernstein C a b s)).PosDef ∧
    (signedSchur (signedBernstein C a b s)).PosDef := by
  have h₀ := sub_pos.mpr hab
  have ht := div_nonneg (sub_nonneg.mpr hs.1) h₀.le
  have hu := (div_le_one h₀).mpr (by linarith [hs.2] : s - a ≤ b - a)
  refine signed_convex C (fun i => bernsteinBasis d i ((s - a) / (b - a)))
    (fun _ => bernsteinBasis_nonneg _ _ ht hu) ?_ h
  exact (Fin.sum_univ_eq_sum_range (fun i => bernsteinBasis d i ((s - a) / (b - a)))
    (d + 1)).trans (sum_bernsteinBasis _ _)

/-! ## Constructing the five coefficient matrices

The arrays d and T have seven terms each. The four groups of F have fd terms each
(including degree zero). The three high charges and four rows of ext correspond
to extent five. Indices in the data are zero-based, with U unpadded.
-/

structure SignedData (R : Type*) where
  c : R
  gamma : R
  delta : R
  slopeM : R
  second : R
  d : ℕ → ℕ → ℕ → R
  T : ℕ → ℕ → ℕ → R
  U : ℕ → ℕ → R
  M : ℕ → ℕ → R
  fd : ℕ
  F : ℕ → ℕ → R
  sigma : ℕ → R
  lam : ℕ → R
  eta : ℕ → ℕ → R
  high : ℕ → R
  ext : ℕ → ℕ → R
  P : ℕ → ℕ → ℕ → R
  exchange : ℕ → ℕ → R
  extraZ : ℕ → R

section Chain

variable {R : Type*} [Field R]

@[expose] def liftIndex : Fin 19 → Fin 15 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 0, 0, 7, 7, 8, 9, 10, 11, 12, 13, 14]

@[expose] def liftScale (s : R) (i : Fin 19) : R :=
  if i = 9 ∨ i = 11 then s else 1

@[expose] def liftMat (s : R) : Matrix (Fin 19) (Fin 15) R :=
  of fun i j => if liftIndex i = j then liftScale s i else 0

@[expose] def linksMat (c : R) : Matrix (Fin 5) (Fin 19) R :=
  let e (i : Fin 19) (j : Fin 19) : R := if i = j then 1 else 0
  of ![e 10, e 12, fun j => e 13 j + c / 2 * e 6 j, e 16, fun j => e 17 j - e 18 j]

@[expose] def liftFiber : Fin 15 → Finset (Fin 19) :=
  ![{0, 8, 9}, {1}, {2}, {3}, {4}, {5}, {6}, {7, 10, 11}, {12}, {13}, {14}, {15},
    {16}, {17}, {18}]

theorem mem_liftFiber : ∀ i j, i ∈ liftFiber j ↔ liftIndex i = j := by
  intro i
  fin_cases i <;> decide +kernel

@[expose] def liftTotal (i : Fin 15) (f : Fin 19 → R) : R :=
  if i = 0 then f 0 + f 8 + f 9
  else if i = 7 then f 7 + f 10 + f 11
  else f (if i.val < 8 then i.castAdd 4 else i.natAdd 4)

theorem liftTotal_eq (i : Fin 15) (f : Fin 19 → R) :
    liftTotal i f = ∑ j ∈ liftFiber i, f j := by
  fin_cases i <;> norm_num [liftTotal, liftFiber, Fin.castAdd, Fin.natAdd, add_assoc]
  all_goals rfl

/-- Only the first and eighth columns have more than one entry. -/
@[expose] def signedLift (s : R) (B : Matrix (Fin 19) (Fin 19) R) :
    Matrix (Fin 15) (Fin 15) R :=
  of fun i j => liftTotal j fun b => liftTotal i fun a =>
    liftScale s a * B a b * liftScale s b

theorem signedLift_eq (s : R) (B : Matrix (Fin 19) (Fin 19) R) :
    signedLift s B = (liftMat s)ᵀ * B * liftMat s := by
  ext i j
  simp only [signedLift, of_apply, liftTotal_eq, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  have h (i : Fin 15) (a : Fin 19) (ha : a ∉ liftFiber i) : liftMat s a i = 0 := by
    simp [liftMat, mt (mem_liftFiber a i).mpr ha]
  symm
  rw [← sum_subset (subset_univ (liftFiber j)) (fun b _ hb => by simp [h j b hb])]
  refine sum_congr rfl fun b hb => ?_
  rw [← sum_subset (subset_univ (liftFiber i)) (fun a _ ha => by simp [h i a ha])]
  exact sum_congr rfl fun a ha => by simp [liftMat, (mem_liftFiber a i).mp ha,
    (mem_liftFiber b j).mp hb]

/-- Consecutive first-kind Chebyshev values starting at T₀. -/
@[expose] def signedCheb (s : R) : ℕ → R × R
  | 0 => (1, s)
  | n + 1 =>
    let p := signedCheb s n
    (p.2, 2 * s * p.2 - p.1)

@[expose] def signedSum (a : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => signedSum a n + a n

theorem signedSum_eq (a : ℕ → R) (n : ℕ) : signedSum a n = ∑ i ∈ range n, a i := by
  induction n with
  | zero => simp [signedSum]
  | succ n ih => rw [signedSum, ih, sum_range_succ]

@[expose] def signedEval (s : R) (offset count : ℕ) (a : ℕ → R) : R :=
  signedSum (fun i => (signedCheb s (offset + i)).1 * a i) count

@[expose] def signedT (x : SignedData R) (s : R) : Matrix (Fin 6) (Fin 6) R :=
  of fun i j => signedEval s 0 7 (fun k => x.T k i j)

/-- The four Chebyshev series combined with coefficients 1, z, k and zk. -/
@[expose] def signedF (x : SignedData R) (s z k : R) (i : ℕ) : R :=
  let f (a : ℕ) := signedEval s 0 x.fd (fun t => x.F (a * x.fd + t) i)
  f 0 + z * f 1 + k * f 2 + z * k * f 3

@[expose] def signedMore (x : SignedData R) (s : R) (j : Fin 19) : R :=
  signedSum (fun i => signedEval s 2 4 (fun t => x.ext t i) *
    linksMat x.c (Fin.ofNat 5 i) j) 5

/-- The two exchange multipliers and their separate cubic and quadratic corrections. -/
@[expose] def signedExchange (x : SignedData R) (s z k : R) (i : ℕ) : R :=
  let t := 2 * s * s - 1
  (t + z) / 2 * x.exchange 0 i + k * x.exchange 1 i -
    if i = 3 then 2 * x.second * (z - t) else 3 / 2 * (z - t) * x.extraZ i

@[expose] def signedEta (x : SignedData R) (s z : R) (i : ℕ) : R :=
  x.eta 0 i + s * x.eta 1 i + (2 * s * s - 1) * x.eta 2 i + z * x.eta 3 i

/-- The slope and the three-coordinate correction in the 13 by 13 block.
Here i and j are local indices starting at zero. -/
@[expose] def signedM (x : SignedData R) (s : R) (i j : ℕ) : R :=
  let bump (a b : ℕ) :=
    if a = 0 ∧ (b = 8 ∨ b = 9) then s * (x.M 5 b + x.M 6 b) else 0
  let marked (a : ℕ) := a = 0 ∨ a = 8 ∨ a = 9
  let u := i - 7
  let v := j - 7
  let shift := if i = 0 ∧ j = 0 then s * x.slopeM else 0
  let p := if marked i ∧ marked j then
    3 * (s * x.P 0 u v + (2 * s * s - 1) * x.P 1 u v) / x.c else 0
  x.M i j + shift - bump i j - bump j i - p

/-- One directed update in the leading block. Its transpose is added separately. -/
@[expose] def signedAdjust (x : SignedData R) (s z k : R) (a b : ℕ) : R :=
  if 1 ≤ a ∧ a ≤ 3 then
    if b = 4 then -2 * signedExchange x s z k (a - 1)
    else
      let c := match b with
        | 1 => -k
        | 2 => z - x.c * s
        | 3 => -1 / 5 * (z - x.c * s)
        | _ => 0
      c * x.lam (3 + a) / 2
  else 0

/-- The 6 by 6 block before the terms supported in the zeroth row and column. -/
@[expose] def signedD (x : SignedData R) (s z k : R) (i j : ℕ) : R :=
  let add := signedAdjust x s z k
  let u := if i < 4 ∧ j < 4 then z * x.U i j else 0
  signedEval s 0 7 (fun a => x.d a i j + x.T a i j) - u + add i j + add j i

/-- The diagonal entry at zero and the common row and column corrections. -/
@[expose] def signedLine (x : SignedData R) (s z k : R) (j : Fin 19) : R :=
  let f := signedF x s z k 0
  let g := signedF x s z k 1
  let w := signedF x s z k 2
  let z₂ := signedF x s z k 3
  let z₃ := signedF x s z k 4
  let y := g + z * x.gamma + k * x.delta - (s + x.c / 2) * w
  let p := s * s + x.c * s + (1 + x.c * x.c) / 2
  let row : Fin 19 → R :=
    ![0, -(f - x.c * w / 2), -z₂, -z₃, -2 * y, -4 * w, f, g, 0, 0, 0, 0,
      w, w, z₂, z₃, signedEta x s z 0, signedEta x s z 1, signedEta x s z 2]
  let shift := if j.val < 4 then k * x.lam j + s * z * x.sigma j else 0
  let a := signedExchange x s z k
  let exchange := match j.val with
    | 1 | 2 | 3 => (s + x.c) * a (j.val - 1)
    | 7 => -(3 / 4 * x.c * a 3)
    | 13 => -(3 / 2 * a 3)
    | _ => 0
  if j = 0 then 2 * ((s + x.c) * y + p * w) - signedEval s 4 3 x.high - shift
  else signedMore x s j + row j - shift + exchange

@[expose] def signedB (x : SignedData R) (s z k : R) : Matrix (Fin 19) (Fin 19) R :=
  of fun i j =>
    let base := if i.val < 6 ∧ j.val < 6 then signedD x s z k i j
      else if 6 ≤ i.val ∧ 6 ≤ j.val then signedM x s (i.val - 6) (j.val - 6) else 0
    base + if i = 0 then signedLine x s z k j
      else if j = 0 then signedLine x s z k i else 0

@[expose] def signedMat (x : SignedData R) (s z k : R) :=
  signedLift s (signedB x s z k)

/-- The four bilinear coefficients and the padded subtraction, in replay order. -/
@[expose] def signedChain (x : SignedData R) (s : R) : SignedRow R :=
  let d := signedMat x s 0 0
  let z := signedMat x s 1 0
  let k := signedMat x s 0 1
  ![d, z - d, k - d, signedMat x s 1 1 - z - k + d, padT (signedT x s)]

private theorem back_mem {a : Fin 9} {i : Fin 19} (h : i ∈ liftFiber (back a)) :
    6 ≤ i.val := by
  have hl : ∀ j : Fin 19, 6 ≤ (liftIndex j).val → 6 ≤ j.val := by decide +kernel
  apply hl
  rw [(mem_liftFiber _ _).mp h]
  simp [back]

private theorem front_mem {a : Fin 6} {i : Fin 19} (ha : a ≠ 0)
    (h : i ∈ liftFiber (front a)) : i.val < 6 ∧ i ≠ 0 := by
  have hl : ∀ j : Fin 19, (liftIndex j).val < 6 → liftIndex j ≠ 0 → j.val < 6 ∧ j ≠ 0 := by
    decide +kernel
  rw [mem_liftFiber] at h
  apply hl
  · simp [h, front]
  · rw [h]
    exact fun he => ha (Fin.ext (congrArg (Fin.val (n := 15)) he))

private theorem signedMat_residual (x : SignedData R) (s z k : R) (a b : Fin 9) :
    signedMat x s z k (back a) (back b) = signedMat x s 0 0 (back a) (back b) := by
  simp only [signedMat, signedLift, of_apply, liftTotal_eq]
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  have h := back_mem hi
  have g := back_mem hj
  have hi' : i ≠ 0 := by omega
  have hj' : j ≠ 0 := by omega
  simp [signedB, h, g, hi', hj', not_lt.mpr h]

private theorem signedMat_zero (x : SignedData R) (s z k : R) (a : Fin 6) (ha : a ≠ 0)
    (b : Fin 9) : signedMat x s z k (front a) (back b) = 0 := by
  simp only [signedMat, signedLift, of_apply, liftTotal_eq]
  refine sum_eq_zero fun j hj => sum_eq_zero fun i hi => ?_
  obtain ⟨hi', hi₀⟩ := front_mem ha hi
  have h := back_mem hj
  have hj' : j ≠ 0 := by omega
  simp [signedB, hi', hi₀, hj', not_lt.mpr h, not_le.mpr hi']

/-- The only symmetry needed across the cut is that of rows two and three of M.
They correspond to the two additional copies of the constant coordinate. -/
@[expose] def CrossSymm (x : SignedData R) : Prop :=
  ∀ i ∈ ({2, 3} : Finset ℕ), ∀ j < 13, x.M i j = x.M j i

private theorem signedB_cross {x : SignedData R} (hm : CrossSymm x)
    (s z k : R) {a : Fin 6} {b : Fin 9} {i j : Fin 19}
    (hi : i ∈ liftFiber (front a)) (hj : j ∈ liftFiber (back b)) :
    signedB x s z k i j = signedB x s z k j i := by
  have h := back_mem hj
  have hj' : j ≠ 0 := by omega
  by_cases ht : i.val < 6
  · simp [signedB, not_lt.mpr h, not_le.mpr ht, hj']
  have ha : a = 0 := Classical.byContradiction fun he => ht (front_mem he hi).1
  subst a
  have hi' : i = 8 ∨ i = 9 := by
    have hf : liftFiber (front 0) = {0, 8, 9} := by decide +kernel
    rw [hf] at hi
    simp only [mem_insert, mem_singleton] at hi
    exact hi.resolve_left (by omega)
  rcases hi' with rfl | rfl
  · have he := hm 2 (by simp) (j.val - 6) (by omega)
    norm_num [signedB, signedM, h, hj', he]
  · have he := hm 3 (by simp) (j.val - 6) (by omega)
    norm_num [signedB, signedM, h, hj', he]

private theorem signedMat_cross {x : SignedData R} (hm : CrossSymm x)
    (s z k : R) (a : Fin 6) (b : Fin 9) :
    signedMat x s z k (back b) (front a) = signedMat x s z k (front a) (back b) := by
  simp only [signedMat, signedLift, of_apply, liftTotal_eq]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [signedB_cross hm s z k hi hj]
  ring

theorem signedChain_sparse {x : SignedData R} (hm : CrossSymm x) (s : R) :
    SignedSparse (signedChain x s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi a b
    fin_cases i <;> simp [signedChain, signedMat_residual] at *
  · intro i a ha b
    fin_cases i <;> simp [signedChain, signedMat_zero x s _ _ a ha b]
  · intro i a b
    fin_cases i <;> simp [signedChain, signedMat_cross hm]

end Chain

theorem signedChain_posDef {x : SignedData ℝ} (hm : CrossSymm x) (s : ℝ)
    (hx : (signedX (signedChain x s)).PosDef) (hf : (signedSchur (signedChain x s)).PosDef) :
    (signedOperator (signedChain x s)).PosDef :=
  (signedOperator_posDef_iff (signedChain_sparse hm s)).mpr ⟨hx, hf⟩

/-! ## Rational control vertices -/

@[expose] noncomputable def realRow (r : SignedRow ℚ) : SignedRow ℝ :=
  fun i => (r i).map (Rat.cast : ℚ → ℝ)

/-- A rational solve with four right hand sides suffices. No nonsingular inverse
has to be reduced in the kernel. -/
@[expose] def checkSolve (r : SignedRow ℚ) (W : Matrix (Fin 4) (Fin 9) ℚ) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 9).all fun j =>
    decide ((W * signedX r) i j = signedQ r i j)

theorem checkSolve_sound {r : SignedRow ℚ} {W : Matrix (Fin 4) (Fin 9) ℚ}
    (h : checkSolve r W = true) (hx : (signedX (realRow r)).PosDef) :
    (W * (signedQ r)ᵀ).map (Rat.cast : ℚ → ℝ) =
      signedQ (realRow r) * (signedX (realRow r))⁻¹ * (signedQ (realRow r))ᵀ := by
  have he : W * signedX r = signedQ r := by
    simp only [checkSolve, List.all_eq_true, List.mem_finRange, forall_const,
      decide_eq_true_eq] at h
    exact Matrix.ext h
  let f := Rat.castHom ℝ
  have hw : W.map f * signedX (realRow r) = signedQ (realRow r) := by
    change W.map f * (signedX r).map f = (signedQ r).map f
    rw [← Matrix.map_mul, he]
  let _ := hx.isUnit.invertible
  change (W * (signedQ r)ᵀ).map f = _
  rw [Matrix.map_mul, ← hw, Matrix.mul_assoc (W.map f) (signedX (realRow r)),
    Matrix.mul_inv_of_invertible, Matrix.mul_one, hw]
  rfl

theorem signedSchurWith_real (r : SignedRow ℚ) (G : Matrix (Fin 4) (Fin 4) ℚ) :
    (signedSchurWith r G).map (Rat.cast : ℚ → ℝ) =
      signedSchurWith (realRow r) (G.map (Rat.cast : ℚ → ℝ)) := by
  have hv (ι : Type) [Zero ι] [DecidableEq ι] (i j : ι) :
      (vacuum ι ℚ i j : ℝ) = vacuum ι ℝ i j := by
    simp [vacuum, apply_ite Rat.cast]
  have hm (u : Fin 9) (i j : Site) : (massOver ℚ u i j : ℝ) = massOver ℝ u i j := by
    change (↑(↑(mass u i j) : ℚ) : ℝ) = (mass u i j : ℝ)
    simp
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [signedSchurWith, signedTop, signedY, signedCorrection, Matrix.map_apply,
    Matrix.sub_apply, Matrix.sum_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    submatrix_apply, Rat.cast_sub, Rat.cast_mul, Rat.cast_sum, hv, hm, realRow]

theorem signed_control_of_solve {r : SignedRow ℚ} {W : Matrix (Fin 4) (Fin 9) ℚ}
    (hc : checkSolve r W = true)
    (hx : ((signedX r).map (Rat.cast : ℚ → ℝ)).PosDef)
    (hs : ((signedSchurWith r (W * (signedQ r)ᵀ)).map (Rat.cast : ℚ → ℝ)).PosDef) :
    (signedX (realRow r)).PosDef ∧ (signedSchur (realRow r)).PosDef := by
  rw [signedSchurWith_real, checkSolve_sound hc hx] at hs
  exact ⟨hx, hs⟩

/-! ## The inverse corner in the original rational basis -/

noncomputable section

variable {d : ℕ} {A B : Square d}

/-- The mass-normalized and monic pencils have identical inverse corners.
Here B is the coefficient of the unscaled Lobatto symbol, with endpoints ±2. -/
theorem lobatto7_mass_upper_quadrature (hm : (A - (2 : ℝ) • B).PosDef)
    (hp : (A + (2 : ℝ) • B).PosDef) :
    let K := lobatto7B.map (Rat.cast : ℚ → ℝ) ⊗ₖ A - lobatto7J.map (Rat.cast : ℚ → ℝ) ⊗ₖ B
    K.PosDef ∧ ((K⁻¹).submatrix (fun i => (0, i)) (fun i => (0, i)) -
      ∫ y, (A - y • B)⁻¹ ∂semicircleAvgLaw).PosSemidef := by
  let M := (1 : Square 7) ⊗ₖ A - lobattoOperator 7 ⊗ₖ B
  let Q := weightsRoot ⊗ₖ (1 : Square d)
  have hu : IsUnit Q := weightsRoot_unit.kronecker isUnit_one
  have hs : Qᴴ = Q := by
    unfold Q
    rw [conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_eq_transpose_of_trivial, weightsRoot, diagonal_transpose]
  have hB : weightsRoot * weightsRoot = lobatto7B.map (Rat.cast : ℚ → ℝ) := by
    rw [weightsRoot_sq, lobatto7B]
    exact (diagonal_map (map_zero (Rat.castHom ℝ))).symm
  have he : Qᴴ * M * Q = lobatto7B.map (Rat.cast : ℚ → ℝ) ⊗ₖ A -
      lobatto7J.map (Rat.cast : ℚ → ℝ) ⊗ₖ B := by
    rw [hs]
    simp only [Q, M, Matrix.mul_sub, Matrix.sub_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, hB, lobatto7_scaled_edges]
  have hq : Q = diagonal (fun p => Real.sqrt (lobattoWeight 7 p.1 : ℝ)) := by
    unfold Q weightsRoot
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    simp
  have hi : M⁻¹ = Q * (Qᴴ * M * Q)⁻¹ * Qᴴ := by
    let _ := hu.invertible
    have hstar : IsUnit Qᴴ := hu.star
    let _ := hstar.invertible
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_cancel_left_of_invertible, Matrix.mul_inv_rev,
      Matrix.inv_mul_cancel_right_of_invertible]
  have hc : (M⁻¹).submatrix (fun i => (0, i)) (fun i => (0, i)) =
      ((Qᴴ * M * Q)⁻¹).submatrix (fun i => (0, i)) (fun i => (0, i)) := by
    rw [hi, hs, hq]
    ext i j
    simp [mul_diagonal, diagonal_mul, show lobattoWeight 7 0 = 1 by decide +kernel]
  obtain ⟨h₁, h₂⟩ := lobatto7_upper_quadrature hm hp
  dsimp only
  rw [← he, ← hc]
  exact ⟨hu.posDef_star_left_conjugate_iff.mpr h₁, h₂⟩

end

/-! ## Degree and interpolation

The longest series has fd terms. In the zeroth entry it is multiplied by
a quadratic. Away from zero it is multiplied by at most one linear factor,
and the lift can supply one more. This saves two degrees over a uniform
estimate on the entire 19 by 19 matrix followed by a dense lift.
-/

section Degree

open Polynomial

private def Deg (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ s, p.eval s = f s

namespace Deg

variable {n m : ℕ} {f g : ℝ → ℝ}

private theorem weaken (h : Deg n f) (le : n ≤ m) : Deg m f := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp.trans le, e⟩

private theorem fixed (c : ℝ) : Deg n (fun _ => c) :=
  ⟨C c, by simp, by simp⟩

private theorem arg : Deg 1 (fun s => s) := ⟨X, natDegree_X_le, by simp⟩

private theorem add (h : Deg n f) (k : Deg n g) : Deg n (fun s => f s + g s) := by
  obtain ⟨p, hp, e⟩ := h
  obtain ⟨q, hq, d⟩ := k
  exact ⟨p + q, (natDegree_add_le ..).trans (max_le hp hq), by simp [e, d]⟩

private theorem sub (h : Deg n f) (k : Deg n g) : Deg n (fun s => f s - g s) := by
  obtain ⟨p, hp, e⟩ := h
  obtain ⟨q, hq, d⟩ := k
  exact ⟨p - q, (natDegree_sub_le ..).trans (max_le hp hq), by simp [e, d]⟩

private theorem mul (h : Deg n f) (k : Deg m g) : Deg (n + m) (fun s => f s * g s) := by
  obtain ⟨p, hp, e⟩ := h
  obtain ⟨q, hq, d⟩ := k
  exact ⟨p * q, natDegree_mul_le_of_le hp hq, by simp [e, d]⟩

private theorem left (h : Deg n f) (a : ℝ) : Deg n (fun s => a * f s) := by
  simpa only [zero_add] using (fixed (n := 0) a).mul h

private theorem right (h : Deg n f) (a : ℝ) : Deg n (fun s => f s * a) :=
  h.mul (fixed (n := 0) a)

private theorem div (h : Deg n f) (a : ℝ) : Deg n (fun s => f s / a) := by
  simpa only [div_eq_mul_inv] using h.right a⁻¹

private theorem neg (h : Deg n f) : Deg n (fun s => -f s) := by
  simpa only [neg_one_mul] using h.left (-1)

private theorem sum {ι : Type*} (S : Finset ι) (u : ι → ℝ → ℝ)
    (h : ∀ i ∈ S, Deg n (u i)) : Deg n (fun s => ∑ i ∈ S, u i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (fixed (n := n) 0)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem series (l k : ℕ) (a : ℕ → ℝ) (hl : l + k ≤ n + 1) :
    Deg n (fun s => signedEval s l k a) := by
  simp only [signedEval, signedSum_eq]
  apply sum (range k) (fun i s => (signedCheb s (l + i)).1 * a i)
  intro i hi
  have hc (m : ℕ) : Deg m (fun s : ℝ => (signedCheb s m).1) ∧
      Deg (m + 1) (fun s : ℝ => (signedCheb s m).2) := by
    induction m with
    | zero => exact ⟨fixed _, arg⟩
    | succ m ih =>
      exact ⟨ih.2, (((arg.left 2).mul ih.2).weaken (by omega)).sub (ih.1.weaken (by omega))⟩
  have := mem_range.mp hi
  exact ((hc (l + i)).1.right _).weaken (by omega)

variable (x : SignedData ℝ) (z k : ℝ)

private theorem quadratic : Deg 2 (fun s => 2 * s * s - 1) :=
  ((arg.left 2).mul arg).sub (fixed _)

private theorem exchange (i : ℕ) : Deg 2 (fun s => signedExchange x s z k i) := by
  have h := ((((quadratic.add (fixed z)).div 2).right (x.exchange 0 i)).add
    (fixed (k * x.exchange 1 i)))
  have g := (fixed z).sub quadratic
  by_cases hi : i = 3
  · simp only [signedExchange, hi, ↓reduceIte]
    subst i
    exact h.sub (g.left _)
  · simp only [signedExchange, hi, ↓reduceIte]
    exact h.sub ((g.left _).right _)

private theorem eta (i : ℕ) : Deg 2 (fun s => signedEta x s z i) :=
  (((fixed _).add ((arg.right _).weaken (by decide))).add (quadratic.right _)).add (fixed _)

private theorem more (j : Fin 19) : Deg 5 (fun s => signedMore x s j) := by
  simp only [signedMore, signedSum_eq]
  apply sum (range 5) (fun i s =>
    signedEval s 2 4 (fun t => x.ext t i) * linksMat x.c (Fin.ofNat 5 i) j)
  exact fun _ _ => (series _ _ _ (by decide)).right _

private theorem residual (i j : ℕ) : Deg 2 (fun s => signedM x s i j) := by
  have t (c : ℝ) := (arg.right c).weaken (show 1 ≤ 2 by decide)
  have u (a b : ℕ) : Deg 2 (fun s =>
      if a = 0 ∧ (b = 8 ∨ b = 9) then s * (x.M 5 b + x.M 6 b) else 0) := by
    by_cases h : a = 0 ∧ (b = 8 ∨ b = 9)
    · simp only [h]
      exact t _
    · simp only [h, ↓reduceIte]
      exact fixed _
  unfold signedM
  apply sub
  · apply sub _ (u j i)
    apply sub _ (u i j)
    apply add (fixed _)
    by_cases h : i = 0 ∧ j = 0
    · simp only [h]
      exact t _
    · simp only [h, ↓reduceIte]
      exact fixed _
  · by_cases h : (i = 0 ∨ i = 8 ∨ i = 9) ∧ (j = 0 ∨ j = 8 ∨ j = 9)
    · simp only [h]
      exact (((t _).add (quadratic.right _)).left _).div _
    · simp only [h, ↓reduceIte]
      exact fixed _

private theorem head (i j : ℕ) : Deg 6 (fun s => signedD x s z k i j) := by
  let u (a b : ℕ) (s : ℝ) := signedAdjust x s z k a b
  have g (a b : ℕ) : Deg 6 (u a b) := by
    by_cases h : 1 ≤ a ∧ a ≤ 3
    · by_cases he : b = 4
      · simp only [u, signedAdjust, h, he, ↓reduceIte]
        exact ((exchange x z k _).left _).weaken (by decide)
      simp only [u, signedAdjust, h, he, ↓reduceIte]
      apply div
      apply right
      match b with
      | 0 | 1 | _ + 4 => exact fixed _
      | 2 => exact ((fixed z).sub (arg.left x.c)).weaken (by decide)
      | 3 => exact (((fixed z).sub (arg.left x.c)).left _).weaken (by decide)
    · simp only [u, signedAdjust, h, ↓reduceIte]
      exact fixed _
  exact (((series 0 7 _ (by decide)).sub (fixed _)).add (g i j)).add (g j i)

variable (hd : 6 ≤ x.fd)

include hd

private theorem seriesF (i : ℕ) : Deg (x.fd - 1) (fun s => signedF x s z k i) := by
  have h (a : ℕ → ℝ) := series (n := x.fd - 1) 0 x.fd a (by omega)
  exact (((h _).add ((h _).left z)).add ((h _).left k)).add ((h _).left (z * k))

private theorem ordinate :
    Deg x.fd (fun s => signedF x s z k 1 + z * x.gamma + k * x.delta -
      (s + x.c / 2) * signedF x s z k 2) :=
  ((((seriesF x z k hd 1).weaken (by omega)).add (fixed _)).add (fixed _)).sub
    (((arg.add (fixed _)).mul (seriesF x z k hd 2)).weaken (by omega))

private theorem line_zero : Deg (x.fd + 1) (fun s => signedLine x s z k 0) := by
  have p := ((arg.mul arg).add ((arg.left x.c).weaken (by decide))).add
    (fixed ((1 + x.c * x.c) / 2))
  have y := (arg.add (fixed x.c)).mul (ordinate x z k hd)
  have h := (y.weaken (show 1 + x.fd ≤ x.fd + 1 by omega)).add
    ((p.mul (seriesF x z k hd 2)).weaken (by omega))
  have shift := (fixed (k * x.lam 0)).add ((arg.right z).right (x.sigma 0))
  exact ((h.left 2).sub (series 4 3 _ (by omega))).sub (shift.weaken (by omega))

set_option maxHeartbeats 1200000 in
-- Resolve the nineteen vector projections after isolating the common series.
private theorem line_other (j : Fin 19) (hj : j ≠ 0) :
    Deg x.fd (fun s => signedLine x s z k j) := by
  have hf (i) := (seriesF x z k hd i).weaken (show x.fd - 1 ≤ x.fd by omega)
  have hy := ordinate x z k hd
  have he (i) := (eta x z i).weaken (show 2 ≤ x.fd by omega)
  have hg (i) := exchange x z k i
  simp only [signedLine, hj, ↓reduceIte]
  apply add
  · apply sub
    · apply add ((more x _).weaken (by omega))
      fin_cases j
      all_goals
        first
        | exact fixed _
        | exact ((hf 0).sub (((hf 2).left x.c).div 2)).neg
        | exact (hf 3).neg
        | exact (hf 4).neg
        | exact hy.left (-2)
        | exact (hf 2).left (-4)
        | exact hf 0
        | exact hf 1
        | exact hf 2
        | exact hf 3
        | exact hf 4
        | exact he 0
        | exact he 1
        | exact he 2
    · by_cases hj' : j.val < 4
      · simp only [hj', ↓reduceIte]
        exact ((fixed _).add ((arg.right z).right _)).weaken (by omega)
      · simp only [hj', ↓reduceIte]
        exact fixed _
  · have t (a : ℝ) := ((hg 3).left a).neg.weaken (show 2 ≤ x.fd by omega)
    have u (i : ℕ) := ((arg.add (fixed x.c)).mul (hg i)).weaken (show 1 + 2 ≤ x.fd by omega)
    fin_cases j <;> first
      | exact fixed _
      | exact u 0
      | exact u 1
      | exact u 2
      | exact t (3 / 4 * x.c)
      | exact t (3 / 2)

private theorem weighted (i j : Fin 19) :
    Deg (x.fd + 1) (fun s => liftScale s i * signedB x s z k i j * liftScale s j) := by
  have base : Deg 6 (fun s => if i.val < 6 ∧ j.val < 6 then signedD x s z k i j
      else if 6 ≤ i.val ∧ 6 ≤ j.val then signedM x s (i.val - 6) (j.val - 6) else 0) := by
    by_cases h : i.val < 6 ∧ j.val < 6
    · simp only [h]
      exact head x z k _ _
    · simp only [h, ↓reduceIte]
      by_cases g : 6 ≤ i.val ∧ 6 ≤ j.val
      · simp only [g]
        exact (residual x _ _).weaken (by decide)
      · simp only [g, ↓reduceIte]
        exact fixed _
  have ls (a : Fin 19) : Deg 1 (fun s : ℝ => liftScale s a) := by
    by_cases h : a = 9 ∨ a = 11
    · simp only [liftScale, h, ↓reduceIte]
      exact arg
    · simp only [liftScale, h, ↓reduceIte]
      exact fixed _
  have h0 (s : ℝ) : liftScale s 0 = 1 := by norm_num [liftScale]
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp only [h0, one_mul, mul_one]
      exact (base.weaken (by omega)).add (line_zero x z k hd)
    · simp only [h0, one_mul]
      exact ((base.weaken hd).add (line_other x z k hd j hj)).mul (ls j)
  by_cases hj : j = 0
  · subst j
    simp only [h0, mul_one, signedB, of_apply, hi, ↓reduceIte]
    exact ((ls i).mul ((base.weaken hd).add (line_other x z k hd i hi))).weaken (by omega)
  by_cases hl : i.val < 6 ∧ j.val < 6
  · have gi (s : ℝ) : liftScale s i = 1 := ite_eq_right (by omega)
    have gj (s : ℝ) : liftScale s j = 1 := ite_eq_right (by omega)
    simp only [gi, gj, one_mul, mul_one, signedB, of_apply, hi, hj, ↓reduceIte, add_zero]
    exact base.weaken (by omega)
  simp only [signedB, of_apply, hi, hj, hl, ↓reduceIte, add_zero]
  by_cases hb : 6 ≤ i.val ∧ 6 ≤ j.val
  · simp only [hb]
    exact (((ls i).mul (residual x _ _)).mul (ls j)).weaken (by omega)
  · simp only [hb, ↓reduceIte, mul_zero, zero_mul]
    exact fixed _

private theorem mat (i j : Fin 15) : Deg (x.fd + 1) (fun s => signedMat x s z k i j) := by
  simp only [signedMat, signedLift, of_apply, liftTotal_eq]
  refine sum (liftFiber j) (fun b s => ∑ a ∈ liftFiber i,
    liftScale s a * signedB x s z k a b * liftScale s b) fun b _ => ?_
  exact sum (liftFiber i) (fun a s => liftScale s a * signedB x s z k a b * liftScale s b)
    fun a _ => weighted x z k hd a b

end Deg

/-- The interpolation degree is 15 for fourteen terms of F and 13 for twelve. -/
theorem signedChain_polynomial (x : SignedData ℝ) (hd : 6 ≤ x.fd) (a : Fin 5)
    (i j : Fin 15) :
    ∃ p : ℝ[X], p.natDegree ≤ x.fd + 1 ∧ ∀ s, p.eval s = signedChain x s a i j := by
  have h (z k : ℝ) := Deg.mat x z k hd i j
  change Deg (x.fd + 1) (fun s => signedChain x s a i j)
  fin_cases a
  · exact h 0 0
  · exact (h 1 0).sub (h 0 0)
  · exact (h 0 1).sub (h 0 0)
  · exact (((h 1 1).sub (h 1 0)).sub (h 0 1)).add (h 0 0)
  · change Deg (x.fd + 1) (fun s => padT (signedT x s) i j)
    by_cases hi : i.val < 6
    · by_cases hj : j.val < 6
      · simp only [padT, of_apply, hi, hj, ↓reduceDIte, signedT]
        exact Deg.series _ _ _ (by omega)
      · simp only [padT, of_apply, hi, hj, ↓reduceDIte]
        exact Deg.fixed _
    · simp only [padT, of_apply, hi, ↓reduceDIte]
      exact Deg.fixed _

private theorem bernstein_degree {d : ℕ} (U : Fin (d + 1) → SignedRow ℝ)
    (a b : ℝ) (m : Fin 5) (i j : Fin 15) :
    Deg d (fun s => signedBernstein U a b s m i j) := by
  let t : ℝ[X] := (X - C a) * C (b - a)⁻¹
  have ht : t.natDegree ≤ 1 := (natDegree_mul_C_le ..).trans
    ((natDegree_sub_le ..).trans (max_le natDegree_X_le (by simp)))
  have hu : (1 - t).natDegree ≤ 1 := (natDegree_sub_le ..).trans (max_le (by simp) ht)
  let P (k : Fin (d + 1)) : ℝ[X] :=
    t ^ k.val * (1 - t) ^ (d - k.val) * C (d.choose k.val : ℝ) * C (U k m i j)
  refine ⟨∑ k, P k, natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
  · intro k _
    refine (natDegree_mul_C_le ..).trans ((natDegree_mul_C_le ..).trans ?_)
    exact (natDegree_mul_le_of_le (natDegree_pow_le_of_le k.val ht)
      (natDegree_pow_le_of_le (d - k.val) hu)).trans (by omega)
  · intro s
    simp only [P, t, eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_one, eval_X,
      eval_C, signedBernstein, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, bernsteinBasis, smul_eq_mul, div_eq_mul_inv]

/-- It suffices to verify a proposed control table on any d+1 distinct inputs. -/
theorem signedChain_eq_bernstein_of_nodes {d : ℕ} (x : SignedData ℝ)
    (hd : 6 ≤ x.fd) (hle : x.fd + 1 ≤ d) (U : Fin (d + 1) → SignedRow ℝ)
    {a b : ℝ} (z : Fin (d + 1) → ℝ) (hz : Function.Injective z)
    (h : ∀ l, signedChain x (z l) = signedBernstein U a b (z l)) (s : ℝ) :
    signedChain x s = signedBernstein U a b s := by
  funext m
  ext i j
  obtain ⟨p, dp, hp⟩ := signedChain_polynomial x hd m i j
  obtain ⟨q, dq, hq⟩ := bernstein_degree U a b m i j
  have he := eq_of_natDegree_lt_card_of_eval_eq p q hz
    (fun l => by rw [hp, h, hq]) (by
      rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le (dp.trans hle) dq))
  rw [← hp, he]
  exact hq s

/-- One subinterval of the final test. The control hypotheses concern 9 by 9
and 168 by 168 matrices only. -/
theorem signedChain_interval {d : ℕ} (x : SignedData ℝ) (hm : CrossSymm x)
    (hd : 6 ≤ x.fd) (hle : x.fd + 1 ≤ d) (U : Fin (d + 1) → SignedRow ℝ)
    {a b : ℝ} (z : Fin (d + 1) → ℝ) (hz : Function.Injective z)
    (h : ∀ l, signedChain x (z l) = signedBernstein U a b (z l))
    (hc : ∀ i, (signedX (U i)).PosDef ∧ (signedSchur (U i)).PosDef)
    (hab : a < b) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    (signedOperator (signedChain x s)).PosDef := by
  rw [signedOperator_posDef_iff (signedChain_sparse hm s),
    signedChain_eq_bernstein_of_nodes x hd hle U z hz h]
  exact signed_bernstein_posDef U hc hab hs

end Degree

/-! ## Casting rational samples -/

@[expose] noncomputable def SignedData.real (x : SignedData ℚ) : SignedData ℝ where
  c := x.c
  gamma := x.gamma
  delta := x.delta
  slopeM := x.slopeM
  second := x.second
  d i j k := x.d i j k
  T i j k := x.T i j k
  U i j := x.U i j
  M i j := x.M i j
  fd := x.fd
  F i j := x.F i j
  sigma i := x.sigma i
  lam i := x.lam i
  eta i j := x.eta i j
  high i := x.high i
  ext i j := x.ext i j
  P i j k := x.P i j k
  exchange i j := x.exchange i j
  extraZ i := x.extraZ i

section Casting

variable (x : SignedData ℚ) (s z k : ℚ)

private theorem cast_cheb (n : ℕ) :
    ((signedCheb s n).1 : ℝ) = (signedCheb (s : ℝ) n).1 ∧
    ((signedCheb s n).2 : ℝ) = (signedCheb (s : ℝ) n).2 := by
  induction n with
  | zero => simp [signedCheb]
  | succ n ih => simp only [signedCheb, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
      ih.1, ih.2, and_self]

private theorem cast_eval (l n : ℕ) (a : ℕ → ℚ) :
    ((signedEval s l n a : ℚ) : ℝ) = signedEval (s : ℝ) l n (fun i => a i) := by
  simp only [signedEval, signedSum_eq, Rat.cast_sum, Rat.cast_mul, (cast_cheb s _).1]

private theorem cast_links (i j) :
    ((linksMat x.c i j : ℚ) : ℝ) = linksMat (x.c : ℝ) i j := by
  fin_cases i <;> simp [linksMat, apply_ite Rat.cast]

private theorem cast_more (j) :
    ((signedMore x s j : ℚ) : ℝ) = signedMore x.real s j := by
  simp only [signedMore, signedSum_eq, Rat.cast_sum, Rat.cast_mul, cast_eval, cast_links]
  rfl

private theorem cast_F (i) :
    ((signedF x s z k i : ℚ) : ℝ) = signedF x.real s z k i := by
  simp only [signedF, Rat.cast_add, Rat.cast_mul, cast_eval]
  rfl

private theorem cast_exchange (i) :
    ((signedExchange x s z k i : ℚ) : ℝ) = signedExchange x.real s z k i := by
  simp [signedExchange, SignedData.real, apply_ite Rat.cast]

private theorem cast_eta (i) :
    ((signedEta x s z i : ℚ) : ℝ) = signedEta x.real s z i := by
  simp [signedEta, SignedData.real]

private theorem cast_adjust (i j) :
    ((signedAdjust x s z k i j : ℚ) : ℝ) = signedAdjust x.real s z k i j := by
  match j with
  | 0 | 1 | 2 | 3 | _ + 4 =>
    simp [signedAdjust, apply_ite Rat.cast, cast_exchange, SignedData.real]

private theorem cast_D (i j) : ((signedD x s z k i j : ℚ) : ℝ) = signedD x.real s z k i j := by
  simp only [signedD, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, apply_ite Rat.cast,
    Rat.cast_zero, cast_eval, cast_adjust]
  rfl

private theorem cast_M (i j) : ((signedM x s i j : ℚ) : ℝ) = signedM x.real s i j := by
  simp [signedM, SignedData.real, apply_ite Rat.cast]

set_option maxHeartbeats 1600000 in
-- Evaluate the row projections, leaving all series abstract.
private theorem cast_line (j) :
    ((signedLine x s z k j : ℚ) : ℝ) = signedLine x.real s z k j := by
  fin_cases j <;>
    simp [signedLine, cast_F, cast_exchange, cast_more, cast_eta, cast_eval, SignedData.real]

private theorem cast_B (i j) :
    ((signedB x s z k i j : ℚ) : ℝ) = signedB x.real s z k i j := by
  simp only [signedB, Matrix.of_apply, Rat.cast_add, apply_ite Rat.cast, cast_D,
    cast_M, cast_line, Rat.cast_zero]

theorem signedMat_real :
    (signedMat x s z k).map (Rat.cast : ℚ → ℝ) = signedMat x.real s z k := by
  ext i j
  simp only [signedMat, signedLift, of_apply, liftTotal_eq, Matrix.map_apply, Rat.cast_sum,
    Rat.cast_mul, cast_B, liftScale, apply_ite Rat.cast, Rat.cast_one]

theorem signedChain_real :
    realRow (signedChain x s) = signedChain x.real s := by
  have hm (u v : ℚ) (i j) :
      ((signedMat x s u v i j : ℚ) : ℝ) = signedMat x.real s u v i j :=
    congrArg (fun A => A i j) (signedMat_real x s u v)
  funext i
  ext j l
  fin_cases i <;> simp [realRow, signedChain, hm, padT, signedT, cast_eval, SignedData.real,
    apply_ite Rat.cast]

end Casting

/-- Rational Bernstein evaluation for checking individual interpolation nodes. -/
@[expose] def signedBernsteinQ {d : ℕ} (U : Fin (d + 1) → SignedRow ℚ)
    (a b s : ℚ) : SignedRow ℚ :=
  let t := (s - a) / (b - a)
  ∑ i : Fin (d + 1), (t ^ i.val * (1 - t) ^ (d - i.val) * d.choose i.val) • U i

theorem signedBernsteinQ_real {d : ℕ} (U : Fin (d + 1) → SignedRow ℚ) (a b s : ℚ) :
    realRow (signedBernsteinQ U a b s) =
      signedBernstein (fun i => realRow (U i)) a b s := by
  funext m
  ext i j
  simp [signedBernsteinQ, realRow, signedBernstein, bernsteinBasis, Matrix.sum_apply]

/-- The rational hypotheses are equalities at distinct nodes and four linear solves
per vertex. The only positive definiteness checks are on X and the reduced matrix. -/
theorem signedChain_interval_rat {d : ℕ} (x : SignedData ℚ) (hm : CrossSymm x)
    (hd : 6 ≤ x.fd) (hle : x.fd + 1 ≤ d) (U : Fin (d + 1) → SignedRow ℚ)
    {a b : ℚ} (z : Fin (d + 1) → ℚ) (hz : Function.Injective z)
    (h : ∀ l, signedChain x (z l) = signedBernsteinQ U a b (z l))
    (W : Fin (d + 1) → Matrix (Fin 4) (Fin 9) ℚ)
    (hw : ∀ i, checkSolve (U i) (W i) = true)
    (hx : ∀ i, ((signedX (U i)).map (Rat.cast : ℚ → ℝ)).PosDef)
    (hs : ∀ i, ((signedSchurWith (U i) (W i * (signedQ (U i))ᵀ)).map
      (Rat.cast : ℚ → ℝ)).PosDef) (hab : a < b) {s : ℝ} (ht : s ∈ Set.Icc (a : ℝ) b) :
    (signedOperator (signedChain x.real s)).PosDef := by
  have hr : CrossSymm x.real := fun i hi j hj => congrArg (Rat.cast : ℚ → ℝ) (hm i hi j hj)
  refine signedChain_interval x.real hr hd hle (fun i => realRow (U i))
    (fun i => (z i : ℝ)) (Rat.cast_injective.comp hz) ?_
    (fun i => signed_control_of_solve (hw i) (hx i) (hs i)) (Rat.cast_lt.mpr hab) ht
  intro l
  rw [← signedChain_real, h, signedBernsteinQ_real]

end Paley.Higher.FinalSigned
