/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedBernsteinEngine
public import Paley.Higher.BernsteinMatrixCert

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Decoupling the signed chain

Evaluation in the two monic bases diagonalizes the nine product masses.
Only the subtraction at the vacuum couples sites. The same six-vector, the weighted
mean of the leading coordinates, goes into every local bordered form.
This gives a certificate with 28 blocks of order 21 and one of order six.
-/

public section

set_option linter.mathlibStandardSet true

namespace Paley.Higher.FinalSigned

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open scoped Kronecker

noncomputable section

/-! ## The two quadratures -/

@[expose] def zRoot (large : Bool) : ℝ :=
  (273 + if large then √24073 else -√24073) / 212

@[expose] def zNode : Fin 7 → ℝ :=
  ![0, -√(zRoot false), √(zRoot false), -√(zRoot true), √(zRoot true), -2, 2]

@[expose] def zAtom (large : Bool) : ℝ :=
  48487 / 323904 + (if large then -1 else 1) * 681109 * √24073 / 1113905856

@[expose] def zWeight : Fin 7 → ℝ :=
  ![179 / 448, zAtom false, zAtom false, zAtom true, zAtom true, 77 / 92544, 77 / 92544]

theorem zRoot_eq (b : Bool) : 106 * zRoot b ^ 2 - 273 * zRoot b + 119 = 0 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 24073 by norm_num)
  cases b <;> simp only [zRoot, Bool.false_eq_true, ↓reduceIte] <;>
    linear_combination h / 424

/-- Both roots of the quadratic in the squared interior nodes. -/
theorem zRoot_iff (r : ℝ) : 106 * r ^ 2 - 273 * r + 119 = 0 ↔
    r = zRoot false ∨ r = zRoot true := by
  have h : (r - zRoot false) * (r - zRoot true) =
      (106 * r ^ 2 - 273 * r + 119) / 106 := by
    simp only [zRoot, Bool.false_eq_true, ↓reduceIte]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 24073 by norm_num)
    linear_combination -hs / 44944
  rw [← sub_eq_zero (a := r) (b := zRoot false), ← sub_eq_zero (a := r) (b := zRoot true),
    ← mul_eq_zero, h,
    div_eq_zero_iff, or_iff_left (by norm_num : (106 : ℝ) ≠ 0)]

private theorem discr_box : 1551547614480458024722 / 10 ^ 19 ≤ √(24073 : ℝ) ∧
    √(24073 : ℝ) ≤ 1551547614480458024723 / 10 ^ 19 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

theorem zRoot_pos (b : Bool) : 0 < zRoot b := by
  cases b <;> simp only [zRoot, Bool.false_eq_true, ↓reduceIte] <;>
    linarith only [discr_box.1, discr_box.2]

theorem zWeight_sum : ∑ r, zWeight r = 1 := by
  norm_num [Fin.sum_univ_succ, zWeight, zAtom]
  ring

theorem kWeight_eq : ∀ q, kWeight q =
    ![49896 / 100223, 49896 / 100223, 431 / 200446, 431 / 200446] q := by
  decide +kernel

theorem kNode_eq :
    kNode = ![-√2177 / 100, √2177 / 100, -16 / 5, 16 / 5] := by
  have h : √(kInnerSq : ℝ) = √2177 / 100 := by
    norm_num [kInnerSq, Real.sqrt_div]
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  funext i
  fin_cases i <;> norm_num [kNode, h, kRadius, neg_div]

/-- Common radius of the rational node boxes. -/
@[expose] def nodeRadius : ℚ := 1 / 10 ^ 18

@[expose] def zMid : Fin 7 → ℚ :=
  ![0, -745569424503513913 / 10 ^ 18, 745569424503513913 / 10 ^ 18,
    -1421125586061522789 / 10 ^ 18, 1421125586061522789 / 10 ^ 18, -2, 2]

@[expose] def kMid : Fin 4 → ℚ :=
  ![-466583325891528190 / 10 ^ 18, 466583325891528190 / 10 ^ 18, -16 / 5, 16 / 5]

@[expose] def zLo (r : Fin 7) := zMid r - nodeRadius
@[expose] def zHi (r : Fin 7) := zMid r + nodeRadius
@[expose] def kLo (q : Fin 4) := kMid q - nodeRadius
@[expose] def kHi (q : Fin 4) := kMid q + nodeRadius

@[expose] def wzHi : Fin 7 → ℚ :=
  ![399553571428571430 / 10 ^ 18, 244566536703005743 / 10 ^ 18,
    244566536703005743 / 10 ^ 18, 54824640929873137 / 10 ^ 18,
    54824640929873137 / 10 ^ 18, 832036652835410 / 10 ^ 18, 832036652835410 / 10 ^ 18]

@[expose] def wzLo (r : Fin 7) := wzHi r - 2 * nodeRadius

theorem node_widths : (∀ r, zHi r - zLo r < 1 / 10 ^ 13 ∧
    wzHi r - wzLo r < 1 / 10 ^ 13 ∧ 0 < wzLo r) ∧
    ∀ q, kHi q - kLo q < 1 / 10 ^ 13 := by
  decide +kernel

private theorem sqrt_box {l h x : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h)
    (ha : l ^ 2 ≤ x) (hb : x ≤ h ^ 2) : l ≤ √x ∧ √x ≤ h :=
  ⟨(Real.le_sqrt hl ((sq_nonneg _).trans ha)).mpr ha, Real.sqrt_le_iff.mpr ⟨hh, hb⟩⟩

theorem zNode_box (r : Fin 7) : zNode r ∈ Set.Icc (zLo r : ℝ) (zHi r) := by
  have h₁ : 745569424503513912 / 10 ^ 18 ≤ √(zRoot false) ∧
      √(zRoot false) ≤ 745569424503513914 / 10 ^ 18 := by
    apply sqrt_box <;> norm_num [zRoot] <;> linarith only [discr_box.1, discr_box.2]
  have h₂ : 1421125586061522788 / 10 ^ 18 ≤ √(zRoot true) ∧
      √(zRoot true) ≤ 1421125586061522790 / 10 ^ 18 := by
    apply sqrt_box <;> norm_num [zRoot] <;> linarith only [discr_box.1, discr_box.2]
  fin_cases r <;> norm_num [zNode, zLo, zHi, zMid, nodeRadius, Set.mem_Icc] <;>
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

theorem kNode_box (q : Fin 4) : kNode q ∈ Set.Icc (kLo q : ℝ) (kHi q) := by
  have h : 466583325891528189 / 10 ^ 18 ≤ √(kInnerSq : ℝ) ∧
      √(kInnerSq : ℝ) ≤ 466583325891528191 / 10 ^ 18 := by
    apply sqrt_box <;> norm_num [kInnerSq]
  fin_cases q <;>
    norm_num [kNode, kLo, kHi, kMid, nodeRadius, kRadius, Set.mem_Icc] <;>
    constructor <;> linarith only [h.1, h.2]

theorem zWeight_box (r : Fin 7) : zWeight r ∈ Set.Icc (wzLo r : ℝ) (wzHi r) := by
  fin_cases r <;> norm_num [zWeight, zAtom, wzLo, wzHi, nodeRadius, Set.mem_Icc] <;>
    constructor <;> linarith only [discr_box.1, discr_box.2]

theorem zWeight_pos (r : Fin 7) : 0 < zWeight r :=
  lt_of_lt_of_le (Rat.cast_pos.mpr (node_widths.1 r).2.2) (zWeight_box r).1

/-- The columns are the monic polynomials of degrees zero through six. -/
@[expose] def zPoly (x : ℝ) : Fin 7 → ℝ :=
  ![1, x, x ^ 2 - 1 / 2, x * (x ^ 2 - 5 / 4),
    (x ^ 2) ^ 2 - 25 * x ^ 2 / 12 + 5 / 12,
    x * ((x ^ 2) ^ 2 - 119 * x ^ 2 / 40 + 49 / 32),
    (x ^ 2) ^ 3 - 833 * (x ^ 2) ^ 2 / 214 + 2947 * x ^ 2 / 856 - 1309 / 3424]

@[expose] def zBasis : Square 7 := of fun i => zPoly (zNode i)

@[expose] def castMass {n : ℕ} : Matrix (Fin n) (Fin n) ℚ →+* Square n :=
  (Rat.castHom ℝ).mapMatrix

private theorem zNode_poly (i : Fin 7) :
    zNode i * (zNode i ^ 2 - 4) *
      (106 * zNode i ^ 4 - 273 * zNode i ^ 2 + 119) = 0 := by
  have h (b : Bool) :
      106 * √(zRoot b) ^ 4 - 273 * √(zRoot b) ^ 2 + 119 = 0 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (zRoot_pos b).le]
    exact zRoot_eq b
  fin_cases i <;> norm_num [zNode, h, show ∀ x : ℝ, (-x) ^ 4 = x ^ 4 by intro x; ring]

private def zStep : Fin 7 → ℚ :=
  ![0, 1 / 2, 3 / 4, 5 / 6, 107 / 120, 3927 / 4280, 15215 / 5671]

private theorem monic_entry (i j : Fin 7) :
    castMass (lobattoMonic 7) i j =
      if i.val + 1 = j.val then (zStep j : ℝ) else if j.val + 1 = i.val then 1 else 0 := by
  have h : ∀ k : Fin 7, (lobattoJacobi 7)[k.val]! = zStep k := by decide +kernel
  change (↑(lobattoMonic 7 i j) : ℝ) = _
  simp [lobattoMonic, h, apply_ite Rat.cast]

theorem zBasis_diagonalizes :
    SemiconjBy zBasis (castMass (lobattoMonic 7)) (diagonal zNode) := by
  unfold SemiconjBy
  ext i j
  rw [diagonal_mul, Matrix.mul_apply]
  fin_cases j <;> norm_num [Fin.sum_univ_succ, monic_entry, zStep, zBasis, zPoly]
  all_goals first | ring1 | linear_combination -zNode_poly i / 106

set_option maxHeartbeats 800000 in
-- The first row needs only three even moments. Symmetry kills the odd ones.
private theorem zMean (j : Fin 7) :
    ∑ r, zWeight r * zBasis r j = if j = 0 then 1 else 0 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 24073 by norm_num)
  fin_cases j <;>
    norm_num [Fin.sum_univ_succ, zWeight, zAtom, zBasis, zPoly, zNode,
      Real.sq_sqrt (zRoot_pos _).le] <;> norm_num [zRoot]
  · ring
  · linear_combination (-681109 / 59037010368) * h
  · linear_combination (143526631 / 18773769297024) * h
  · linear_combination
      (161910602973 / 13519497864561664 - 681109 * √24073 ^ 2 / 2653359393979392) * h

private theorem jacobi_unique (D : Square 7) (h₀ : ∀ j, D 0 j = 0)
    (h : (castMass (lobattoMonic 7))ᵀ * D = D * castMass (lobattoMonic 7)) : D = 0 := by
  suffices ∀ n : ℕ, ∀ i : Fin 7, i.val ≤ n → ∀ j, D i j = 0 from
    Matrix.ext fun i j => this i.val i le_rfl j
  intro n
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := Fin.ext (by omega)
    exact this ▸ h₀
  | succ n ih =>
    intro i hi j
    by_cases he : i.val ≤ n
    · exact ih i he j
    let a : Fin 7 := ⟨n, by omega⟩
    have ha : a.val = n := rfl
    have hp := congrArg (fun M : Square 7 => M a j) h
    simp only [Matrix.mul_apply, transpose_apply, ih a ha.le, zero_mul, sum_const_zero] at hp
    rw [sum_eq_single_of_mem i (mem_univ i), monic_entry, ite_eq_right (by omega),
      ite_eq_left (by omega), one_mul] at hp
    · exact hp
    intro k _ hk
    rw [monic_entry]
    split
    · rw [ih k (by omega), mul_zero]
    · rw [ite_eq_right (by omega), zero_mul]

private theorem zSelfAdjoint :
    (castMass (lobattoMonic 7))ᵀ * castMass lobatto7B =
      castMass lobatto7B * castMass (lobattoMonic 7) := by
  have hb : lobatto7B * lobattoMonic 7 = lobatto7J := by
    rw [← lobatto7_monic, ← lobatto7B_inv]
    let _ := lobatto7B_posDef.isUnit.invertible
    exact mul_inv_cancel_left_of_invertible _ _
  have hs := congrArg Matrix.transpose hb
  rw [transpose_mul, lobatto7B_symm.eq, lobatto7J_symm.eq] at hs
  rw [← map_mul, hb, ← hs, map_mul]
  rfl

theorem zBasis_gram :
    zBasisᵀ * diagonal zWeight * zBasis = castMass lobatto7B := by
  apply sub_eq_zero.mp
  apply jacobi_unique
  · intro j
    have he : castMass lobatto7B 0 j = if j = 0 then 1 else 0 := by
      change (↑(lobatto7B 0 j) : ℝ) = _
      simp [lobatto7B, diagonal_apply, eq_comm, apply_ite Rat.cast,
        show lobattoWeight 7 0 = 1 by decide +kernel]
    rw [Matrix.sub_apply, he, sub_eq_zero, ← zMean, Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, show ∀ i, zBasis i 0 = 1 from fun _ => rfl,
      one_mul]
  · have ht := congrArg Matrix.transpose zBasis_diagonalizes.eq
    rw [transpose_mul, transpose_mul, diagonal_transpose] at ht
    rw [Matrix.mul_sub, Matrix.sub_mul, zSelfAdjoint, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ht, Matrix.mul_assoc zBasisᵀ, diagonal_mul_diagonal,
      Matrix.mul_assoc _ zBasis, zBasis_diagonalizes.eq,
      ← Matrix.mul_assoc _ (diagonal zNode), Matrix.mul_assoc zBasisᵀ (diagonal zWeight),
      diagonal_mul_diagonal]
    simp only [mul_comm]

private theorem cast_diagonal {n : ℕ} (f : Fin n → ℚ) :
    castMass (diagonal f) = diagonal fun i => (f i : ℝ) :=
  diagonal_map (map_zero (Rat.castHom ℝ))

theorem zBasis_unit : IsUnit zBasis := by
  have hu := lobatto7B_posDef.isUnit.map castMass
  rw [← zBasis_gram] at hu
  exact isUnit_of_mul_isUnit_right hu

/-- A weighted evaluation basis simultaneously represents the zeroth, first and
second powers of the coordinate. -/
@[expose] def momentMass {n : ℕ} (E : Square n) (w x : Fin n → ℝ) (j : ℕ) :=
  Eᵀ * diagonal (fun i => w i * x i ^ j) * E

private theorem three_masses {n : ℕ} (B J : Matrix (Fin n) (Fin n) ℚ)
    (E : Square n) (w x : Fin n → ℝ) (hb : B.PosDef)
    (hg : Eᵀ * diagonal w * E = castMass B)
    (he : SemiconjBy E (castMass (B⁻¹ * J)) (diagonal x)) :
    castMass B = momentMass E w x 0 ∧ castMass J = momentMass E w x 1 ∧
    castMass (J * B⁻¹ * J) = momentMass E w x 2 := by
  let _ := hb.isUnit.invertible
  have h (j : ℕ) : momentMass E w x j = castMass B * castMass (B⁻¹ * J) ^ j := by
    rw [← hg, Matrix.mul_assoc, (he.pow_right j).eq, diagonal_pow, ← Matrix.mul_assoc,
      Matrix.mul_assoc Eᵀ, diagonal_mul_diagonal]
    rfl
  simp only [h, pow_zero, Matrix.mul_one, pow_one, sq, ← map_mul, ← Matrix.mul_assoc,
    mul_inv_of_invertible, Matrix.one_mul, and_self]

theorem lobatto7_masses :
    castMass lobatto7B = momentMass zBasis zWeight zNode 0 ∧
    castMass lobatto7J = momentMass zBasis zWeight zNode 1 ∧
    castMass lobatto7J2 = momentMass zBasis zWeight zNode 2 := by
  rw [lobatto7J2_eq]
  apply three_masses _ _ _ _ _ lobatto7B_posDef zBasis_gram
  rw [lobatto7B_inv, lobatto7_monic]
  exact zBasis_diagonalizes

@[expose] def kW (q : Fin 4) : ℝ := kWeight q

theorem kRule4_masses :
    castMass kRule4V = momentMass kBasis kW kNode 0 ∧
    castMass kRule4K = momentMass kBasis kW kNode 1 ∧
    castMass kRule4K2 = momentMass kBasis kW kNode 2 := by
  rw [kRule4K2_eq]
  apply three_masses _ _ _ _ _ kRule4V_posDef
  · rw [kRule4V, cast_diagonal]
    exact kBasis_gram
  · rw [kRule4V_inv]
    exact kRule4_diagonalizes

/-- Orthogonal change of coordinates on the normalized Jacobi matrix. -/
@[expose] def zOrtho : Square 7 :=
  diagonal (fun i => √(zWeight i)) * zBasis * weightsRoot⁻¹

private theorem zOrtho_pull (j : ℕ) :
    zOrthoᵀ * diagonal (fun i => zNode i ^ j) * zOrtho =
      weightsRoot⁻¹ * momentMass zBasis zWeight zNode j * weightsRoot⁻¹ := by
  let R := diagonal fun i => √(zWeight i)
  let L := diagonal fun i => zNode i ^ j
  have he : R * L * R = diagonal fun i => zWeight i * zNode i ^ j := by
    rw [show R = diagonal (fun i => √(zWeight i)) from rfl,
      show L = diagonal (fun i => zNode i ^ j) from rfl, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => by
      rw [mul_right_comm, Real.mul_self_sqrt (zWeight_pos i).le])
  have ht : weightsRootᵀ = weightsRoot := diagonal_transpose _
  change (R * zBasis * weightsRoot⁻¹)ᵀ * L * (R * zBasis * weightsRoot⁻¹) = _
  rw [transpose_mul, transpose_mul, transpose_nonsing_inv, ht,
    show Rᵀ = R from diagonal_transpose _, momentMass, ← he]
  simp only [Matrix.mul_assoc]

theorem zOrtho_orthogonal : zOrthoᵀ * zOrtho = 1 ∧ zOrtho * zOrthoᵀ = 1 := by
  have h := zOrtho_pull 0
  let _ := weightsRoot_unit.invertible
  rw [← lobatto7_masses.1, lobatto7B, cast_diagonal, ← weightsRoot_sq,
    inv_mul_cancel_left_of_invertible, mul_inv_of_invertible] at h
  simp only [pow_zero, diagonal_one, Matrix.mul_one] at h
  exact ⟨h, mul_eq_one_comm.mp h⟩

theorem lobatto7_orthogonal : zOrthoᵀ * diagonal zNode * zOrtho = lobattoOperator 7 := by
  have h := zOrtho_pull 1
  have hj : castMass lobatto7J = weightsRoot * lobattoOperator 7 * weightsRoot := by
    rw [weightsRoot, lobatto7_scaled]
    ext i j
    change (↑(lobatto7J i j) : ℝ) = _
    simp [lobatto7J, apply_ite Rat.cast]
  let _ := weightsRoot_unit.invertible
  rw [← lobatto7_masses.2.1, hj, Matrix.mul_assoc weightsRoot⁻¹,
    mul_inv_cancel_right_of_invertible] at h
  simpa only [pow_one, inv_mul_cancel_left_of_invertible] using h

theorem lobatto7_spectrum : spectrum ℝ (lobattoOperator 7) = Set.range zNode := by
  have he : SemiconjBy zOrtho (lobattoOperator 7) (diagonal zNode) := by
    unfold SemiconjBy
    rw [← lobatto7_orthogonal, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      zOrtho_orthogonal.2, Matrix.one_mul]
  have hu : IsUnit zOrtho := isUnit_of_mul_isUnit_right
    (show IsUnit (zOrthoᵀ * zOrtho) by rw [zOrtho_orthogonal.1]; exact isUnit_one)
  obtain ⟨u, hu⟩ := hu
  rw [← spectrum.units_conjugate (u := u), hu, he.eq, Matrix.mul_assoc,
    ← hu, Units.mul_inv, Matrix.mul_one, spectrum_diagonal]

/-! ## The product evaluation and the vacuum -/

@[expose] def siteBasis : Matrix Site Site ℝ := kBasis ⊗ₖ zBasis

@[expose] def siteWeight (p : Site) : ℝ := kW p.1 * zWeight p.2

theorem siteWeight_pos (p : Site) : 0 < siteWeight p :=
  mul_pos (Rat.cast_pos.mpr (kWeight_pos _)) (zWeight_pos _)

theorem siteWeight_sum : ∑ p, siteWeight p = 1 := by
  have h : ∑ q, kW q = 1 := by unfold kW; exact_mod_cast kWeight_sum
  simp only [Fintype.sum_prod_type, siteWeight, ← Finset.mul_sum, zWeight_sum, mul_one, h]

theorem siteBasis_unit : IsUnit siteBasis := kBasis_unit.kronecker zBasis_unit

private theorem mass_tensor {l : Fin 9}
    {K : Matrix (Fin 4) (Fin 4) ℚ} {B : Matrix (Fin 7) (Fin 7) ℚ}
    (hm : mass l = K ⊗ₖ B) {a b : ℕ}
    (hK : castMass K = momentMass kBasis kW kNode a)
    (hB : castMass B = momentMass zBasis zWeight zNode b) :
    massOver ℝ l = siteBasisᵀ * diagonal
      (fun p : Site => siteWeight p * (zNode p.2 ^ b * kNode p.1 ^ a)) * siteBasis := by
  have h : massOver ℝ l = castMass K ⊗ₖ castMass B := by
    ext ⟨i, j⟩ ⟨k, u⟩
    change (↑(mass l (i, j) (k, u)) : ℝ) = (↑(K i k) : ℝ) * B j u
    rw [hm, kronecker_apply, Rat.cast_mul]
  rw [h, hK, hB, momentMass, momentMass, mul_kronecker_mul, mul_kronecker_mul,
    kroneckerMap_transpose, diagonal_kronecker_diagonal]
  unfold siteBasis
  congr 2
  exact congrArg diagonal (funext fun p => by dsimp [siteWeight]; ring)

/-- All nine tensor masses, in row-major order of the pair of exponents. -/
theorem massOver_spectral (l : Fin 9) :
    massOver ℝ l = siteBasisᵀ * diagonal
      (fun p : Site => siteWeight p * (zNode p.2 ^ (l.val % 3) *
        kNode p.1 ^ (l.val / 3))) * siteBasis := by
  obtain ⟨k₀, k₁, k₂⟩ := kRule4_masses
  obtain ⟨z₀, z₁, z₂⟩ := lobatto7_masses
  fin_cases l
  · exact mass_tensor rfl k₀ z₀
  · exact mass_tensor rfl k₀ z₁
  · exact mass_tensor rfl k₀ z₂
  · exact mass_tensor rfl k₁ z₀
  · exact mass_tensor rfl k₁ z₁
  · exact mass_tensor rfl k₁ z₂
  · exact mass_tensor rfl k₂ z₀
  · exact mass_tensor rfl k₂ z₁
  · exact mass_tensor rfl k₂ z₂

theorem site_mean (a : Site) :
    ∑ p, siteWeight p * siteBasis p a = if a = 0 then 1 else 0 := by
  have h := congrArg (fun M : Matrix Site Site ℝ => M 0 a) (massOver_spectral 0)
  have h₀ : massOver ℝ 0 0 a = if a = 0 then 1 else 0 := by
    have he : ∀ i : Site, mass 0 0 i = if i = 0 then 1 else 0 := by
      rw [Prod.forall]
      decide +kernel
    change (↑(mass 0 0 a) : ℝ) = _
    rw [he]
    split <;> simp
  change massOver ℝ 0 0 a = _ at h
  rw [h₀, Matrix.mul_apply] at h
  have hb (i : Site) : siteBasis i 0 = 1 := by
    change (1 : ℝ) * 1 = 1
    exact one_mul _
  simpa only [Fin.val_zero, Nat.zero_mod, Nat.zero_div, pow_zero, mul_one, mul_diagonal,
    transpose_apply, hb, one_mul] using h.symm

/-- Site-major order. The engine calls the reordered matrix signedFull. -/
@[expose] def signedBordered {R : Type*} [Field R] [CharZero R] (D : SignedRow R) :=
  signedOperator D

@[expose] def pencil {R : Type*} [Field R] (D : SignedRow R) (z k : R) :=
  D 0 + z • D 1 + k • D 2 + (z * k) • D 3

@[expose] def evaluation := siteBasis ⊗ₖ (1 : Square 15)

@[expose] def localVec (x : Site × Fin 15 → ℝ) (p : Site) (i : Fin 15) :=
  (evaluation *ᵥ x) (p, i)

@[expose] def barVec (x : Site × Fin 15 → ℝ) : Fin 6 → ℝ :=
  ∑ p, siteWeight p • (localVec x p ∘ front)

theorem barVec_apply (x : Site × Fin 15 → ℝ) (i : Fin 6) :
    barVec x i = x (0, front i) := by
  have he (p : Site) :
      localVec x p (front i) = ∑ a, siteBasis p a * x (a, front i) := by
    simp [localVec, evaluation, mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.one_apply, mul_ite, ite_mul]
  simp only [barVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, he,
    Finset.mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp [← Finset.sum_mul, site_mean]

private theorem tensor_form (w : Site → ℝ) (A : Square 15) (x y : Site × Fin 15 → ℝ) :
    x ⬝ᵥ ((siteBasisᵀ * diagonal w * siteBasis) ⊗ₖ A) *ᵥ y =
      ∑ p, w p * (localVec x p ⬝ᵥ A *ᵥ localVec y p) := by
  have he : (siteBasisᵀ * diagonal w * siteBasis) ⊗ₖ A =
      evaluationᵀ * (diagonal w ⊗ₖ A) * evaluation := by
    rw [evaluation, ← kroneckerMap_transpose, ← mul_kronecker_mul,
      ← mul_kronecker_mul, transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [he, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  -- Keep the product site intact in the two inner sums.
  unfold localVec
  generalize evaluation *ᵥ x = u, evaluation *ᵥ y = v
  simp only [dotProduct, mulVec, Fintype.sum_prod_type (α₁ := Site) (α₂ := Fin 15),
    kronecker_apply, diagonal_apply, ite_mul, zero_mul, Finset.mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem p (mem_univ _)]
  · simp only [↓reduceIte]
    exact sum_congr rfl fun j _ => by ring
  intro a _ ha
  simp [Ne.symm ha]

private theorem pad_form (T : Square 6) (x y : Fin 15 → ℝ) :
    x ⬝ᵥ padT T *ᵥ y = (x ∘ front) ⬝ᵥ T *ᵥ (y ∘ front) := by
  simp [dotProduct, mulVec, Fin.sum_univ_add (a := 6) (b := 9), padT, front]

private theorem vacuum_form (T : Square 6) (x y : Site × Fin 15 → ℝ) :
    x ⬝ᵥ (vacuum Site ℝ ⊗ₖ padT T) *ᵥ y = barVec x ⬝ᵥ T *ᵥ barVec y := by
  trans (fun i => x (0, i)) ⬝ᵥ padT T *ᵥ (fun j => y (0, j))
  · simp [dotProduct, mulVec, Fintype.sum_prod_type, vacuum, ite_and, ite_mul]
  rw [pad_form, show barVec x = (fun i => x (0, i)) ∘ front from funext (barVec_apply x),
    show barVec y = (fun i => y (0, i)) ∘ front from funext (barVec_apply y)]

/-- Polarized congruence identity. Setting y = x gives the quadratic form. -/
theorem signedBordered_form (D : SignedRow ℝ) (x y : Site × Fin 15 → ℝ) :
    x ⬝ᵥ signedBordered D *ᵥ y =
      (∑ p, siteWeight p * (localVec x p ⬝ᵥ
        pencil D (zNode p.2) (kNode p.1) *ᵥ localVec y p)) -
      barVec x ⬝ᵥ signedY D 4 *ᵥ barVec y := by
  rw [signedBordered, signedOperator, sub_mulVec, dotProduct_sub, vacuum_form,
    Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  simp only [massOver_spectral, tensor_form]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  norm_num [Fin.sum_univ_succ, idx, pencil, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul]
  ring

/-! ## A common six-vector in the 28 bordered forms -/

@[expose] def edge {R : Type*} [Zero R] (T : Matrix (Fin 6) (Fin 6) R) :
    Matrix (Fin 15) (Fin 6) R :=
  of fun i j => if hi : i.val < 6 then T ⟨i.val, hi⟩ j else 0

@[expose] def localBlock {R : Type*} [Ring R] (A : Matrix (Fin 15) (Fin 15) R)
    (T C : Matrix (Fin 6) (Fin 6) R) :=
  fromBlocks A (-edge T) (-edge T)ᵀ C

@[expose] def siteBlock (D : SignedRow ℝ) (C : Site → Square 6) (p : Site) :=
  localBlock (pencil D (zNode p.2) (kNode p.1)) (signedY D 4) (C p)

@[expose] def balance (D : SignedRow ℝ) (C : Site → Square 6) :=
  signedY D 4 - ∑ p, siteWeight p • C p

@[expose] def joined (x : Site × Fin 15 → ℝ) (p : Site) : Fin 15 ⊕ Fin 6 → ℝ :=
  Sum.elim (localVec x p) (barVec x)

private theorem edge_form (T : Square 6) (x : Fin 15 → ℝ) (y : Fin 6 → ℝ) :
    x ⬝ᵥ edge T *ᵥ y = (x ∘ front) ⬝ᵥ T *ᵥ y := by
  simp [dotProduct, mulVec, Fin.sum_univ_add (a := 6) (b := 9), edge, front]

private theorem block_form (A : Square 15) (T C : Square 6)
    (v w : Fin 15 → ℝ) (x y : Fin 6 → ℝ) :
    Sum.elim v x ⬝ᵥ localBlock A T C *ᵥ Sum.elim w y =
      v ⬝ᵥ A *ᵥ w - (v ∘ front) ⬝ᵥ T *ᵥ y -
        (w ∘ front) ⬝ᵥ T *ᵥ x + x ⬝ᵥ C *ᵥ y := by
  rw [localBlock, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  change v ⬝ᵥ (A *ᵥ w + (-edge T) *ᵥ y) + x ⬝ᵥ ((-edge T)ᵀ *ᵥ w + C *ᵥ y) = _
  rw [dotProduct_add, dotProduct_add, dotProduct_mulVec x, vecMul_transpose,
    dotProduct_comm _ w, neg_mulVec, neg_mulVec, dotProduct_neg, dotProduct_neg,
    edge_form, edge_form]
  simp only [dotProduct]
  ring

private theorem block_right {A : Square 15} {T C : Square 6}
    (h : (localBlock A T C).PosDef) : C.PosDef :=
  h.submatrix Sum.inr_injective

private theorem symm_form {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (h : A.IsSymm)
    (x y : ι → ℝ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

private theorem decoupled_form (D : SignedRow ℝ) (C : Site → Square 6)
    (hT : (signedY D 4).IsSymm) (x y : Site × Fin 15 → ℝ) :
    x ⬝ᵥ signedBordered D *ᵥ y =
      (∑ p, siteWeight p * (joined x p ⬝ᵥ siteBlock D C p *ᵥ joined y p)) +
        barVec x ⬝ᵥ balance D C *ᵥ barVec y := by
  have he (u v : Site × Fin 15 → ℝ) :
      ∑ p, siteWeight p * ((localVec u p ∘ front) ⬝ᵥ signedY D 4 *ᵥ barVec v) =
        barVec u ⬝ᵥ signedY D 4 *ᵥ barVec v := by
    conv_rhs => lhs; rw [barVec]
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
  rw [signedBordered_form]
  simp only [joined, siteBlock, block_form, balance, sub_mulVec, Matrix.sum_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, he]
  rw [symm_form hT (barVec y) (barVec x)]
  ring

private theorem joined_ne {x : Site × Fin 15 → ℝ} (hx : x ≠ 0) :
    ∃ p, joined x p ≠ 0 := by
  by_contra! h
  apply hx
  have hu : IsUnit evaluation := siteBasis_unit.kronecker isUnit_one
  apply mulVec_injective_iff_isUnit.mpr hu
  rw [mulVec_zero]
  funext ⟨p, i⟩
  exact congrFun (h p) (.inl i)

/-- No local inverses are used. The balance may be singular.
Symmetry of the charge and of every C follows from the two tests. -/
theorem signedBordered_posDef_of_decoupled {D : SignedRow ℝ} {C : Site → Square 6}
    (hl : ∀ p, (siteBlock D C p).PosDef) (hb : (balance D C).PosSemidef) :
    (signedBordered D).PosDef := by
  have hc : (∑ p, siteWeight p • C p).PosSemidef :=
    posSemidef_sum _ fun p _ =>
      (block_right (hl p)).posSemidef.smul (siteWeight_pos p).le
  have ht : (signedY D 4).PosSemidef := by
    simpa only [balance, sub_add_cancel] using hb.add hc
  have he := decoupled_form D C (isHermitian_iff_isSymm.mp ht.isHermitian)
  apply PosDef.of_dotProduct_mulVec_pos
  · apply isHermitian_iff_isSymm.mpr
    apply IsSymm.ext
    intro i j
    have hs (x y : Site × Fin 15 → ℝ) :
        x ⬝ᵥ signedBordered D *ᵥ y = y ⬝ᵥ signedBordered D *ᵥ x := by
      rw [he, he, symm_form (isHermitian_iff_isSymm.mp hb.isHermitian) (barVec x)]
      congr 1
      exact sum_congr rfl fun p _ => congrArg (siteWeight p * ·)
        (symm_form (isHermitian_iff_isSymm.mp (hl p).isHermitian) _ _)
    simpa only [single_dotProduct, one_mul, mulVec_single_one, col_apply] using
      hs (Pi.single j 1) (Pi.single i 1)
  intro x hx
  rw [star_trivial, he]
  apply add_pos_of_pos_of_nonneg
  · apply sum_pos'
    · intro p _
      apply mul_nonneg (siteWeight_pos p).le
      simpa only [star_trivial] using
        (hl p).posSemidef.dotProduct_mulVec_nonneg (joined x p)
    obtain ⟨p, hp⟩ := joined_ne hx
    refine ⟨p, mem_univ _, mul_pos (siteWeight_pos p) ?_⟩
    simpa only [star_trivial] using (hl p).dotProduct_mulVec_pos hp
  simpa only [star_trivial] using hb.dotProduct_mulVec_nonneg (barVec x)

theorem signedSchur_posDef_of_decoupled {D : SignedRow ℝ} {C : Site → Square 6}
    (h : SignedSparse D) (hl : ∀ p, (siteBlock D C p).PosDef)
    (hb : (balance D C).PosSemidef) : (signedX D).PosDef ∧ (signedSchur D).PosDef :=
  (signedOperator_posDef_iff h).mp (signedBordered_posDef_of_decoupled hl hb)

/-- The allocation can depend on the interval, even at shared endpoints. -/
theorem signedBordered_interval {ι : Type*} {a b : ι → ℝ} {D : ℝ → SignedRow ℝ}
    (cover : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∃ i, s ∈ Set.Icc (a i) (b i))
    (C : ι → ℝ → Site → Square 6)
    (hl : ∀ i s, s ∈ Set.Icc (a i) (b i) → ∀ p, (siteBlock (D s) (C i s) p).PosDef)
    (hb : ∀ i s, s ∈ Set.Icc (a i) (b i) → (balance (D s) (C i s)).PosSemidef)
    (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : (signedBordered (D s)).PosDef := by
  obtain ⟨i, hi⟩ := cover s hs
  exact signedBordered_posDef_of_decoupled (hl i s hi) (hb i s hi)

end

/-! ## Integer polynomial certificates

The packed convolution follows the high outer certificate, with widths for the
degree-16 local matrices. The scale is common to the Bernstein controls and
remainder. The two square factors have unnormalized degrees eight and seven.
-/

namespace BlockCert

@[expose] def ident : Table := fun i j => if i = j then 1 else 0

@[expose] def bound : ℤ := 10 ^ 110
@[expose] def radix : ℤ := 10 ^ 335

@[expose] def pack (n : ℕ) (f : ℕ → ℤ) := total n fun k => radix ^ k * f k

private lemma total_eq (n : ℕ) (f : ℕ → ℤ) : total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total n f + f n = _
    rw [ih, sum_range_succ]

private lemma every_iff (n : ℕ) (p : ℕ → Bool) :
    every n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    change (every n p && p n) = true ↔ _
    rw [Bool.and_eq_true, ih, Nat.forall_lt_succ_right]

private lemma unpack_zero {n : ℕ} {f : ℕ → ℤ} (h : pack n f = 0)
    (hb : ∀ i < n, |f i| < radix) : ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hs : f 0 + radix * pack n (fun i => f (i + 1)) = 0 := by
      simpa only [pack, total_eq, sum_range_succ', pow_zero, one_mul, pow_succ',
        mul_assoc, ← Finset.mul_sum, add_comm] using h
    have hd : radix ∣ f 0 := ⟨-pack n (fun i => f (i + 1)), by rw [mul_neg]; omega⟩
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      have ht := (hb 0 (Nat.succ_pos _)).trans_le (le_abs_self radix)
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at ht
      omega)
    rw [hz, zero_add, mul_eq_zero] at hs
    rintro (_ | i) hi
    · exact hz
    exact ih (f := fun k => f (k + 1)) (hs.resolve_left (by decide +kernel))
      (fun k hk => hb _ (Nat.succ_lt_succ hk)) i (Nat.lt_of_succ_lt_succ hi)

private lemma unpack {n : ℕ} {f g : ℕ → ℤ} (h : pack n f = pack n g)
    (hb : ∀ i < n, |f i - g i| < radix) : ∀ i < n, f i = g i := by
  have hz : pack n (fun i => f i - g i) = 0 := by
    simp only [pack, total_eq, mul_sub, sum_sub_distrib, sub_eq_zero] at h ⊢
    exact h
  exact fun i hi => sub_eq_zero.mp (unpack_zero hz hb i hi)

private lemma sum_bound {n : ℕ} {f : ℕ → ℤ} {b : ℤ}
    (h : ∀ i < n, |f i| ≤ b) : |total n f| ≤ n * b := by
  rw [total_eq]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    sum_le_sum (s := range n) fun i hi => h i (mem_range.mp hi)

@[expose] def small (d n : ℕ) (A : ℕ → Table) : Bool :=
  every d fun k => every n fun i => every n fun j => decide ((A k i j).natAbs ≤ 10 ^ 110)

private lemma small_iff {d n : ℕ} {A : ℕ → Table} :
    small d n A = true ↔ ∀ k < d, ∀ i < n, ∀ j < n, |A k i j| ≤ bound := by
  simp only [small, every_iff, decide_eq_true_eq, bound, ← Int.natCast_natAbs]
  norm_cast

@[expose] def packedGram (n m a : ℕ) (X : ℕ → Table) : Table :=
  let U : Table := fun i j => pack (m + 1) fun k => X k i j
  fun i j => radix ^ a * tableProduct n U U i j

private lemma pack_gram (n m a : ℕ) (hma : m + a = 8) (X : ℕ → Table) (i j : ℕ) :
    pack 17 (fun k => gramCoeff n m a X k i j) = packedGram n m a X i j := by
  have step (l : ℕ) (hl : l ∈ range (m + 1)) :
      (∑ k ∈ range 17, radix ^ k *
        (if l + a ≤ k ∧ k - (l + a) ≤ m then
          tableProduct n (X l) (X (k - (l + a))) i j else 0)) =
      ∑ r ∈ range (m + 1), radix ^ (l + a + r) * tableProduct n (X l) (X r) i j := by
    have hl' := mem_range.mp hl
    refine (sum_subset (s₁ := (range (m + 1)).image (l + a + ·)) ?_ ?_).symm.trans ?_
    · intro k hk
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hk
      rw [mem_range] at hr ⊢
      omega
    · intro k _ hk
      rw [ite_eq_right, mul_zero]
      exact fun h => hk (mem_image.mpr ⟨k - (l + a), mem_range.mpr (by omega), by omega⟩)
    · rw [sum_image (by exact fun _ _ _ _ h => Nat.add_left_cancel h)]
      refine sum_congr rfl fun r hr => ?_
      simp only [Nat.add_sub_cancel_left, Nat.le_add_right, true_and,
        ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hr))]
  simp only [pack, gramCoeff, total_eq, Finset.mul_sum]
  rw [sum_comm, sum_congr rfl step]
  simp only [packedGram, pack, tableProduct, total_eq, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  refine sum_congr rfl fun l _ => ?_
  rw [pow_add, pow_add]
  ring

@[expose] def squareTest (n : ℕ) (A C X Y : ℕ → Table) (r : ℤ) : Bool :=
  decide (n ≤ 21 ∧ r.natAbs ≤ 10 ^ 110) &&
  small 17 n A && small 17 n C && small 9 n X && small 8 n Y &&
  every n fun i => every n fun j =>
    decide (pack 17 (fun k => (Nat.choose 16 k : ℤ) * (A k i j - C k i j)) =
      r * (packedGram n 8 0 X i j + packedGram n 7 1 Y i j))

private lemma gram_bound {n m a : ℕ} {X : ℕ → Table} (hn : n ≤ 21) (hm : m ≤ 8)
    (hx : small (m + 1) n X = true) {i j : ℕ} (hi : i < n) (hj : j < n) (k : ℕ) :
    |gramCoeff n m a X k i j| ≤ 9 * (21 * (bound * bound)) := by
  rw [small_iff] at hx
  have ht (l : ℕ) (hl : l < m + 1) (r : ℕ) (hr : r ≤ m) :
      |tableProduct n (X l) (X r) i j| ≤ 21 * (bound * bound) := by
    refine (sum_bound (b := bound * bound) ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by decide +kernel))
    intro v hv
    rw [abs_mul]
    exact mul_le_mul (hx l hl i hi v hv) (hx r (Nat.lt_succ_of_le hr) j hj v hv)
      (abs_nonneg _) (by decide +kernel)
  refine (sum_bound (b := 21 * (bound * bound)) ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hm) (by decide +kernel))
  intro l hl
  split
  · next h => exact ht l hl _ h.2
  · rw [abs_zero]
    decide +kernel

private lemma choose_bound (k : ℕ) (hk : k < 17) : |(Nat.choose 16 k : ℤ)| ≤ bound := by
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  have h : (every 17 fun i => decide (Nat.choose 16 i ≤ 10 ^ 110)) = true := by decide +kernel
  simp only [every_iff, decide_eq_true_eq] at h
  unfold bound
  exact_mod_cast h k hk

theorem squares_sound {n : ℕ} {A C X Y : ℕ → Table} {r : ℤ}
    (h : squareTest n A C X Y r = true) : checkSquares n 7 A C X Y r = true := by
  simp only [squareTest, Bool.and_eq_true, every_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hr⟩, ha⟩, hc⟩, hx⟩, hy⟩, hp⟩ := h
  have hr' : |r| ≤ bound := by rw [← Int.natCast_natAbs, bound]; exact_mod_cast hr
  rw [small_iff] at ha hc
  simp only [checkSquares, every_iff, decide_eq_true_eq]
  intro k hk i hi j hj
  have he := hp i hi j hj
  rw [← pack_gram n 8 0 rfl, ← pack_gram n 7 1 rfl] at he
  have expand (f g : ℕ → ℤ) :
      r * (pack 17 f + pack 17 g) = pack 17 (fun l => r * (f l + g l)) := by
    simp only [pack, total_eq, ← sum_add_distrib, Finset.mul_sum, mul_add, mul_left_comm]
  rw [expand] at he
  refine unpack he ?_ k hk
  intro l hl
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul, abs_mul]
  have hd := (abs_sub _ _).trans (add_le_add (ha l hl i hi j hj) (hc l hl i hi j hj))
  have hg := (abs_add_le _ _).trans (add_le_add
    (gram_bound (a := 0) hn (by decide : 8 ≤ 8) hx hi hj l)
    (gram_bound (a := 1) hn (by decide : 7 ≤ 8) hy hi hj l))
  exact (add_le_add (mul_le_mul (choose_bound l hl) hd (abs_nonneg _) (by decide +kernel))
    (mul_le_mul hr' hg (abs_nonneg _) (by decide +kernel))).trans_lt (by decide +kernel)

@[expose] def dominant (n : ℕ) (M : Table) : Bool :=
  every n fun i => (every n fun j => decide (M j i = M i j)) &&
    decide (total n (fun j => (M i j).natAbs) < 2 * M i i)

private lemma ident_mul (n : ℕ) (M : Table) (i j : ℕ) (hi : i < n) :
    tableProduct n ident M i j = M j i := by
  rw [tableProduct, total_eq, sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [ident]
  · intro k _ hk
    simp [ident, Ne.symm hk]

theorem leaf_sound {n : ℕ} {C : ℕ → Table}
    (h : (every 17 fun k => dominant n (C k)) = true) :
    checkBernsteinTree (BernsteinTree.leaf (d := 16) (n := n) fun _ => ident) C = true := by
  simp only [checkBernsteinTree, every_iff]
  intro k hk
  rw [dite_eq_left hk, checkCongruencePD, every_iff]
  intro i hi
  have he (j : ℕ) (hj : j < n) :
      tableProduct n (tableProduct n ident (flip (C k))) ident i j = C k i j := by
    rw [tableProduct, total_eq, sum_eq_single_of_mem j (mem_range.mpr hj), ident_mul _ _ _ _ hi]
    · simp [ident, flip]
    · intro l _ hl
      simp [ident, Ne.symm hl]
  have hf : total n (fun j => (tableProduct n (tableProduct n ident (flip (C k))) ident i j
      ).natAbs) = total n fun j => ((C k i j).natAbs : ℤ) := by
    rw [total_eq, total_eq]
    exact sum_congr rfl fun j hj => by rw [he j (mem_range.mp hj)]
  rw [hf, he i hi]
  simp only [every_iff, dominant] at h
  simpa only [every_iff] using h k hk i hi

@[expose] def words (u : List ℕ) := u.foldr (fun x y => x + (y <<< 336)) 0

@[expose] def entry (w z i : ℕ) : ℤ :=
  Int.ofNat ((z >>> (w * i)) &&& (2 ^ w - 1)) - Int.ofNat (2 ^ (w - 1))

@[expose] def triangle (w z : ℕ) : Table := fun i j =>
  let r := max i j
  entry w z (r * (r + 1) / 2 + min i j)

@[expose] def rectangle (w n z : ℕ) : Table := fun i j => entry w z (n * i + j)

/-- The full integer test for one polynomial block of order at most 21. -/
@[expose] def checkSOS16 (n : ℕ) (A C X Y : ℕ → Table) (q r : ℤ) : Bool :=
  decide (0 < q ∧ 0 ≤ r) && squareTest n A C X Y r && every 17 fun k => dominant n (C k)

/-- Normalization from the subinterval to the Chebyshev variable. -/
@[expose] def coord {R : Type*} [Field R] (a b s : R) := 2 * ((s - a) / (b - a)) - 1

theorem coord_mem {a b s : ℝ} (hab : a < b) (hs : s ∈ Set.Icc a b) :
    coord a b s ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := sub_pos.mpr hab
  have h₀ := div_nonneg (sub_nonneg.mpr hs.1) h.le
  have h₁ := (div_le_one h).mpr (show s - a ≤ b - a by linarith [hs.2])
  unfold coord
  constructor <;> linarith

@[expose] noncomputable def poly16 (n : ℕ) (A : ℕ → Table) (q : ℤ) (a b s : ℝ) :=
  bernsteinPoly 16 (fun k => scaled n (A k) q) (coord a b s)

theorem checkSOS16_posDef {n : ℕ} {A C X Y : ℕ → Table} {q r : ℤ}
    (h : checkSOS16 n A C X Y q r = true) {a b s : ℝ}
    (hab : a < b) (hs : s ∈ Set.Icc a b) : (poly16 n A q a b s).PosDef := by
  simp only [checkSOS16, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hq, hr⟩, he⟩, hd⟩ := h
  exact checkSquares_posDef hq hr (squares_sound he) _ (leaf_sound hd) _ (coord_mem hab hs)

end BlockCert

/-! ## Rational midpoint guard

For a common entry bound g on the three nonconstant coefficients, the error in
each entry is at most 8 times the box radius times g. Thus the order-15 row sum
is at most 120 times the radius times g. The larger round guard g / 10^14
allows the polynomial data to use simple decimal denominators.
-/

@[expose] def nodeGuard (g : ℚ) := g / 10 ^ 14

@[expose] def weightMax (p : Site) : ℚ := kWeight p.1 * wzHi p.2

@[expose] def CoeffBound {R : Type*} [Field R] [LinearOrder R] (D : SignedRow R) (g : R) :=
  ∀ l : Fin 5, l ≠ 0 → l ≠ 4 → ∀ i j, D l j i = D l i j ∧ |D l i j| ≤ g

@[expose] def guarded {R : Type*} [Field R] [CharZero R] (D : SignedRow R)
    (g : ℚ) (p : Site) :=
  pencil D (zMid p.2 : R) (kMid p.1 : R) - (nodeGuard g : R) • (1 : Matrix _ _ R)

@[expose] def midBlock {R : Type*} [Field R] [CharZero R] (D : SignedRow R)
    (C : Site → Matrix (Fin 6) (Fin 6) R) (g : ℚ) (p : Site) :=
  localBlock (guarded D g p) (signedY D 4) (C p)

@[expose] def upperBalance {R : Type*} [Field R] [CharZero R] (D : SignedRow R)
    (C : Site → Matrix (Fin 6) (Fin 6) R) :=
  signedY D 4 - ∑ p, (weightMax p : R) • C p

theorem weightMax_ge (p : Site) : siteWeight p ≤ (weightMax p : ℝ) := by
  rw [weightMax, Rat.cast_mul]
  exact mul_le_mul_of_nonneg_left (zWeight_box p.2).2 (Rat.cast_pos.mpr (kWeight_pos _)).le

private theorem prod_error {p : Site} {z k : ℝ}
    (hz : z ∈ Set.Icc (zLo p.2 : ℝ) (zHi p.2))
    (hk : k ∈ Set.Icc (kLo p.1 : ℝ) (kHi p.1)) :
    |z - zMid p.2| ≤ (nodeRadius : ℝ) ∧ |k - kMid p.1| ≤ (nodeRadius : ℝ) ∧
    |z * k - (zMid p.2 : ℝ) * kMid p.1| ≤ 6 * (nodeRadius : ℝ) := by
  have hm : |(zMid p.2 : ℝ)| ≤ 2 := by
    exact_mod_cast (show ∀ r, |zMid r| ≤ 2 by decide +kernel) p.2
  have h₁ : -4 ≤ kLo p.1 := (show ∀ q, -4 ≤ kLo q by decide +kernel) _
  have h₂ : kHi p.1 ≤ 4 := (show ∀ q, kHi q ≤ 4 by decide +kernel) _
  have hb : |k| ≤ 4 :=
    abs_le.mpr ⟨le_trans (by exact_mod_cast h₁) hk.1, hk.2.trans (by exact_mod_cast h₂)⟩
  simp only [Set.mem_Icc, zLo, zHi, kLo, kHi, Rat.cast_add, Rat.cast_sub] at hz hk
  have dz : |z - zMid p.2| ≤ (nodeRadius : ℝ) := abs_le.mpr
    ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have dk : |k - kMid p.1| ≤ (nodeRadius : ℝ) := abs_le.mpr
    ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  refine ⟨dz, dk, ?_⟩
  rw [show z * k - (zMid p.2 : ℝ) * kMid p.1 =
    (z - zMid p.2) * k + zMid p.2 * (k - kMid p.1) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul dz hb (abs_nonneg _) ((abs_nonneg _).trans dz))
    (mul_le_mul hm dk (abs_nonneg _) (by norm_num))).trans (by linarith)

private theorem guard_error {D : SignedRow ℝ} {g : ℚ} (h : CoeffBound D (g : ℝ))
    {p : Site} {z k : ℝ} (hz : z ∈ Set.Icc (zLo p.2 : ℝ) (zHi p.2))
    (hk : k ∈ Set.Icc (kLo p.1 : ℝ) (kHi p.1)) :
    (pencil D z k - guarded D g p).PosSemidef := by
  let E := (z - zMid p.2) • D 1 + (k - kMid p.1) • D 2 +
    (z * k - (zMid p.2 : ℝ) * kMid p.1) • D 3
  have h₁ := h 1 (by decide) (by decide)
  have h₂ := h 2 (by decide) (by decide)
  have h₃ := h 3 (by decide) (by decide)
  have hs : E.IsSymm := by
    apply IsSymm.ext
    intro i j
    simp only [E, Matrix.add_apply, Matrix.smul_apply, (h₁ i j).1, (h₂ i j).1, (h₃ i j).1]
  have hg : 0 ≤ (g : ℝ) := (abs_nonneg _).trans (h₁ 0 0).2
  have hr (i : Fin 15) : ∑ j, |E i j| ≤ (nodeGuard g : ℝ) := by
    obtain ⟨h₄, h₅, h₆⟩ := prod_error hz hk
    have he (j : Fin 15) : |E i j| ≤ 8 * (nodeRadius : ℝ) * g := by
      simp only [E, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
      rw [abs_mul, abs_mul, abs_mul]
      refine (add_le_add (add_le_add
        (mul_le_mul h₄ (h₁ i j).2 (abs_nonneg _) ((abs_nonneg _).trans h₄))
        (mul_le_mul h₅ (h₂ i j).2 (abs_nonneg _) ((abs_nonneg _).trans h₅)))
        (mul_le_mul h₆ (h₃ i j).2 (abs_nonneg _) ((abs_nonneg _).trans h₆))).trans ?_
      exact le_of_eq (by ring)
    refine (sum_le_sum (s := univ) fun j _ => he j).trans ?_
    norm_num [nodeGuard, nodeRadius]
    linarith only [hg]
  have he : pencil D z k - guarded D g p = E + (nodeGuard g : ℝ) • (1 : Square 15) := by
    ext i j
    simp only [pencil, guarded, E, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [he]
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (hs.add (isSymm_one.smul _)))
  intro v
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  linarith only [(abs_le.mp (abs_quad_le_of_row_sums hs hr v)).1]

/-- The guard covers the entire closed rectangle, including both irrational nodes. -/
theorem midBlock_posDef {D : SignedRow ℝ} {C : Site → Square 6} {g : ℚ} {p : Site}
    (hd : CoeffBound D (g : ℝ)) (h : (midBlock D C g p).PosDef)
    {z k : ℝ} (hz : z ∈ Set.Icc (zLo p.2 : ℝ) (zHi p.2))
    (hk : k ∈ Set.Icc (kLo p.1 : ℝ) (kHi p.1)) :
    (localBlock (pencil D z k) (signedY D 4) (C p)).PosDef := by
  have he := (guard_error hd hz hk).conjTranspose_mul_mul_same
    (fromCols (1 : Square 15) (0 : Matrix (Fin 15) (Fin 6) ℝ))
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_one, conjTranspose_zero,
    fromRows_mul, Matrix.one_mul, Matrix.zero_mul, fromRows_mul_fromCols,
    Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul] at he
  simpa only [midBlock, localBlock, fromBlocks_add, add_zero, add_sub_cancel] using
    h.add_posSemidef he

theorem balance_posSemidef {D : SignedRow ℝ} {C : Site → Square 6}
    (hc : ∀ p, (C p).PosSemidef) (hb : (upperBalance D C).PosSemidef) :
    (balance D C).PosSemidef := by
  have h : (∑ p, ((weightMax p : ℝ) - siteWeight p) • C p).PosSemidef :=
    posSemidef_sum _ fun p _ => (hc p).smul (sub_nonneg.mpr (weightMax_ge p))
  simpa only [balance, upperBalance, sub_smul, sum_sub_distrib, sub_add_sub_cancel] using hb.add h

theorem signedBordered_posDef_of_midpoint {D : SignedRow ℝ} {C : Site → Square 6} {g : ℚ}
    (hd : CoeffBound D (g : ℝ)) (hl : ∀ p, (midBlock D C g p).PosDef)
    (hb : (upperBalance D C).PosSemidef) : (signedBordered D).PosDef :=
  signedBordered_posDef_of_decoupled
    (fun p => midBlock_posDef hd (hl p) (zNode_box p.2) (kNode_box p.1))
    (balance_posSemidef (fun p => (block_right (hl p)).posSemidef) hb)

/-! ## Linking the rational checks to the signed-chain polynomial

Check the signed row at 17 distinct inputs once per interval. All 29 tests
then refer to the same row controls U and allocation controls V. Each local
control comparison uses only one site of V.
-/

namespace BlockCert

/-- The integer data for one degree-16 certificate. -/
structure Witness where
  controls : ℕ → Table
  remainder : ℕ → Table
  facX : ℕ → Table
  facY : ℕ → Table
  denom : ℤ
  ratio : ℤ

/-- Recover the residual from the packed product, rounding at each signed
digit. Even a malformed digit or inexact division must pass squareTest again. -/
@[expose] def reconstruct (n : ℕ) (A X Y : ℕ → Table) (r : ℤ) (k : ℕ) : Table :=
  fun i j =>
    let z := packedGram n 8 0 X i j + packedGram n 7 1 Y i j
    let b := radix ^ k
    let t := ((z + b / 2) / b + radix / 2) % radix - radix / 2
    A k i j - r * t / (Nat.choose 16 k : ℤ)

/-- Optional compressed witness. The factors alone determine the remainder. -/
@[expose] def compact (n : ℕ) (A X Y : ℕ → Table) (q r : ℤ) : Witness :=
  ⟨A, reconstruct n A X Y r, X, Y, q, r⟩

@[expose] def Witness.check (W : Witness) (n : ℕ) : Bool :=
  checkSOS16 n W.controls W.remainder W.facX W.facY W.denom W.ratio

@[expose] def flat : Fin 15 ⊕ Fin 6 ≃ Fin 21 := finSumFinEquiv

@[expose] def checkBound (D : SignedRow ℚ) (g : ℚ) : Bool :=
  (List.finRange 5).all fun l =>
    (List.finRange 15).all fun i => (List.finRange 15).all fun j =>
      decide (l ≠ 0 → l ≠ 4 → D l j i = D l i j ∧ |D l i j| ≤ g)

@[expose] def checkMidControl (D : SignedRow ℚ) (C : Site → Matrix (Fin 6) (Fin 6) ℚ)
    (g : ℚ) (p : Site) (A : Table) (q : ℤ) : Bool :=
  (List.finRange 21).all fun i => (List.finRange 21).all fun j =>
    decide (midBlock D C g p (flat.symm i) (flat.symm j) = (A i j : ℚ) / q)

@[expose] def checkUpperControl (D : SignedRow ℚ) (C : Site → Matrix (Fin 6) (Fin 6) ℚ)
    (A : Table) (q : ℤ) : Bool :=
  (List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    decide (upperBalance D C i j = (A i.val j.val : ℚ) / q)

/-- Split this test by coefficient or by row when generating large data files. -/
@[expose] def checkSample (x : SignedData ℚ) (U : Fin 17 → SignedRow ℚ) (a b s : ℚ) : Bool :=
  (List.finRange 5).all fun l =>
    (List.finRange 15).all fun i => (List.finRange 15).all fun j =>
      decide (signedChain x s l i j = signedBernsteinQ U a b s l i j)

theorem checkSample_eq {x : SignedData ℚ} {U : Fin 17 → SignedRow ℚ} {a b s : ℚ}
    (h : checkSample x U a b s = true) : signedChain x s = signedBernsteinQ U a b s := by
  simp only [checkSample, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at h
  exact funext fun l => Matrix.ext (h l)

private theorem checkBound_real {D : SignedRow ℚ} {g : ℚ} (h : checkBound D g = true) :
    CoeffBound (realRow D) (g : ℝ) := by
  simp only [checkBound, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at h
  intro l hl hu i j
  simp only [realRow, Matrix.map_apply]
  exact_mod_cast h l i j hl hu

@[expose] noncomputable def realAlloc (C : Site → Matrix (Fin 6) (Fin 6) ℚ) (p : Site) :
    Square 6 := (C p).map (Rat.cast : ℚ → ℝ)

private theorem mid_cast (D : SignedRow ℚ) (C : Site → Matrix (Fin 6) (Fin 6) ℚ)
    (g : ℚ) (p : Site) (i j : Fin 15 ⊕ Fin 6) :
    (↑(midBlock D C g p i j) : ℝ) = midBlock (realRow D) (realAlloc C) g p i j := by
  cases i <;> cases j <;>
    simp [midBlock, localBlock, guarded, pencil, edge, signedY, realRow, realAlloc,
      Matrix.one_apply, apply_ite Rat.cast, apply_dite Rat.cast, Function.swap]

theorem checkMidControl_eq {D : SignedRow ℚ} {C : Site → Matrix (Fin 6) (Fin 6) ℚ}
    {g : ℚ} {p : Site} {A : Table} {q : ℤ} (h : checkMidControl D C g p A q = true) :
    midBlock (realRow D) (realAlloc C) g p = (scaled 21 A q).submatrix flat flat := by
  simp only [checkMidControl, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at h
  ext i j
  have h' := h (flat i) (flat j)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
  refine (mid_cast D C g p i j).symm.trans ?_
  simpa only [Rat.cast_div, Rat.cast_intCast, scaled, of_apply, submatrix_apply] using
    congrArg (Rat.cast : ℚ → ℝ) h'

theorem checkUpperControl_eq {D : SignedRow ℚ} {C : Site → Matrix (Fin 6) (Fin 6) ℚ}
    {A : Table} {q : ℤ} (h : checkUpperControl D C A q = true) :
    upperBalance (realRow D) (realAlloc C) = scaled 6 A q := by
  simp only [checkUpperControl, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at h
  ext i j
  simpa [upperBalance, realRow, realAlloc, signedY, Matrix.sum_apply, scaled] using
    congrArg (Rat.cast : ℚ → ℝ) (h i j)

/-! ## Generating the 21 by 21 controls without rational matrix arithmetic

Use a common denominator d for all five signed coefficients and e for the
allocations. Choose q divisible by d times 10^36, e, the guard denominator
and the square scale times every binomial coefficient. The six rational
equalities below are shared by all 17 controls of the site.
-/

@[expose] def rowQ (D : Fin 5 → Table) (d : ℤ) : SignedRow ℚ :=
  fun l => of fun i j => (D l i j : ℚ) / d

@[expose] def allocQ (V : Site → Table) (e : ℤ) (p : Site) :
    Matrix (Fin 6) (Fin 6) ℚ := of fun i j => (V p i j : ℚ) / e

@[expose] def multipliers (d e q : ℤ) (g : ℚ) (p : Site) : Fin 6 → ℚ :=
  let w := (q : ℚ) / d
  ![w, w * zMid p.2, w * kMid p.1, w * zMid p.2 * kMid p.1,
    (q : ℚ) * nodeGuard g, (q : ℚ) / e]

@[expose] def checkScales (d e q : ℤ) (g : ℚ) (p : Site) (f : Fin 6 → ℤ) : Bool :=
  decide (0 < q) && (List.finRange 6).all fun i =>
    decide ((f i : ℚ) = multipliers d e q g p i)

/-- This table can be passed directly as controls to compact. -/
@[expose] def localNum (D : Fin 5 → Table) (V : Table) (f : Fin 6 → ℤ) : Table :=
  fun i j =>
    if i < 15 then
      if j < 15 then
        f 0 * D 0 i j + f 1 * D 1 i j + f 2 * D 2 i j + f 3 * D 3 i j -
          if i = j then f 4 else 0
      else if i < 6 then -(f 0 * D 4 i (j - 15)) else 0
    else if j < 15 then
      if j < 6 then -(f 0 * D 4 j (i - 15)) else 0
    else f 5 * V (i - 15) (j - 15)

theorem localNum_correct {d e q : ℤ} {g : ℚ} {p : Site} {f : Fin 6 → ℤ}
    (h : checkScales d e q g p f = true) (D : Fin 5 → Table) (V : Site → Table) :
    checkMidControl (rowQ D d) (allocQ V e) g p (localNum D (V p) f) q = true := by
  simp only [checkScales, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, decide_eq_true_eq] at h
  simp only [checkMidControl, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq]
  intro i j
  apply (eq_div_iff (show (q : ℚ) ≠ 0 by exact_mod_cast h.1.ne')).mpr
  obtain ⟨i, rfl⟩ := flat.surjective i
  obtain ⟨j, rfl⟩ := flat.surjective j
  have hl (a : Fin 15) : (flat (Sum.inl a)).val = a.val := rfl
  have hr (a : Fin 6) : (flat (Sum.inr a)).val = 15 + a.val := rfl
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  cases i <;> cases j <;>
    simp only [midBlock, localBlock, guarded, pencil, rowQ, Rat.cast_eq_id, id_eq,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.neg_apply, transpose_apply, edge, signedY, submatrix_apply, front,
      Fin.val_castAdd, of_apply, dite_eq_ite, allocQ, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, localNum, hl, hr, Fin.is_lt,
      ↓reduceIte, Fin.val_inj, add_lt_iff_neg_left, not_lt_zero, add_tsub_cancel_left,
      Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, h.2, multipliers,
      cons_val_zero, cons_val_one, Matrix.cons_val, apply_ite (Int.cast : ℤ → ℚ),
      Int.cast_zero] <;>
    (try split_ifs) <;> ring

@[expose] def checkUpperScales (d e q u : ℤ) (f : Site → ℤ) : Bool :=
  decide (0 < q ∧ (u : ℚ) = (q : ℚ) / d) &&
    (List.finRange 4).all fun i => (List.finRange 7).all fun j =>
      decide ((f (i, j) : ℚ) = (q : ℚ) / e * weightMax (i, j))

@[expose] def upperNum (D : Fin 5 → Table) (V : Site → Table)
    (u : ℤ) (f : Site → ℤ) : Table :=
  fun i j => u * D 4 i j - ∑ p, f p * V p i j

theorem upperNum_correct {d e q u : ℤ} {f : Site → ℤ}
    (h : checkUpperScales d e q u f = true) (D : Fin 5 → Table) (V : Site → Table) :
    checkUpperControl (rowQ D d) (allocQ V e) (upperNum D V u f) q = true := by
  simp only [checkUpperScales, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, decide_eq_true_eq] at h
  have hw (p : Site) : (f p : ℚ) = (q : ℚ) / e * weightMax p := h.2 p.1 p.2
  simp only [checkUpperControl, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq]
  intro i j
  apply (eq_div_iff (show (q : ℚ) ≠ 0 by exact_mod_cast h.1.1.ne')).mpr
  simp only [upperBalance, upperNum, signedY, submatrix_apply, front, Fin.val_castAdd,
    Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rowQ, allocQ,
    of_apply, Int.cast_sub, Int.cast_mul, Int.cast_sum, hw, h.1.2, Rat.cast_id,
    sub_mul, Finset.sum_mul]
  congr 1
  · ring
  exact sum_congr rfl fun p _ => by ring

section Weighted

variable {ι : Type*} [Fintype ι] (w : ι → ℝ) (D : ι → SignedRow ℝ)
  (V : ι → Site → Square 6)

private theorem bound_sum {g : ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (h : ∀ i, CoeffBound (D i) g) : CoeffBound (∑ i, w i • D i) g := by
  intro l hl hu a b
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  constructor
  · exact sum_congr rfl fun i _ => congrArg (w i * ·) (h i l hl hu a b).1
  calc
    _ ≤ ∑ i, |w i * D i l a b| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i, w i * g := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (h i l hl hu a b).2 (hw i)
    _ = g := by rw [← Finset.sum_mul, hw', one_mul]

private theorem guarded_sum (hw : ∑ i, w i = 1) (g : ℚ) (p : Site) :
    guarded (∑ i, w i • D i) g p = ∑ i, w i • guarded (D i) g p := by
  ext a b
  simp only [guarded, pencil, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, mul_add,
    sum_add_distrib, sum_sub_distrib]
  rw [← Finset.sum_mul, hw, one_mul]
  simp only [Finset.mul_sum, mul_left_comm]

private theorem mid_sum (hw : ∑ i, w i = 1) (g : ℚ) (p : Site) :
    midBlock (∑ i, w i • D i) (fun q => ∑ i, w i • V i q) g p =
      ∑ i, w i • midBlock (D i) (V i) g p := by
  ext (a | a) (b | b) <;>
    simp only [midBlock, localBlock, guarded_sum w D hw, Matrix.sum_apply, Matrix.smul_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      transpose_apply, Matrix.neg_apply, edge, of_apply, signedY, submatrix_apply,
      Finset.sum_apply, Pi.smul_apply]
  all_goals split <;> simp [sum_neg_distrib]

private theorem upper_sum :
    upperBalance (∑ i, w i • D i) (fun q => ∑ i, w i • V i q) =
      ∑ i, w i • upperBalance (D i) (V i) := by
  ext a b
  simp only [upperBalance, signedY, submatrix_apply, Finset.sum_apply, Pi.smul_apply,
    Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_sub, sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset Site))]
  simp only [mul_left_comm]

end Weighted

variable {U : Fin 17 → SignedRow ℚ} {V : Fin 17 → Site → Matrix (Fin 6) (Fin 6) ℚ}

@[expose] noncomputable def basis16 (a b s : ℝ) (i : Fin 17) :=
  bernsteinBasis 16 i ((s - a) / (b - a))

private theorem basis16_sum (a b s : ℝ) : ∑ i, basis16 a b s i = 1 :=
  (Fin.sum_univ_eq_sum_range (fun i => bernsteinBasis 16 i ((s - a) / (b - a))) 17).trans
    (sum_bernsteinBasis _ _)

private theorem poly16_eq (n : ℕ) (W : Witness) (a b s : ℝ) :
    poly16 n W.controls W.denom a b s =
      ∑ i, basis16 a b s i • scaled n (W.controls i) W.denom := by
  rw [poly16, bernsteinPoly, coord,
    show (1 + (2 * ((s - a) / (b - a)) - 1)) / 2 = (s - a) / (b - a) by ring]
  rfl

/-- Check the rational guard at the 17 shared controls once for all sites. -/
theorem signedBernstein_bound {a b s : ℝ} {g : ℚ} (hab : a < b) (hs : s ∈ Set.Icc a b)
    (h : ∀ i, checkBound (U i) g = true) :
    CoeffBound (signedBernstein (fun i => realRow (U i)) a b s) (g : ℝ) := by
  apply bound_sum (basis16 a b s) _ _ (basis16_sum a b s) (fun i => checkBound_real (h i))
  intro i
  exact bernsteinBasis_nonneg _ _ (div_nonneg (sub_nonneg.mpr hs.1) (sub_pos.mpr hab).le)
    ((div_le_one (sub_pos.mpr hab)).mpr (by linarith [hs.2]))

/-- The auxiliary polynomial is shared by the local and the balance checks. -/
@[expose] noncomputable def allocation (V : Fin 17 → Site → Matrix (Fin 6) (Fin 6) ℚ)
    (a b s : ℝ) (p : Site) := ∑ i, basis16 a b s i • realAlloc (V i) p

theorem midBlock_of_check {g : ℚ} {p : Site} {W : Witness}
    (h : W.check 21 = true)
    (he : ∀ i, checkMidControl (U i) (V i) g p (W.controls i) W.denom = true)
    {a b s : ℝ} (hab : a < b) (hs : s ∈ Set.Icc a b) :
    (midBlock (signedBernstein (fun i => realRow (U i)) a b s)
      (allocation V a b s) g p).PosDef := by
  have hp := (checkSOS16_posDef h hab hs).submatrix flat.injective
  rw [poly16_eq 21 W] at hp
  have hm := mid_sum (basis16 a b s) (fun i => realRow (U i)) (fun i => realAlloc (V i))
    (basis16_sum a b s) g p
  refine Eq.mp (congrArg Matrix.PosDef ?_) hp
  refine Eq.trans ?_ hm.symm
  ext i j
  simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, fun k =>
    checkMidControl_eq (C := V k) (he k)]

theorem upperBalance_of_check {W : Witness} (h : W.check 6 = true)
    (he : ∀ i, checkUpperControl (U i) (V i) (W.controls i) W.denom = true)
    {a b s : ℝ} (hab : a < b) (hs : s ∈ Set.Icc a b) :
    (upperBalance (signedBernstein (fun i => realRow (U i)) a b s)
      (allocation V a b s)).PosDef := by
  have hp := checkSOS16_posDef h hab hs
  rw [poly16_eq 6 W] at hp
  have hm := upper_sum (basis16 a b s) (fun i => realRow (U i)) (fun i => realAlloc (V i))
  simp only [fun k => checkUpperControl_eq (he k)] at hm
  exact hm.symm ▸ hp

/-- One reusable subinterval. The control identities and SOS checks can be
proved independently for each site. The common input is a table of 17 signed
rows recovered at distinct rational interpolation points. -/
theorem signedChain_interval_sos16 {x : SignedData ℚ} (hd : 6 ≤ x.fd) (hu : x.fd + 1 ≤ 16)
    {a b : ℚ} (hab : a < b) (z : Fin 17 → ℚ) (hz : Function.Injective z)
    (he : ∀ i, signedChain x (z i) = signedBernsteinQ U a b (z i))
    {g : ℚ} (hg : ∀ i, checkBound (U i) g = true)
    (L : Site → Witness) (B : Witness)
    (hl : ∀ p, (L p).check 21 = true) (hb : B.check 6 = true)
    (hm : ∀ p i, checkMidControl (U i) (V i) g p ((L p).controls i) (L p).denom = true)
    (ht : ∀ i, checkUpperControl (U i) (V i) (B.controls i) B.denom = true)
    {s : ℝ} (hs : s ∈ Set.Icc (a : ℝ) b) :
    (signedOperator (signedChain x.real s)).PosDef := by
  have h' : (a : ℝ) < b := Rat.cast_lt.mpr hab
  have hi (i : Fin 17) : signedChain x.real (z i) =
      signedBernstein (fun j => realRow (U j)) a b (z i) := by
    rw [← signedChain_real, he, signedBernsteinQ_real]
  rw [signedChain_eq_bernstein_of_nodes x.real hd hu (fun j => realRow (U j))
    (fun j => (z j : ℝ)) (Rat.cast_injective.comp hz) hi]
  exact signedBordered_posDef_of_midpoint (signedBernstein_bound h' hs hg)
    (fun p => midBlock_of_check (hl p) (hm p) h' hs)
    (upperBalance_of_check hb ht h' hs).posSemidef

/-- Paste adjacent subintervals. Each piece may use its own witnesses and
interpolation grid. The endpoints need only bracket the unit interval. -/
theorem signedChain_cover {x : SignedData ℝ} {n : ℕ} (grid : Fin (n + 1) → ℚ)
    (h₀ : grid 0 ≤ -1) (h₁ : 1 ≤ grid (Fin.last n))
    (h : ∀ i : Fin n, ∀ s ∈ Set.Icc (grid i.castSucc : ℝ) (grid i.succ),
      (signedOperator (signedChain x s)).PosDef)
    (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (signedOperator (signedChain x s)).PosDef := by
  have hstart : (grid 0 : ℝ) ≤ s := le_trans (by exact_mod_cast h₀) hs.1
  have hend : s ≤ (grid (Fin.last n) : ℝ) := hs.2.trans (by exact_mod_cast h₁)
  by_contra hn
  have step : ∀ i : Fin (n + 1), (grid i : ℝ) ≤ s := by
    intro i
    induction i using Fin.induction with
    | zero => exact hstart
    | succ i ih =>
      exact le_of_not_ge fun hi => hn (h i s ⟨ih, hi⟩)
  cases n with
  | zero =>
    have ht : grid (Fin.last 0) = grid 0 := rfl
    linarith only [h₀, h₁, ht]
  | succ n => exact hn (h (Fin.last n) s ⟨step _, hend⟩)

end BlockCert

end Paley.Higher.FinalSigned
