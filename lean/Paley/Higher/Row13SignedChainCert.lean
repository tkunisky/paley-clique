/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BernsteinMatrixCert
public import Paley.Quartet.FreeModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The order-ten Gauss–Lobatto rule and the signed test for Row 13

The monic recurrence uses squared Jacobi entries. Scaling by the square roots of the
monic norms recovers the symmetric operator. The same norms clear its radicals in
the signed test, where coordinates are ordered by block first.

The input is the order-ten witness at `c = 0.6148` in the verification certificate.
The Chebyshev coefficients of `T` and its positivity proof come from `BernsteinMatrixCert`.
-/

public section

namespace Paley.Higher

open Matrix Finset Paley.Tree Paley.Tree.Cholesky Quartet

/-- Odd moments vanish. The even numerator is the binomial convolution of Catalan numbers. -/
@[expose] def semicircleAvgMoment (k : ℕ) : ℚ :=
  if k % 2 = 0 then semicircleSumEvenMoment (k / 2) else 0

theorem integral_semicircleAvgMoment (k : ℕ) :
    (∫ x in (-2 : ℝ)..2, ∫ y in (-2 : ℝ)..2,
      semicircleDensity x * semicircleDensity y * ((x + y) / 2) ^ k) =
      (semicircleAvgMoment k : ℝ) := by
  have he (x : ℝ) :
      (∫ y in (-2 : ℝ)..2, semicircleDensity x * semicircleDensity y * ((x + y) / 2) ^ k) =
        (∫ y in (-2 : ℝ)..2, ((x + y) / 2) ^ k * semicircleDensity y) * semicircleDensity x := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun y _ => by ring
  simp_rw [he]
  unfold semicircleAvgMoment
  split
  · conv_lhs => rw [show k = 2 * (k / 2) by omega]
    exact integral_semicircleSum_even _
  · rw [Rat.cast_zero, show k = 2 * (k / 2) + 1 by omega]
    exact integral_semicircleSum_odd _

/-- Squared norm for the average law, with coefficients in increasing degree. -/
@[expose] def lobattoNorm (p : List ℚ) : ℚ :=
  ((List.range p.length).map fun i => ((List.range p.length).map fun j =>
    p[i]! * p[j]! * semicircleAvgMoment (i + j)).sum).sum

/-- Compute the interior Jacobi coefficients and the pivot of the leading minor at 2.
The edge list is stored in reverse order. -/
@[expose] def lobattoSteps : ℕ → List ℚ × List ℚ × ℚ × ℚ × List ℚ
  | 0 => ([], [1], 1, 2, [0])
  | k + 1 =>
    let (prev, p, h, a, r) := lobattoSteps k
    let y := (0 :: p).zipWith (fun x z => x - r.head! * z) (prev ++ [0, 0])
    let h' := lobattoNorm y
    let t := h' / h
    (p, y, h', 2 - t / a, t :: r)

/-- Squared edges for order `n ≥ 2`, with an initial zero. The last pivot vanishes. -/
@[expose] def lobattoJacobi (n : ℕ) : List ℚ :=
  let (_, _, _, a, r) := lobattoSteps (n - 2)
  (2 * a :: r).reverse

/-- Squared monic norms and edge weights, with edge `j` joining `j - 1` to `j`. -/
@[expose] def lobattoBlocks (n : ℕ) : List ℚ × List ℚ :=
  let b := (List.range n).map fun i => ((lobattoJacobi n).tail.take i).prod
  (b, 0 :: b.tail)

/-- Multiplication by the variable in the monic basis. -/
@[expose] def lobattoMonic (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  of fun i j => if i.val + 1 = j.val then (lobattoJacobi n)[j.val]!
    else if j.val + 1 = i.val then 1 else 0

@[expose] def lobattoWeight (n : ℕ) (i : Fin n) : ℚ := (lobattoBlocks n).1[i.val]!

private theorem weights_pos : ∀ i : Fin 10, 0 < lobattoWeight 10 i := by
  decide +kernel

-- The rational matrix powers through degree 17 give the return weights at the first site.
set_option maxHeartbeats 4000000 in
-- Reduction expands all eighteen powers and the matching Catalan sums.
private theorem monic_moments : ∀ k : Fin 18,
    (lobattoMonic 10 ^ k.val) 0 0 = semicircleAvgMoment k.val := by
  decide +kernel

/-- Pivots of the unscaled symmetric endpoint tests, including the zero last pivot. -/
@[expose] def lobattoPivot (n : ℕ) (i : Fin n) : ℚ :=
  ((lobattoJacobi n).tail.take i.val).foldl (fun a r => 2 - r / a) 2

theorem lobatto_pivots :
    (∀ i : Fin 10, i.val < 9 → 0 < lobattoPivot 10 i) ∧ lobattoPivot 10 9 = 0 := by
  decide +kernel

private def pivotDiag (i : Fin 10) := lobattoWeight 10 i * lobattoPivot 10 i

private def bidiagonal (plus : Bool) : Matrix (Fin 10) (Fin 10) ℚ :=
  of fun i j => if i = j then 1 else if j.val + 1 = i.val then
    (if plus then 1 else -1) * (lobattoJacobi 10)[i.val]! / lobattoPivot 10 j else 0

-- The monic basis gives rational LDL factors for both endpoint tests.
set_option maxHeartbeats 4000000 in
-- The two dense products check 200 rational entries, including the last row.
private theorem endpoint_factor : ∀ plus : Bool, ∀ i j : Fin 10,
    (diagonal (lobattoWeight 10) *
      (if plus then (1 + 1) + lobattoMonic 10 else (1 + 1) - lobattoMonic 10)) i j =
    (bidiagonal plus * diagonal pivotDiag * (bidiagonal plus)ᵀ) i j := by
  decide +kernel

/-- The symmetric Jacobi operator has zero diagonal and positive square-root edges. -/
@[expose] noncomputable def lobattoOperator (n : ℕ) : Square n :=
  of fun i j => if i.val + 1 = j.val then Real.sqrt ((lobattoJacobi n)[j.val]! : ℚ)
    else if j.val + 1 = i.val then Real.sqrt ((lobattoJacobi n)[i.val]! : ℚ) else 0

private noncomputable def rootWeight (i : Fin 10) := Real.sqrt (lobattoWeight 10 i : ℝ)

private theorem weight_real (i : Fin 10) : 0 < (lobattoWeight 10 i : ℝ) :=
  Rat.cast_pos.mpr (weights_pos i)

private theorem edge_step (i j : Fin 10) (h : i.val + 1 = j.val) :
    0 ≤ ((lobattoJacobi 10)[j.val]! : ℚ) ∧
    lobattoWeight 10 j = lobattoWeight 10 i * (lobattoJacobi 10)[j.val]! := by
  revert i j
  decide +kernel

private theorem root_step (i j : Fin 10) (h : i.val + 1 = j.val) :
    rootWeight j = rootWeight i * Real.sqrt ((lobattoJacobi 10)[j.val]! : ℚ) := by
  rw [rootWeight, (edge_step i j h).2, Rat.cast_mul, Real.sqrt_mul (weight_real i).le]
  rfl

private noncomputable def liftRat :
    Matrix (Fin 10) (Fin 10) ℚ →+* Square 10 := (Rat.castHom ℝ).mapMatrix

private theorem intertwine : SemiconjBy (diagonal rootWeight)
    (liftRat (lobattoMonic 10)) (lobattoOperator 10) := by
  unfold SemiconjBy
  ext i j
  rw [diagonal_mul, mul_diagonal]
  change rootWeight i * (↑(lobattoMonic 10 i j) : ℝ) = _
  simp only [lobattoMonic, lobattoOperator, of_apply]
  split
  · next h =>
      rw [root_step i j h, mul_left_comm, Real.mul_self_sqrt (Rat.cast_nonneg.mpr
        (edge_step i j h).1)]
  · split
    · next h => rw [root_step j i h, Rat.cast_one, mul_one, mul_comm]
    · rw [Rat.cast_zero, mul_zero, zero_mul]

/-- The moments at the first coordinate agree through degree `2 * 10 - 3`. -/
theorem lobatto_moments (k : ℕ) (hk : k ≤ 17) :
    (lobattoOperator 10 ^ k) 0 0 = (semicircleAvgMoment k : ℝ) := by
  have h := congrArg (fun A : Square 10 => A 0 0) (intertwine.pow_right k).eq
  rw [← map_pow] at h
  simp only [diagonal_mul, mul_diagonal] at h
  change rootWeight 0 * (↑((lobattoMonic 10 ^ k) 0 0) : ℝ) = _ at h
  rw [show (lobattoMonic 10 ^ k) 0 0 = semicircleAvgMoment k from
    monic_moments ⟨k, Nat.lt_succ_of_le hk⟩, mul_comm] at h
  exact mul_right_cancel₀ (Real.sqrt_pos.mpr (weight_real 0)).ne' h.symm

private theorem lift_diagonal (v : Fin 10 → ℚ) :
    liftRat (diagonal v) = diagonal (fun i => (v i : ℝ)) :=
  diagonal_map (map_zero (Rat.castHom ℝ))

private theorem square_scale :
    liftRat (diagonal (lobattoWeight 10)) = diagonal rootWeight * diagonal rootWeight := by
  rw [lift_diagonal, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => (Real.mul_self_sqrt (weight_real i).le).symm)

/-- Scaling both sides of the Jacobi operator by the square roots of the weights gives
the rational symmetric edge matrix used by the signed test. -/
theorem lobatto_scaled :
    let D := diagonal fun i : Fin 10 => Real.sqrt (lobattoWeight 10 i : ℝ)
    D * lobattoOperator 10 * D = of fun i j =>
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        (↑((lobattoBlocks 10).2[max i.val j.val]! : ℚ) : ℝ) else 0 := by
  have he : ∀ i j : Fin 10, lobattoWeight 10 i * lobattoMonic 10 i j =
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        (lobattoBlocks 10).2[max i.val j.val]! else 0 := by decide +kernel
  change diagonal rootWeight * lobattoOperator 10 * diagonal rootWeight = _
  rw [Matrix.mul_assoc, ← intertwine.eq, ← Matrix.mul_assoc, ← square_scale, ← map_mul]
  ext i j
  change (↑((diagonal (lobattoWeight 10) * lobattoMonic 10) i j) : ℝ) = _
  rw [diagonal_mul, he, of_apply]
  split <;> simp

private theorem endpoint_psd (plus : Bool) :
    (if plus then (1 + 1) + lobattoOperator 10 else (1 + 1) - lobattoOperator 10).PosSemidef := by
  have hd : (liftRat (diagonal pivotDiag)).PosSemidef := by
    rw [lift_diagonal]
    refine PosSemidef.diagonal fun i => Rat.cast_nonneg.mpr
      (mul_nonneg (weights_pos i).le ?_)
    by_cases hi : i.val < 9
    · exact (lobatto_pivots.1 i hi).le
    · rw [show i = 9 from Fin.ext (by change i.val = 9; omega), lobatto_pivots.2]
  have hp := hd.mul_mul_conjTranspose_same (liftRat (bidiagonal plus))
  rw [conjTranspose_eq_transpose_of_trivial] at hp
  have hf := congrArg liftRat (Matrix.ext (endpoint_factor plus))
  rw [map_mul, map_mul, map_mul] at hf
  have hp : (liftRat (diagonal (lobattoWeight 10)) *
      liftRat (if plus then (1 + 1) + lobattoMonic 10 else (1 + 1) - lobattoMonic 10)).PosSemidef :=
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
theorem lobatto_support :
    ((2 : ℝ) • (1 : Square 10) - lobattoOperator 10).PosSemidef ∧
    ((2 : ℝ) • (1 : Square 10) + lobattoOperator 10).PosSemidef := by
  rw [two_smul]
  exact ⟨endpoint_psd false, endpoint_psd true⟩

namespace SignedChain

@[expose] def dCoeff : ℕ → Table
  | 0 => Degree8.readTable [
      [161009373601455321600000000000000, 56186293172314845960000000000000],
      [56186293172314845960000000000000, 21034775501099748360000000000000]]
  | 1 => Degree8.readTable [
      [27486870769773218160000000000000, 8723636829679393440000000000000],
      [8723636829679393440000000000000, 2835228631885520724000000000000]]
  | 2 => Degree8.readTable [
      [24374724068841279840000000000000, 7562126225957667084000000000000],
      [7562126225957667084000000000000, 2198656423937322720000000000000]]
  | 3 => Degree8.readTable [
      [7236651262973766480000000000000, 2328070338789048252000000000000],
      [2328070338789048252000000000000, 731911253650416252000000000000]]
  | 4 => Degree8.readTable [
      [4408129267761912084000000000000, 1526729483612858868000000000000],
      [1526729483612858868000000000000, 538045162976429740800000000000]]
  | 5 => Degree8.readTable [
      [1409157386673405516000000000000, 473072911123945356000000000000],
      [473072911123945356000000000000, 159626143575870627600000000000]]
  | 6 => Degree8.readTable [
      [636428706144981372000000000000, 213514459183039316400000000000],
      [213514459183039316400000000000, 68470112622585587760000000000]]
  | 7 => Degree8.readTable [
      [258299927469593604000000000000, 84297931712632925280000000000],
      [84297931712632925280000000000, 25497688911166571400000000000]]
  | 8 => Degree8.readTable [
      [179945101925209252800000000000, 46305496103684176800000000000],
      [46305496103684176800000000000, 11850565442298453360000000000]]
  | _ => fun _ _ => 0

@[expose] def uCoeff : Table := Degree8.readTable [
    [1133999999991743824800000000000000, 370090137765894033600000000000000],
    [370090137765894033600000000000000, 50044103508245570640000000000000]]

end SignedChain

/-- The rational Chebyshev coefficients of `d`. -/
@[expose] def row13D (k : Fin 9) : Matrix (Fin 2) (Fin 2) ℚ :=
  of fun i j => (SignedChain.dCoeff k i j : ℚ) / row13Den

/-- The signed coupling matrix. The scalar in the outer certificate has the same short name. -/
@[expose] def SignedChain.row13U : Matrix (Fin 2) (Fin 2) ℚ :=
  of fun i j => (SignedChain.uCoeff i j : ℚ) / row13Den

/-- Evaluation of the nine Chebyshev coefficients. -/
@[expose] noncomputable def row13DEval (s : ℝ) : Square 2 :=
  chebEval 8 (fun k => (row13D k).map (Rat.cast : ℚ → ℝ)) s

/-- Block entries of the signed chain in row-major order. The superdiagonal starts
with `u[1]`. The first diagonal block is just `d(s)`. -/
@[expose] noncomputable def row13SignedChain (s : ℝ) : Square 20 :=
  of fun i j =>
    let a := i.val / 2
    let b := j.val / 2
    let x : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
    let y : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
    let w := (lobattoBlocks 10).1
    let u := (lobattoBlocks 10).2
    if a = b then
      (w[a]! : ℚ) * (row13DEval s x y + row13T s x y) - (if a = 0 then row13T s x y else 0)
    else if a + 1 = b ∨ b + 1 = a then
      -((u[max a b]! : ℚ) * (SignedChain.row13U x y : ℝ))
    else 0

namespace SignedChain

private def blockDen : ℤ := 45157202373890185000863006720

private def blockNum : ℕ → ℤ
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

private def coefficients (k : ℕ) : Table := fun i j =>
  let a := i / 2
  let b := j / 2
  let x := i % 2
  let y := j % 2
  let T := row13TCoeff k x y
  if a = b then blockNum a * (dCoeff k x y + T) - (if a = 0 then blockDen * T else 0)
  else if k = 0 ∧ (a + 1 = b ∨ b + 1 = a) then -(blockNum (max a b) * uCoeff x y)
  else 0

private def denom : ℤ := blockDen * row13Den

private theorem weights_clear : ∀ i : Fin 10,
    (lobattoBlocks 10).1[i.val]! = (blockNum i : ℚ) / blockDen ∧
    (i.val ≠ 0 → (lobattoBlocks 10).2[i.val]! = (blockNum i : ℚ) / blockDen) := by
  decide +kernel

private theorem diagonal_entry (s : ℝ) (a : ℕ) (ha : a < 10) (x y : Fin 2) :
    (↑((lobattoBlocks 10).1[a]! : ℚ) : ℝ) * (row13DEval s x y + row13T s x y) -
      (if a = 0 then row13T s x y else 0) =
    ∑ k : Fin 9, chebHalf k (2 * s) *
      ((↑(blockNum a * (dCoeff k x y + row13TCoeff k x y) -
        (if a = 0 then blockDen * row13TCoeff k x y else 0)) : ℝ) / denom) := by
  have hb : (blockDen : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by decide +kernel)
  rw [(weights_clear ⟨a, ha⟩).1]
  simp only [row13DEval, row13D, row13T, chebEval, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.map_apply, of_apply, scaled, Rat.cast_div, Rat.cast_intCast, denom,
    Int.cast_mul, Int.cast_sub, Int.cast_add, ← sum_add_distrib, Finset.mul_sum]
  split
  · rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [Int.cast_mul]
    field_simp
  · rw [sub_zero]
    refine sum_congr rfl fun k _ => ?_
    simp only [Int.cast_zero, sub_zero]
    ring

private theorem chain_eq (s : ℝ) : row13SignedChain s =
    chebEval 8 (fun k => scaled 20 (coefficients k) denom) s := by
  ext i j
  simp only [row13SignedChain, of_apply, chebEval, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, scaled, coefficients]
  by_cases h : i.val / 2 = j.val / 2
  · simp only [ite_eq_left h]
    exact diagonal_entry s _ (by omega) _ _
  simp only [ite_eq_right h]
  split
  · next h' =>
      have hu := (weights_clear ⟨max (i.val / 2) (j.val / 2), by omega⟩).2 (by
        simp only [ne_eq]; omega)
      rw [hu, sum_eq_single (0 : Fin 9)]
      · simp only [h', and_true, Fin.val_zero, ↓reduceIte, chebHalf, one_mul, row13U,
          of_apply, Rat.cast_div, Rat.cast_intCast, Int.cast_neg, Int.cast_mul, denom]
        ring
      · intro k _ hk
        rw [ite_eq_right (fun h₁ => hk (Fin.ext h₁.1)), Int.cast_zero, zero_div, mul_zero]
      · simp
  · next h' => simp only [h', and_false, ↓reduceIte, Int.cast_zero, zero_div,
      mul_zero, sum_const_zero]

/-! ## The edge certificates

Split each interior diagonal block between its two incident edges. The share
`splitDiag e` of block `e + 1` goes to edge `e + 1`, and the rest goes to edge `e`.
The split was found by fitting Chebyshev polynomials to successive Schur complements,
starting at the far end. The denominators of `splitDiag` and its Bernstein controls
are `10^12` and `140 * 10^12`, respectively.

For each edge, subtract `10^(-7) I` numerically and use Wilson iteration on the circle
to find a spectral factor. Its centered real and imaginary parts give the two factors
below in the unnormalized Bernstein basis, at denominator `10^11`. Only the nine exact
residual controls on each edge need a positivity check. Each uses one Bernstein leaf
with the identity congruence. The proofs use no assumption on the numerical fits.
-/

private def splitDiag0 : ℕ → Table
  | 0 => Degree8.readTable [
      [48300314968, 16846971909],
      [16846971909, 6330803608]]
  | 1 => Degree8.readTable [
      [8420484720, 2674524852],
      [2674524852, 868818384]]
  | 2 => Degree8.readTable [
      [7463728397, 2317872882],
      [2317872882, 676143321]]
  | 3 => Degree8.readTable [
      [2246773881, 723301546],
      [723301546, 227845636]]
  | 4 => Degree8.readTable [
      [1369703433, 474504291],
      [474504291, 166966988]]
  | 5 => Degree8.readTable [
      [448245005, 150097774],
      [150097774, 50730989]]
  | 6 => Degree8.readTable [
      [208579613, 68542974],
      [68542974, 22341615]]
  | 7 => Degree8.readTable [
      [85038079, 28079551],
      [28079551, 9223530]]
  | 8 => Degree8.readTable [
      [39658648, 13304730],
      [13304730, 4475202]]
  | _ => fun _ _ => 0

private def splitDiag1 : ℕ → Table
  | 0 => Degree8.readTable [
      [40472261415, 14114795982],
      [14114795982, 5304236138]]
  | 1 => Degree8.readTable [
      [7154508559, 2274916973],
      [2274916973, 739508231]]
  | 2 => Degree8.readTable [
      [6339816901, 1971794917],
      [1971794917, 576919629]]
  | 3 => Degree8.readTable [
      [1927471302, 621193259],
      [621193259, 196033899]]
  | 4 => Degree8.readTable [
      [1177062192, 407424478],
      [407424478, 143184365]]
  | 5 => Degree8.readTable [
      [390634543, 130806472],
      [130806472, 44193117]]
  | 6 => Degree8.readTable [
      [183295358, 60294716],
      [60294716, 19681667]]
  | 7 => Degree8.readTable [
      [75585997, 24979490],
      [24979490, 8214917]]
  | 8 => Degree8.readTable [
      [35509481, 11911781],
      [11911781, 4005640]]
  | _ => fun _ _ => 0

private def splitDiag2 : ℕ → Table
  | 0 => Degree8.readTable [
      [36181585542, 12617548593],
      [12617548593, 4741975119]]
  | 1 => Degree8.readTable [
      [6440364734, 2048942862],
      [2048942862, 666275365]]
  | 2 => Degree8.readTable [
      [5706244920, 1776045056],
      [1776045056, 520404277]]
  | 3 => Degree8.readTable [
      [1744142622, 562427531],
      [562427531, 177651175]]
  | 4 => Degree8.readTable [
      [1066267066, 368920669],
      [368920669, 129572018]]
  | 5 => Degree8.readTable [
      [356714047, 119451543],
      [119451543, 40349718]]
  | 6 => Degree8.readTable [
      [168243291, 55374574],
      [55374574, 18090070]]
  | 7 => Degree8.readTable [
      [69900217, 23112278],
      [23112278, 7606142]]
  | 8 => Degree8.readTable [
      [33013113, 11074530],
      [11074530, 3723790]]
  | _ => fun _ _ => 0

private def splitDiag3 : ℕ → Table
  | 0 => Degree8.readTable [
      [33276395286, 11603498181],
      [11603498181, 4361816565]]
  | 1 => Degree8.readTable [
      [5964552879, 1898584421],
      [1898584421, 617593034]]
  | 2 => Degree8.readTable [
      [5284096229, 1645848941],
      [1645848941, 482946610]]
  | 3 => Degree8.readTable [
      [1625393251, 524462437],
      [524462437, 165823630]]
  | 4 => Degree8.readTable [
      [995322795, 344226710],
      [344226710, 120820074]]
  | 5 => Degree8.readTable [
      [336578343, 112719550],
      [112719550, 38070318]]
  | 6 => Degree8.readTable [
      [159974781, 52692448],
      [52692448, 17231619]]
  | 7 => Degree8.readTable [
      [67269502, 22259261],
      [22259261, 7332688]]
  | 8 => Degree8.readTable [
      [32068046, 10758948],
      [10758948, 3617709]]
  | _ => fun _ _ => 0

private def splitDiag4 : ℕ → Table
  | 0 => Degree8.readTable [
      [31358152698, 10932781365],
      [10932781365, 4113025999]]
  | 1 => Degree8.readTable [
      [5691760722, 1813467451],
      [1813467451, 590283278]]
  | 2 => Degree8.readTable [
      [5041478090, 1572261803],
      [1572261803, 462474762]]
  | 3 => Degree8.readTable [
      [1574253600, 508637844],
      [508637844, 161149106]]
  | 4 => Degree8.readTable [
      [968345456, 334629608],
      [334629608, 117304920]]
  | 5 => Degree8.readTable [
      [336286160, 112660755],
      [112660755, 38044547]]
  | 6 => Degree8.readTable [
      [162914101, 53753192],
      [53753192, 17619564]]
  | 7 => Degree8.readTable [
      [70567818, 23391779],
      [23391779, 7723227]]
  | 8 => Degree8.readTable [
      [34394838, 11543932],
      [11543932, 3882076]]
  | _ => fun _ _ => 0

private def splitDiag5 : ℕ → Table
  | 0 => Degree8.readTable [
      [30234456960, 10534242600],
      [10534242600, 3972158100]]
  | 1 => Degree8.readTable [
      [5811591607, 1859372801],
      [1859372801, 606904461]]
  | 2 => Degree8.readTable [
      [5141355529, 1612371616],
      [1612371616, 479357799]]
  | 3 => Degree8.readTable [
      [1691691079, 549188840],
      [549188840, 175280331]]
  | 4 => Degree8.readTable [
      [1052361499, 362561254],
      [362561254, 126505808]]
  | 5 => Degree8.readTable [
      [392351569, 131518841],
      [131518841, 44372696]]
  | 6 => Degree8.readTable [
      [197848967, 65540773],
      [65540773, 21601927]]
  | 7 => Degree8.readTable [
      [90354392, 30046708],
      [30046708, 9962849]]
  | 8 => Degree8.readTable [
      [45487925, 15267717],
      [15267717, 5131771]]
  | _ => fun _ _ => 0

private def splitDiag6 : ℕ → Table
  | 0 => Degree8.readTable [
      [32579285767, 11330384984],
      [11330384984, 4256198652]]
  | 1 => Degree8.readTable [
      [7508615606, 2431119923],
      [2431119923, 798981769]]
  | 2 => Degree8.readTable [
      [6621889077, 2111389534],
      [2111389534, 648175906]]
  | 3 => Degree8.readTable [
      [2324350260, 760503749],
      [760503749, 245917499]]
  | 4 => Degree8.readTable [
      [1447870950, 495291675],
      [495291675, 171021804]]
  | 5 => Degree8.readTable [
      [563353850, 188554591],
      [188554591, 63389201]]
  | 6 => Degree8.readTable [
      [285745262, 94898608],
      [94898608, 31408449]]
  | 7 => Degree8.readTable [
      [129145948, 42965717],
      [42965717, 14265212]]
  | 8 => Degree8.readTable [
      [63916289, 21410985],
      [21410985, 7179612]]
  | _ => fun _ _ => 0

private def splitDiag7 : ℕ → Table
  | 0 => Degree8.readTable [
      [65457961108, 22861658747],
      [22861658747, 8610126821]]
  | 1 => Degree8.readTable [
      [9537083714, 2981602086],
      [2981602086, 959235160]]
  | 2 => Degree8.readTable [
      [8486731698, 2578812151],
      [2578812151, 718748416]]
  | 3 => Degree8.readTable [
      [2250310825, 712635865],
      [712635865, 218274584]]
  | 4 => Degree8.readTable [
      [1347518835, 473156276],
      [473156276, 169756378]]
  | 5 => Degree8.readTable [
      [363339521, 121858593],
      [121858593, 41546449]]
  | 6 => Degree8.readTable [
      [149763218, 48331295],
      [48331295, 15325654]]
  | 7 => Degree8.readTable [
      [51707900, 16807098],
      [16807098, 5391731]]
  | 8 => Degree8.readTable [
      [21849251, 7364076],
      [7364076, 2498366]]
  | _ => fun _ _ => 0

private def splitDiag : ℕ → ℕ → Table
  | 0 => splitDiag0
  | 1 => splitDiag1
  | 2 => splitDiag2
  | 3 => splitDiag3
  | 4 => splitDiag4
  | 5 => splitDiag5
  | 6 => splitDiag6
  | 7 => splitDiag7
  | _ => fun _ _ _ => 0

private def factorX0 : ℕ → Table
  | 0 => Degree8.readTable [
      [20414182410, 4568934085, 13203566741, 159722420],
      [7064765946, 3375594127, 4100626841, 1279985028],
      [-78060659207, 1252785093, -50334407760, 15115948295],
      [-28954089545, 47791789975, -27938603399, 45703746397]]
  | 1 => Degree8.readTable [
      [-359966386095, -142315887086, 53433439890, -52850626456],
      [-136273700650, -97364035420, 23795493823, -26469128585],
      [1252947209562, 69114004041, -306773179933, 49265145546],
      [149072509979, -1176817376974, -46892188678, -383164161360]]
  | 2 => Degree8.readTable [
      [567353250994, 388842140643, -373624202239, 115636536054],
      [238272082499, 256824979387, -126114847150, 23152588312],
      [-1613765483538, -341213538353, 2008158545922, -493430763741],
      [509721299146, 2828839593109, 992536069676, -115935252389]]
  | 3 => Degree8.readTable [
      [-129834879165, -171726997454, -42953026704, -21094235702],
      [-55725739303, -112354628863, -15680020805, -4904269305],
      [305646268252, 166012566307, -145173152085, 90382228531],
      [-185478574039, -1225588459172, -158397859656, -79588997511]]
  | 4 => Degree8.readTable [
      [4662475497, 5856363775, 28615308634, -5091112046],
      [1418356841, 4180155034, 9441437064, -955384979],
      [-13305290230, -3007055016, -72596508408, 18263693194],
      [-9676657733, 53024593897, -29378173320, 31241595573]]
  | _ => fun _ _ => 0

private def factorX1 : ℕ → Table
  | 0 => Degree8.readTable [
      [19246715852, 2928164258, 8851375154, -2111012703],
      [6656026633, 2914954409, 2757595993, -190096131],
      [-72289574249, 6992705125, -31337518658, 18597121898],
      [-26096616803, 48837330294, -13204773600, 35328315808]]
  | 1 => Degree8.readTable [
      [-344390405205, -117619914485, 58002317323, -66969525983],
      [-129473888105, -92524977654, 22706772147, -25781488315],
      [1203000306600, -29082886800, -371739315473, 109535826238],
      [169143195160, -1211214142792, -240515802100, -398172609123]]
  | 2 => Degree8.readTable [
      [565399600604, 348659569977, -292636180099, 219104041438],
      [235884837175, 249510377232, -97269110525, 63772654608],
      [-1657528883290, -186463389292, 1728684304075, -737799071879],
      [413457981155, 2835995922275, 1167348486613, 332831971911]]
  | 3 => Degree8.readTable [
      [-143768610759, -153315356829, -45879894075, -26838724717],
      [-63171379678, -106104148470, -15334895009, -6944755247],
      [343654790030, 125374453986, -122373176110, 79634387908],
      [-226844263377, -1153063064124, -223284678634, -260434776259]]
  | 4 => Degree8.readTable [
      [4965224756, 5260591058, 23646629427, -8621711490],
      [1786225877, 3828416039, 7694629986, -2552996250],
      [-11848571244, -2960519262, -58584090193, 26419212556],
      [-1199391403, 45876246160, -21924636931, 31045637467]]
  | _ => fun _ _ => 0

private def factorX2 : ℕ → Table
  | 0 => Degree8.readTable [
      [17767547127, 2550654503, 7790306678, -1927693441],
      [6143177865, 2632753539, 2427674669, -190113074],
      [-66433507925, 6866128687, -27058468566, 16916004428],
      [-24005180230, 44765931776, -10840934797, 32243815030]]
  | 1 => Degree8.readTable [
      [-318479318445, -104804874805, 55294253593, -63614041192],
      [-119403425964, -84094191537, 21375939694, -24231021161],
      [1110320732325, -38871596111, -355399760496, 106595355557],
      [163868442517, -1113647094182, -239534227267, -369151058415]]
  | 2 => Degree8.readTable [
      [524212317718, 313118209753, -266179324787, 207326846723],
      [217545376644, 227356352430, -88436311352, 60784126165],
      [-1539651529278, -142759957593, 1585224786205, -690398547663],
      [353944814752, 2609124010664, 1093066670996, 327981114274]]
  | 3 => Degree8.readTable [
      [-133570318268, -138214591029, -43000545853, -25499821760],
      [-58419677347, -96702613251, -14310558381, -6691322272],
      [319977145142, 105551059375, -113812277640, 74241181122],
      [-203543313302, -1057464468112, -212392197552, -249087469892]]
  | 4 => Degree8.readTable [
      [4497389707, 4786601752, 21655635987, -8090476932],
      [1629916733, 3497349507, 7046460872, -2412070287],
      [-10570957157, -2582555394, -53012637044, 24513295453],
      [-735259500, 41787520085, -19540137492, 28737552641]]
  | _ => fun _ _ => 0

private def factorX3 : ℕ → Table
  | 0 => Degree8.readTable [
      [16884235917, 2339736958, 7182850513, -1815541268],
      [5836999804, 2470162254, 2238460458, -186695610],
      [-62997445350, 6744888959, -24657120570, 15926586678],
      [-22776377507, 42362220809, -9536544111, 30446937191]]
  | 1 => Degree8.readTable [
      [-303126175500, -97488473551, 53548027141, -61483545107],
      [-113461665423, -79184142844, 20552528280, -23280029042],
      [1056194772288, -43384142612, -344866709719, 104596327418],
      [160376624824, -1055629600556, -237769273178, -351641851430]]
  | 2 => Degree8.readTable [
      [499999334923, 292669508289, -250598733287, 199783377889],
      [206830331345, 214402650884, -83233230546, 58798065963],
      [-1471434608208, -120057004750, 1500803645758, -661600584936],
      [320209663271, 2473886367805, 1048086049184, 322865316632]]
  | 3 => Degree8.readTable [
      [-127611125060, -129518374941, -41287575472, -24586916811],
      [-55653666350, -91214929770, -13703546112, -6500202890],
      [306557140448, 95032445512, -108308749039, 70844989455],
      [-190044060870, -1000787320887, -205359789150, -241621122134]]
  | 4 => Degree8.readTable [
      [4217243621, 4515325669, 20475484329, -7761764448],
      [1535824868, 3305261654, 6661729613, -2322352832],
      [-9832206062, -2395428094, -49821016141, 23385902739],
      [-478308708, 39389953045, -18195670649, 27377624399]]
  | _ => fun _ _ => 0

private def factorX4 : ℕ → Table
  | 0 => Degree8.readTable [
      [16304341312, 2151831510, 6640531659, -1726570714],
      [5635504037, 2345355940, 2069095062, -185403477],
      [-60717503600, 6788126837, -22427050191, 15179654741],
      [-21968155316, 40680971563, -8203567489, 29166177109]]
  | 1 => Degree8.readTable [
      [-293540303139, -91436684726, 53027301875, -60750596368],
      [-109634499920, -75537445573, 20162434311, -22825593332],
      [1022978247096, -49825358799, -342650476029, 105684440561],
      [161304437862, -1015798758231, -243207804744, -340483765789]]
  | 2 => Degree8.readTable [
      [485875879794, 276376559918, -238719977772, 196423608992],
      [200109010034, 204942797738, -79245015729, 58074735788],
      [-1435510929442, -97100642182, 1442264317816, -646774021956],
      [287608742240, 2381070973051, 1025159590729, 325354247536]]
  | 3 => Degree8.readTable [
      [-124294530495, -122786564425, -40520007064, -24129067874],
      [-53992786073, -87237203711, -13397611688, -6437014180],
      [300333153248, 85670052134, -104229465887, 68666738191],
      [-178954888821, -960831050216, -202843562343, -239691362208]]
  | 4 => Degree8.readTable [
      [3976920799, 4328430950, 19627677950, -7590688761],
      [1458587039, 3172643935, 6384084377, -2280755018],
      [-9178639921, -2282698883, -47458421348, 22739233279],
      [-163692629, 37614853820, -17118860711, 26562812534]]
  | _ => fun _ _ => 0

private def factorX5 : ℕ → Table
  | 0 => Degree8.readTable [
      [16075146729, 1885941222, 5860136057, -1617052127],
      [5553999824, 2227708058, 1823943114, -183591698],
      [-59746522627, 7276461486, -18963139890, 14459181454],
      [-21648457688, 39613630263, -5776547777, 28273737222]]
  | 1 => Degree8.readTable [
      [-291762731323, -84067741097, 55336843090, -63165868651],
      [-108436120668, -72458654377, 20622340248, -23345170890],
      [1019641131393, -66214164874, -361048158230, 115890053913],
      [174518852958, -993484564147, -272147443134, -337870156654]]
  | 2 => Degree8.readTable [
      [487400873162, 258312550788, -227660649883, 201277875196],
      [198708909357, 197459731532, -75460487773, 60042826428],
      [-1457397239326, -55285994085, 1409193373739, -656854964541],
      [232740180049, 2329665178274, 1044487968845, 350730919896]]
  | 3 => Degree8.readTable [
      [-125271968659, -115952249742, -41603301678, -24496897955],
      [-53900211920, -84196172046, -13643394614, -6654402909],
      [308097252084, 71813930093, -101584309556, 68043555191],
      [-165193282172, -934826291875, -211239839672, -251153768470]]
  | 4 => Degree8.readTable [
      [3664030906, 4213640376, 19023266908, -7701685744],
      [1366784820, 3094727045, 6182604348, -2333247101],
      [-8275362095, -2255242993, -45490477984, 22854412014],
      [485849976, 36150243205, -15893068519, 26569615332]]
  | _ => fun _ _ => 0

private def factorX6 : ℕ → Table
  | 0 => Degree8.readTable [
      [16240251780, 1405081618, 4399790123, -1332680373],
      [5606476329, 2087779686, 1366277264, -152434486],
      [-59743709968, 8455823687, -11897942695, 13086563973],
      [-21682747326, 38647693191, -212155773, 27602250591]]
  | 1 => Degree8.readTable [
      [-300061886694, -70598614740, 62750996435, -72154841921],
      [-110279486721, -68956647895, 22527528611, -25810602037],
      [1048643031872, -105909635932, -421562007894, 143899756650],
      [209454687043, -981655509959, -357533288104, -354928534386]]
  | 2 => Degree8.readTable [
      [510577990287, 225424056137, -212599932841, 220653712213],
      [203314291894, 189266946131, -70286253456, 67108423188],
      [-1554501826873, 46476447719, 1407346096706, -698125545793],
      [117149349126, 2309806867259, 1155378360094, 449850715277]]
  | 3 => Degree8.readTable [
      [-131907512389, -103746304721, -46534516036, -26282633846],
      [-55389536041, -80918291523, -15096212453, -7424719850],
      [332918843606, 37280366039, -106895387573, 68160701637],
      [-137053693772, -916685577450, -251446112793, -297098660852]]
  | 4 => Degree8.readTable [
      [3198765268, 4026079161, 18721762801, -8344350198],
      [1231045128, 3036234845, 6086404663, -2575508018],
      [-6755364246, -1900685001, -42706096400, 23892320303],
      [1556432705, 34496768919, -13177840389, 27887314040]]
  | _ => fun _ _ => 0

private def factorX7 : ℕ → Table
  | 0 => Degree8.readTable [
      [16865955784, 1180434523, 4137338747, -1326632856],
      [5820505603, 2069148182, 1306680284, -215021811],
      [-56216277666, 8714295548, -8286157799, 12565370653],
      [-20423307622, 36941448453, 3681896170, 27955577491]]
  | 1 => Degree8.readTable [
      [-305127716151, -63392626778, 65871447383, -81036708697],
      [-111229711306, -68534602090, 23356267765, -28448184131],
      [969491898678, -131532542053, -440714846205, 138287594934],
      [199895414076, -953349352331, -418313006390, -406711793712]]
  | 2 => Degree8.readTable [
      [508721519074, 205016360972, -209834794150, 246913896371],
      [199550527197, 187878557372, -69779579671, 77119524667],
      [-1392888335830, 141196610743, 1391582955284, -669497323028],
      [103098136485, 2264088619062, 1254252362194, 629952974502]]
  | 3 => Degree8.readTable [
      [-130073362324, -93919913015, -53529294334, -30447425489],
      [-53635557693, -79615345382, -17543404709, -8993706824],
      [283149581361, -9197640706, -131984610712, 63900650547],
      [-129472001871, -897118163055, -306877176989, -361015229446]]
  | 4 => Degree8.readTable [
      [3823840377, 3490869651, 20025771019, -9348866189],
      [1429342915, 2907918810, 6565775184, -2959047870],
      [-6763670606, 148094472, -37474615846, 22783787347],
      [1309645066, 33401883826, -8826945209, 28618260803]]
  | _ => fun _ _ => 0

private def factorX8 : ℕ → Table
  | 0 => Degree8.readTable [
      [19520345763, 5602368534, 14727003986, -1815968942],
      [6757140999, 4005890563, 4593021664, 342221295],
      [-77829460322, -1274396430, -60456844437, 21355359223],
      [-28039573292, 53095309124, -31963906460, 44475327299]]
  | 1 => Degree8.readTable [
      [-353338839101, -175553352422, 32223197260, -46779336827],
      [-137409629968, -114470642463, 16665971602, -22200823556],
      [1267407603471, 177356084250, -209528595032, 37309483975],
      [69232066153, -1258026843283, -28289091583, -417409377284]]
  | 2 => Degree8.readTable [
      [579015977388, 475096666292, -350447428214, 142926923568],
      [256185020149, 296463468040, -117144806968, 33922429889],
      [-1678685489393, -659127094788, 1961217583332, -584646525344],
      [792114657006, 2924008706558, 1065185765072, 78162935484]]
  | 3 => Degree8.readTable [
      [-145293675313, -203219102815, -45883150958, -13778125729],
      [-66485957936, -126956452573, -16350609644, -2448471965],
      [351827326090, 292801301362, -102068527771, 55221231171],
      [-297897635337, -1251568251800, -168417474571, -176171830863]]
  | 4 => Degree8.readTable [
      [6239724402, 6543971595, 27305222450, -7023443800],
      [2040346147, 4574883492, 8904780960, -1737912620],
      [-18078780470, -5994858777, -77775940402, 25600023376],
      [-7628961170, 54965204846, -31996088405, 34144059091]]
  | _ => fun _ _ => 0

private def factorX : ℕ → ℕ → Table
  | 0 => factorX0
  | 1 => factorX1
  | 2 => factorX2
  | 3 => factorX3
  | 4 => factorX4
  | 5 => factorX5
  | 6 => factorX6
  | 7 => factorX7
  | 8 => factorX8
  | _ => fun _ _ _ => 0

private def factorY0 : ℕ → Table
  | 0 => Degree8.readTable [
      [129309897668, 38456895737, 26050085133, 11342803215],
      [46423590040, 27340308702, 6855306077, 9824135324],
      [-476576817629, -6762476771, -108439816788, 37688809820],
      [-127125978905, 355560356547, -89398056100, 222219414806]]
  | 1 => Degree8.readTable [
      [-564754765454, -301675671241, 291912618991, -98313525030],
      [-227836555584, -199915010743, 101580078280, -32235845894],
      [1832592282662, 211822005463, -1392356556280, 307485052259],
      [-139649059414, -2276557339267, -576711626599, -209609789103]]
  | 2 => Degree8.readTable [
      [324557881135, 337413687110, -207789218236, 71808144574],
      [144875140134, 216986348634, -66059847125, 10448939544],
      [-873346817418, -318835817665, 1261082902082, -365756266582],
      [491617479586, 2318706477292, 719811583975, -118723543260]]
  | 3 => Degree8.readTable [
      [-26791605037, -50691444093, -81409944390, 5913953883],
      [-10147121113, -33712802157, -27217989894, 113688806],
      [77584097410, 41837760825, 201025292713, -32966962392],
      [-4569973193, -380848027410, 64337223704, -109692976335]]
  | _ => fun _ _ => 0

private def factorY1 : ℕ → Table
  | 0 => Degree8.readTable [
      [121967252414, 29026578559, 14396088038, 6978113418],
      [43741974815, 25032237572, 3373551694, 4854503770],
      [-448325518145, 29226383005, -34837362930, 39686412538],
      [-121181738078, 365824241377, -5868939605, 187501920489]]
  | 1 => Degree8.readTable [
      [-554821322793, -260156237471, 235466203163, -178073806202],
      [-220149737104, -192988447653, 81419079105, -57448216322],
      [1809302054196, 57854845602, -1279249855376, 501722897740],
      [-58686296402, -2323811214413, -813697034501, -441929069687]]
  | 2 => Degree8.readTable [
      [348437913326, 300053410877, -146251996430, 146042315882],
      [152581842724, 207902330309, -47314153485, 40436630133],
      [-945034975197, -216822957236, 1056914230934, -488237517609],
      [467567972443, 2261075105787, 821523631114, 285258685505]]
  | 3 => Degree8.readTable [
      [-31701813264, -45125474192, -69698356283, 14783479180],
      [-13506184360, -31159769796, -22669958855, 4219899274],
      [82311929025, 34344543471, 162211075021, -64706838399],
      [-39911810908, -343916708601, 31241067693, -141913764537]]
  | _ => fun _ _ => 0

private def factorY2 : ℕ → Table
  | 0 => Degree8.readTable [
      [112664883049, 25657258174, 11724326932, 6845218499],
      [40350743619, 22693523009, 2658102602, 4509726971],
      [-412806896156, 30383539131, -23842269072, 34859946810],
      [-112837295142, 335908936227, 2215027212, 171997203954]]
  | 1 => Degree8.readTable [
      [-513407934421, -233013862682, 216702704402, -168788077218],
      [-202883828969, -175721931865, 74758698379, -54487235888],
      [1674705458282, 29492091238, -1183671323681, 472729159586],
      [-33475378477, -2138139414113, -772335485130, -419255053879]]
  | 2 => Degree8.readTable [
      [323269463018, 270195019522, -132098763464, 138412738874],
      [140750339575, 189530366032, -42790106218, 38741302644],
      [-880534947295, -177713667764, 966941635652, -455632791833],
      [412323369849, 2077934370493, 767746704748, 281940412038]]
  | 3 => Degree8.readTable [
      [-29206341833, -40817044318, -63767280612, 13742937288],
      [-12454407598, -28413737289, -20724422884, 3957718018],
      [75559109991, 29392166341, 146175155741, -60006886280],
      [-37039185782, -314451724591, 25597415278, -132773077002]]
  | _ => fun _ _ => 0

private def factorY3 : ℕ → Table
  | 0 => Degree8.readTable [
      [107132530841, 23749312571, 10238959693, 6752494690],
      [38338518519, 21337421097, 2261371015, 4311425997],
      [-392010281468, 30700860584, -17909448563, 32059488608],
      [-107871054611, 318178756966, 6472870044, 162869760589]]
  | 1 => Degree8.readTable [
      [-488981248710, -217436846241, 205524665431, -162867002449],
      [-192756015843, -165636834145, 70803020777, -52590163864],
      [1596363613650, 15253581330, -1126896868694, 455006286157],
      [-19644376644, -2027499024595, -746489843261, -404433444823]]
  | 2 => Degree8.readTable [
      [308565025023, 252987441397, -123778831911, 133474990333],
      [133872005910, 178788823370, -40124773024, 37576344378],
      [-843496460635, -157089236539, 913931654943, -435837871530],
      [380671207508, 1968944813031, 735207006247, 278125301345]]
  | 3 => Degree8.readTable [
      [-27760342270, -38333687321, -60277391277, 13122078127],
      [-11843913520, -26812809411, -19578702932, 3795916292],
      [71742004351, 26782232373, 137083869085, -57252561829],
      [-35318421850, -297074918857, 22563601511, -127250767383]]
  | _ => fun _ _ => 0

private def factorY4 : ℕ → Table
  | 0 => Degree8.readTable [
      [103578311276, 22121884230, 8678805090, 6870383189],
      [37027220547, 20315599129, 1826998184, 4210232112],
      [-378667619603, 31916788033, -11004802584, 29466491162],
      [-105138610171, 305911469306, 12039243153, 156553197190]]
  | 1 => Degree8.readTable [
      [-474076818593, -204853850503, 197880725615, -160508148065],
      [-186262468152, -158233183982, 68036061489, -51838218018],
      [1551094634348, -836643710, -1091581175859, 447711252220],
      [-2557351665, -1951782414355, -738060659619, -397652301940]]
  | 2 => Degree8.readTable [
      [300200847495, 239523424065, -117068109307, 131336920975],
      [129608200894, 170991206010, -37985146688, 37236117291],
      [-825866379809, -137736099222, 875950376460, -424934634843],
      [352723372528, 1893360276481, 717733124129, 281232313317]]
  | 3 => Degree8.readTable [
      [-26821014438, -36465689853, -57789498810, 12764390012],
      [-11451742062, -25664175703, -18752144391, 3711070648],
      [69338984071, 24623933019, 130282681695, -55698014008],
      [-34242747066, -284551325335, 19601867910, -124387868400]]
  | _ => fun _ _ => 0

private def factorY5 : ℕ → Table
  | 0 => Degree8.readTable [
      [102487145306, 20005026751, 5747318690, 7683026823],
      [36550456163, 19408729396, 965480894, 4306805736],
      [-374802508738, 36335979135, 3715319398, 25278185993],
      [-106173796857, 298645556748, 25355080727, 152896432251]]
  | 1 => Degree8.readTable [
      [-472774543782, -190393212661, 193760836973, -165622227231],
      [-184348853125, -152255602091, 66313231121, -53493661324],
      [1558734975934, -34371202232, -1086934721690, 462007892130],
      [36209746588, -1910484487419, -770054180256, -407648236731]]
  | 2 => Degree8.readTable [
      [301973182878, 225365945259, -109616246154, 134801325878],
      [128882696243, 164979511885, -35636531994, 38759457714],
      [-845951187636, -106176952970, 850124819576, -428685583941],
      [312491654255, 1848709207671, 728171610644, 305672564783]]
  | 3 => Degree8.readTable [
      [-26436705997, -34758028790, -56036011750, 12793218147],
      [-11301977454, -24831738319, -18138490182, 3752682242],
      [68742916412, 21896359698, 124208259924, -56047614900],
      [-33795946289, -275397074289, 14290930360, -126405187821]]
  | _ => fun _ _ => 0

private def factorY6 : ℕ → Table
  | 0 => Degree8.readTable [
      [104319438728, 16160351437, -466303699, 10377243164],
      [37007716941, 18356888877, -889252597, 4885099174],
      [-379637922544, 46963064326, 37717645367, 15721633503],
      [-111982268422, 293448343374, 58952464988, 153010915491]]
  | 1 => Degree8.readTable [
      [-489316375416, -164075488274, 192928144485, -185011199929],
      [-187504345246, -145677660116, 65415513369, -59841415200],
      [1630709994180, -115924861202, -1130305090520, 508130928855],
      [123655536024, -1893826661770, -891721249655, -467871574169]]
  | 2 => Degree8.readTable [
      [317082409917, 199928985403, -97494541949, 148521214589],
      [131719539859, 158511920330, -31845449981, 43991807748],
      [-916736497576, -28499209625, 838944250953, -448064937481],
      [230050355121, 1826488229244, 803084017920, 395175952319]]
  | 3 => Degree8.readTable [
      [-26305287656, -31837930517, -54951625940, 13272034638],
      [-11209943652, -23997520998, -17739429431, 3967140138],
      [69083465608, 14536433105, 113868655426, -58812996130],
      [-32350532177, -266923679383, -1194457427, -138478965397]]
  | _ => fun _ _ => 0

private def factorY7 : ℕ → Table
  | 0 => Degree8.readTable [
      [107046325105, 14259291531, -2269466674, 12196709016],
      [37823273012, 18235711166, -1346455090, 5201647153],
      [-354469208427, 51896037913, 52229479469, 15312340413],
      [-105866396676, 282856549606, 82275625091, 162538446473]]
  | 1 => Degree8.readTable [
      [-490948027906, -148958043060, 196173897778, -207315555703],
      [-185927148835, -144862221543, 66556594837, -67684762269],
      [1489119530493, -180835000300, -1126931463420, 486253423002],
      [123356207001, -1849972256400, -983042850804, -598623702107]]
  | 2 => Degree8.readTable [
      [309685600680, 182364508773, -92178989487, 167802932330],
      [126675395447, 156895902175, -30325882059, 51421694778],
      [-803798061664, 57731980932, 838480435929, -425734843159],
      [212698244896, 1791953125178, 886408896667, 539870100475]]
  | 3 => Degree8.readTable [
      [-25554780000, -28781415549, -58407625753, 14027142181],
      [-10728094822, -23473191705, -19056021215, 4347371693],
      [59067994022, 171445941, 95467959454, -57621098147],
      [-30776456747, -259950224768, -23799313474, -152308132053]]
  | _ => fun _ _ => 0

private def factorY8 : ℕ → Table
  | 0 => Degree8.readTable [
      [124639899637, 47647754192, 38216654684, 4449341702],
      [45462788004, 32352440988, 10356206757, 6102466432],
      [-478139374540, -33281980589, -159355608535, 60620415176],
      [-111496826021, 387583529405, -107165782024, 223210472217]]
  | 1 => Degree8.readTable [
      [-573293847330, -365542655950, 247886629857, -118936413979],
      [-238653336925, -231975913018, 88385015495, -37728147525],
      [1874713773350, 451120477966, -1300086816595, 361209510225],
      [-338955832572, -2389009351710, -601096736172, -327680102695]]
  | 2 => Degree8.readTable [
      [358166331177, 398937754732, -183053417453, 91263996186],
      [166177111153, 246257691279, -58286473220, 18467723562],
      [-941990124070, -577852988089, 1221845161135, -395340535239],
      [726294053914, 2374446437425, 776135147950, 62454428893]]
  | 3 => Degree8.readTable [
      [-35181478992, -58441619164, -82957362653, 13754717927],
      [-14500530807, -37410424136, -27307138428, 2968355371],
      [98982112853, 74299590007, 227989228754, -65703289911],
      [-31358173621, -390625155756, 72134881222, -137018663944]]
  | _ => fun _ _ => 0

private def factorY : ℕ → ℕ → Table
  | 0 => factorY0
  | 1 => factorY1
  | 2 => factorY2
  | 3 => factorY3
  | 4 => factorY4
  | 5 => factorY5
  | 6 => factorY6
  | 7 => factorY7
  | 8 => factorY8
  | _ => fun _ _ _ => 0

private def splitControl0 : ℕ → Table
  | 0 => Degree8.readTable [
      [6465402072360, 2260327028820],
      [2260327028820, 846175707300]]
  | 1 => Degree8.readTable [
      [5842305912975, 2054876018965],
      [2054876018965, 782227229805]]
  | 2 => Degree8.readTable [
      [5920153958790, 2094507820310],
      [2094507820310, 804422167590]]
  | 3 => Degree8.readTable [
      [5256337306285, 1884701285175],
      [1884701285175, 742345764095]]
  | 4 => Degree8.readTable [
      [6623866527140, 2354106654552],
      [2354106654552, 907579122728]]
  | 5 => Degree8.readTable [
      [4894095042315, 1766792025945],
      [1766792025945, 708191770065]]
  | 6 => Degree8.readTable [
      [7099112501890, 2479890704410],
      [2479890704410, 935638217770]]
  | 7 => Degree8.readTable [
      [5897446739625, 2054276383355],
      [2054276383355, 781304444515]]
  | 8 => Degree8.readTable [
      [9601553744160, 3261608071260],
      [3261608071260, 1170028898220]]
  | _ => fun _ _ => 0

private def splitControl1 : ℕ → Table
  | 0 => Degree8.readTable [
      [5412364292440, 1892005595200],
      [1892005595200, 708410818500]]
  | 1 => Degree8.readTable [
      [4884138179935, 1717736326530],
      [1717736326530, 654078318320]]
  | 2 => Degree8.readTable [
      [4961786010350, 1755072053020],
      [1755072053020, 674029579260]]
  | 3 => Degree8.readTable [
      [4366428948565, 1566114293950],
      [1566114293950, 617573952360]]
  | 4 => Degree8.readTable [
      [5590545390564, 1985631955992],
      [1985631955992, 764779967668]]
  | 5 => Degree8.readTable [
      [4033170584555, 1457373266650],
      [1457373266650, 585613180000]]
  | 6 => Degree8.readTable [
      [5992209073850, 2092306206900],
      [2092306206900, 788770158060]]
  | 7 => Degree8.readTable [
      [4899641352865, 1707080342870],
      [1707080342870, 649922311640]]
  | 8 => Degree8.readTable [
      [8085860404720, 2746536529520],
      [2746536529520, 985036864420]]
  | _ => fun _ _ => 0

private def splitControl2 : ℕ → Table
  | 0 => Degree8.readTable [
      [4836192523680, 1690504089120],
      [1690504089120, 633063602360]]
  | 1 => Degree8.readTable [
      [4361094113040, 1533718625530],
      [1533718625530, 584142190380]]
  | 2 => Degree8.readTable [
      [4437537188360, 1569440440420],
      [1569440440420, 602752724200]]
  | 3 => Degree8.readTable [
      [3883249830360, 1393096691230],
      [1393096691230, 549778898940]]
  | 4 => Degree8.readTable [
      [5021591689680, 1782896911080],
      [1782896911080, 686322060408]]
  | 5 => Degree8.readTable [
      [3568908211520, 1290383410050],
      [1290383410050, 519355902060]]
  | 6 => Degree8.readTable [
      [5381445871480, 1878572608940],
      [1878572608940, 707894360040]]
  | 7 => Degree8.readTable [
      [4358565456840, 1518749546790],
      [1518749546790, 578608673020]]
  | 8 => Degree8.readTable [
      [7247306577280, 2461605669040],
      [2461605669040, 882790674360]]
  | _ => fun _ _ => 0

private def splitControl3 : ℕ → Table
  | 0 => Degree8.readTable [
      [4445568842680, 1553859938260],
      [1553859938260, 582065806980]]
  | 1 => Degree8.readTable [
      [4005645429205, 1408641962175],
      [1408641962175, 536715819850]]
  | 2 => Degree8.readTable [
      [4085588757410, 1444725163330],
      [1444725163330, 554907983960]]
  | 3 => Degree8.readTable [
      [3545669555295, 1272388622445],
      [1272388622445, 502761712430]]
  | 4 => Degree8.readTable [
      [4652620625484, 1651065793872],
      [1651065793872, 635119050060]]
  | 5 => Degree8.readTable [
      [3234747799465, 1170590681595],
      [1170590681595, 472311774770]]
  | 6 => Degree8.readTable [
      [4982613110710, 1738776287870],
      [1738776287870, 654881502560]]
  | 7 => Degree8.readTable [
      [3982644800435, 1387968426985],
      [1387968426985, 529310751830]]
  | 8 => Degree8.readTable [
      [6683831155680, 2270107125580],
      [2270107125580, 814135314580]]
  | _ => fun _ _ => 0

private def splitControl4 : ℕ → Table
  | 0 => Degree8.readTable [
      [4184938363620, 1462553689940],
      [1462553689940, 548395002820]]
  | 1 => Degree8.readTable [
      [3764917478420, 1323844370695],
      [1323844370695, 505017476110]]
  | 2 => Degree8.readTable [
      [3864093051420, 1365856922530],
      [1365856922530, 524845167000]]
  | 3 => Degree8.readTable [
      [3281243770300, 1178513795285],
      [1178513795285, 467298186610]]
  | 4 => Degree8.readTable [
      [4471902654900, 1584995923536],
      [1584995923536, 608720395436]]
  | 5 => Degree8.readTable [
      [2934668683460, 1064559200195],
      [1064559200195, 432533011030]]
  | 6 => Degree8.readTable [
      [4778283101100, 1666164021470],
      [1666164021470, 626866385280]]
  | 7 => Degree8.readTable [
      [3692569188140, 1287353876305],
      [1287353876305, 492321128250]]
  | 8 => Degree8.readTable [
      [6333341487620, 2150837882060],
      [2150837882060, 771611047060]]
  | _ => fun _ _ => 0

private def splitControl5 : ℕ → Table
  | 0 => Degree8.readTable [
      [4015973112620, 1402779947800],
      [1402779947800, 527552909520]]
  | 1 => Degree8.readTable [
      [3590232049985, 1261914181990],
      [1261914181990, 483253325555]]
  | 2 => Degree8.readTable [
      [3755270350870, 1325652452780],
      [1325652452780, 510110387990]]
  | 3 => Degree8.readTable [
      [2978474042955, 1072804199770],
      [1072804199770, 430315288585]]
  | 4 => Degree8.readTable [
      [4555465494912, 1608664398816],
      [1608664398816, 614936908956]]
  | 5 => Degree8.readTable [
      [2483642679125, 909032374190],
      [909032374190, 378680928415]]
  | 6 => Degree8.readTable [
      [4851306827370, 1687379963700],
      [1687379963700, 632709475810]]
  | 7 => Degree8.readTable [
      [3357201268575, 1172186549730],
      [1172186549730, 452744309045]]
  | 8 => Degree8.readTable [
      [6252049933780, 2122415561000],
      [2122415561000, 761778603880]]
  | _ => fun _ _ => 0

private def splitControl6 : ℕ → Table
  | 0 => Degree8.readTable [
      [4266253835340, 1488232452840],
      [1488232452840, 558800303880]]
  | 1 => Degree8.readTable [
      [3734561912760, 1311061077620],
      [1311061077620, 501985253735]]
  | 2 => Degree8.readTable [
      [3988151343100, 1404435112720],
      [1404435112720, 538686290270]]
  | 3 => Degree8.readTable [
      [2904818971960, 1049368623420],
      [1049368623420, 424734763725]]
  | 4 => Degree8.readTable [
      [5097383278988, 1790612027512],
      [1790612027512, 677827096980]]
  | 5 => Degree8.readTable [
      [2176231544600, 808127018820],
      [808127018820, 347362498195]]
  | 6 => Degree8.readTable [
      [5491826527740, 1902600633120],
      [1902600633120, 706841994410]]
  | 7 => Degree8.readTable [
      [3262908703320, 1142902691980],
      [1142902691980, 445582757305]]
  | 8 => Degree8.readTable [
      [7213384221260, 2446712767240],
      [2446712767240, 873115334560]]
  | _ => fun _ _ => 0

private def splitControl7 : ℕ → Table
  | 0 => Degree8.readTable [
      [8856593501000, 3099098646420],
      [3099098646420, 1160881079540]]
  | 1 => Degree8.readTable [
      [8125443508000, 2859991281210],
      [2859991281210, 1088215751840]]
  | 2 => Degree8.readTable [
      [8062293723960, 2858008601360],
      [2858008601360, 1100301279820]]
  | 3 => Degree8.readTable [
      [7701783260240, 2754907335830],
      [2754907335830, 1077469102600]]
  | 4 => Degree8.readTable [
      [8475526346792, 3030430736716],
      [3030430736716, 1181275684324]]
  | 5 => Degree8.readTable [
      [7628755984000, 2734468383410],
      [2734468383410, 1078025145840]]
  | 6 => Degree8.readTable [
      [9026276747800, 3167109255240],
      [3167109255240, 1206927892540]]
  | 7 => Degree8.readTable [
      [8643633318320, 3004630676110],
      [3004630676110, 1135201798360]]
  | 8 => Degree8.readTable [
      [12273277249800, 4172311666180],
      [4172311666180, 1503726498260]]
  | _ => fun _ _ => 0

private def splitControl : ℕ → ℕ → Table
  | 0 => splitControl0
  | 1 => splitControl1
  | 2 => splitControl2
  | 3 => splitControl3
  | 4 => splitControl4
  | 5 => splitControl5
  | 6 => splitControl6
  | 7 => splitControl7
  | _ => fun _ _ _ => 0

private def dControl : ℕ → Table
  | 0 => Degree8.readTable [
      [154217621399238720388800000000000, 53925890825867075431920000000000],
      [53925890825867075431920000000000, 20099534048055410686920000000000]]
  | 1 => Degree8.readTable [
      [138728991085587197064000000000000, 49002751422851290936200000000000],
      [49002751422851290936200000000000, 18608474476728122130270000000000]]
  | 2 => Degree8.readTable [
      [144760165092112717584000000000000, 50345303048025290841600000000000],
      [50345303048025290841600000000000, 19048954839733692914580000000000]]
  | 3 => Degree8.readTable [
      [118042103846546511033600000000000, 44481811685710317750360000000000],
      [44481811685710317750360000000000, 17923005379313994923370000000000]]
  | 4 => Degree8.readTable [
      [167422545897543785505600000000000, 56678541833665183677840000000000],
      [56678541833665183677840000000000, 21069393854345129850336000000000]]
  | 5 => Degree8.readTable [
      [110652809747083084209600000000000, 42160835491002874140840000000000],
      [42160835491002874140840000000000, 17422782592457328532470000000000]]
  | 6 => Degree8.readTable [
      [171042367791112184736000000000000, 58869460448184061936800000000000],
      [58869460448184061936800000000000, 21816910144873404804780000000000]]
  | 7 => Degree8.readTable [
      [141259768154675994096000000000000, 49404061790062093409400000000000],
      [49404061790062093409400000000000, 18781766782382473139970000000000]]
  | 8 => Degree8.readTable [
      [226999580093018687908800000000000, 77144046848477115378480000000000],
      [77144046848477115378480000000000, 27604061484101359036920000000000]]
  | _ => fun _ _ => 0

private def tControl : ℕ → Table
  | 0 => Degree8.readTable [
      [4542505920995441256144000000000000, 2253702929832777632882400000000000],
      [2253702929832777632882400000000000, 3030226707865313763911160000000000]]
  | 1 => Degree8.readTable [
      [4940493179524638055097400000000000, 2390955130438799136899400000000000],
      [2390955130438799136899400000000000, 2935074148755554682535680000000000]]
  | 2 => Degree8.readTable [
      [5121805698610771280799600000000000, 2481958083469558805722800000000000],
      [2481958083469558805722800000000000, 2845010263266910289652120000000000]]
  | 3 => Degree8.readTable [
      [5204581671868490012812200000000000, 2528622291370218384147480000000000],
      [2528622291370218384147480000000000, 2762932850762512455250560000000000]]
  | 4 => Degree8.readTable [
      [5113046246605488870311520000000000, 2492549906047212917059200000000000],
      [2492549906047212917059200000000000, 2682343518474245075971704000000000]]
  | 5 => Degree8.readTable [
      [5025117230330938603320600000000000, 2403376189028305773921000000000000],
      [2403376189028305773921000000000000, 2613486219567473987979840000000000]]
  | 6 => Degree8.readTable [
      [4666704571658943707403600000000000, 2185706775348070422699600000000000],
      [2185706775348070422699600000000000, 2540648975015329058810520000000000]]
  | 7 => Degree8.readTable [
      [4135518474367638708491400000000000, 1876358649532575678838200000000000],
      [1876358649532575678838200000000000, 2478240206989744574422080000000000]]
  | 8 => Degree8.readTable [
      [3036760738304228344180800000000000, 1387285709776794555063840000000000],
      [1387285709776794555063840000000000, 2405674733549136031536120000000000]]
  | _ => fun _ _ => 0

private def edge (e k : ℕ) : Table := fun i j =>
  let z := denom / 10 ^ 12
  if i < 2 ∧ j < 2 then
    if e = 0 then blockDen * dCoeff k i j else z * splitDiag (e - 1) k i j
  else
    coefficients k (2 * e + i) (2 * e + j) -
      (if 2 ≤ i ∧ 2 ≤ j then z * splitDiag e k (i - 2) (j - 2) else 0)

private def controls (e k : ℕ) : Table := fun i j =>
  let z := denom / (140 * 10 ^ 12)
  let x := i % 2
  let y := j % 2
  if i < 2 ∧ j < 2 then
    if e = 0 then blockDen * dControl k i j else z * splitControl (e - 1) k i j
  else if 2 ≤ i ∧ 2 ≤ j then
    blockNum (e + 1) * (dControl k x y + tControl k x y) - z * splitControl e k x y
  else -(blockNum (e + 1) * uCoeff x y)

private def multiplier : ℤ := denom / 10 ^ 22

private def residual (e k : ℕ) : Table := fun i j =>
  controls e k i j - (multiplier / (Nat.choose 8 k : ℤ)) *
    (gramCoeff 4 4 0 (factorX e) k i j + gramCoeff 4 3 1 (factorY e) k i j)

private def oneLeaf : BernsteinTree 8 4 :=
  .leaf fun _ i j => if i = j then 1 else 0

-- Nine interpolation nodes in each of the nine edge matrices.
set_option maxHeartbeats 8000000 in
-- Each interpolation compares two sums of nine terms for all sixteen entries.
private theorem conversion : ∀ e : Fin 9, checkConversion 8 4 (edge e) (controls e) = true := by
  decide +kernel

private lemma every_intro {n : ℕ} {p : ℕ → Bool} (h : ∀ i < n, p i = true) :
    every n p = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (every n p && p n) = true
    exact Bool.and_eq_true _ _ |>.mpr ⟨ih fun i hi => h i (by omega), h n (by omega)⟩

-- Cancel the binomial factor symbolically so the kernel need only evaluate the Grams once.
private theorem squares (e : Fin 9) :
    checkSquares 4 3 (controls e) (residual e) (factorX e) (factorY e) multiplier = true := by
  have h : ∀ k : Fin 9, (Nat.choose 8 k : ℤ) * (multiplier / (Nat.choose 8 k : ℤ)) =
      multiplier := by decide +kernel
  refine every_intro fun k hk => every_intro fun i _ => every_intro fun j _ => ?_
  apply decide_eq_true
  change (Nat.choose 8 k : ℤ) * (controls e k i j - residual e k i j) = _
  rw [residual, sub_sub_cancel, ← mul_assoc, show (Nat.choose 8 k : ℤ) *
    (multiplier / (Nat.choose 8 k : ℤ)) = multiplier from h ⟨k, hk⟩]

-- One leaf checks all nine residual controls with the identity congruence.
set_option maxHeartbeats 8000000 in
-- Computing the residual requires both Gram convolutions for all 81 controls.
private theorem remainderPD : ∀ e : Fin 9, checkBernsteinTree oneLeaf (residual e) = true := by
  decide +kernel

private noncomputable def piece (s : ℝ) (e : Fin 9) : Square 4 :=
  chebEval 8 (fun k => scaled 4 (edge e k) denom) s

private theorem piece_pd (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) (e : Fin 9) :
    (piece s e).PosDef := by
  rw [piece, chebEval_eq_bernsteinPoly _ _ denom (conversion e)]
  exact checkSquares_posDef (q := denom) (by decide +kernel) (by decide +kernel)
    (squares e) oneLeaf (remainderPD e) s hs

/-- Edge `e` uses scalar coordinates `2e` through `2e+3`. -/
private def inside (e : Fin 9) (i : Fin 20) : Bool :=
  decide (2 * e.val ≤ i.val ∧ i.val < 2 * e.val + 4)

private def slot (e : Fin 9) (i : Fin 20) : Fin 4 :=
  ⟨(i.val - 2 * e.val) % 4, Nat.mod_lt _ (by decide)⟩

private noncomputable def pick (e : Fin 9) : Matrix (Fin 4) (Fin 20) ℝ :=
  of fun a i => if inside e i then (if slot e i = a then 1 else 0) else 0

private theorem embed_apply (e : Fin 9) (A : Square 4) (i j : Fin 20) :
    ((pick e)ᴴ * A * pick e) i j =
      if inside e i && inside e j then A (slot e i) (slot e j) else 0 := by
  cases hi : inside e i <;> cases hj : inside e j <;>
    simp [Matrix.mul_apply, pick, hi, hj]

-- Compare the 400 entries at each of the nine Chebyshev indices before taking real casts.
set_option maxHeartbeats 4000000 in
-- Each comparison sums the contributions from all nine edge embeddings.
private theorem assembly : ∀ k : Fin 9, ∀ i j : Fin 20,
    coefficients k i j = ∑ e : Fin 9, if inside e i && inside e j then
      edge e k (slot e i) (slot e j) else 0 := by
  decide +kernel

private theorem decomposition (s : ℝ) :
    row13SignedChain s = ∑ e, (pick e)ᴴ * piece s e * pick e := by
  rw [chain_eq]
  ext i j
  simp only [Matrix.sum_apply, embed_apply, piece, chebEval, Matrix.smul_apply,
    smul_eq_mul, scaled, of_apply, assembly, Int.cast_sum, Finset.sum_div, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split <;> simp_all only [Int.cast_zero, zero_div, mul_zero, sum_const_zero]

private theorem pick_apply (e : Fin 9) (x : Fin 20 → ℝ) (a : Fin 4) :
    (pick e *ᵥ x) a = x ⟨2 * e.val + a.val, by omega⟩ := by
  let i : Fin 20 := ⟨2 * e.val + a.val, by omega⟩
  rw [mulVec, dotProduct, sum_eq_single i]
  · have hi : inside e i = true := decide_eq_true (by dsimp [i]; omega)
    have hslot : slot e i = a := Fin.ext (by
      change (2 * e.val + a.val - 2 * e.val) % 4 = a.val
      omega)
    simp only [pick, of_apply, hi, hslot, ↓reduceIte, one_mul, i]
  · intro j _ hj
    have h : inside e j = true → slot e j ≠ a := by
      intro hin he
      have h₁ := of_decide_eq_true hin
      have h₂ := congrArg Fin.val he
      simp only [slot] at h₂
      apply hj
      exact Fin.ext (by dsimp [i]; omega)
    unfold pick
    rw [of_apply]
    split
    · next hin => rw [ite_eq_right (h hin), zero_mul]
    · rw [zero_mul]
  · simp

private theorem cover (x : Fin 20 → ℝ) (hx : x ≠ 0) : ∃ e, pick e *ᵥ x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  let e : Fin 9 := ⟨min (i.val / 2) 8, by omega⟩
  let a : Fin 4 := ⟨i.val - 2 * e.val, by dsimp [e]; omega⟩
  refine ⟨e, fun h => hi ?_⟩
  have h' := congrFun h a
  rw [pick_apply, show (⟨2 * e.val + a.val, by omega⟩ : Fin 20) = i by
    apply Fin.ext; dsimp [a, e]; omega] at h'
  exact h'

end SignedChain

open SignedChain in
theorem row13_signedChain_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (row13SignedChain s).PosDef := by
  rw [decomposition]
  apply PosDef.of_dotProduct_mulVec_pos
  · exact (posSemidef_sum univ fun e _ =>
      (piece_pd s hs e).posSemidef.conjTranspose_mul_mul_same (pick e)).isHermitian
  intro x hx
  rw [sum_mulVec, dotProduct_sum]
  have he (e : Fin 9) : star x ⬝ᵥ ((pick e)ᴴ * piece s e * pick e) *ᵥ x =
      star (pick e *ᵥ x) ⬝ᵥ piece s e *ᵥ (pick e *ᵥ x) := by
    simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  simp_rw [he]
  obtain ⟨e, he⟩ := cover x hx
  exact sum_pos' (fun i _ => (piece_pd s hs i).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨e, mem_univ _, (piece_pd s hs e).dotProduct_mulVec_pos he⟩

/-- Both tests in the signed certificate, including the separate test on `T`. -/
theorem row13_check_signed (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (row13T s).PosDef ∧ (row13SignedChain s).PosDef :=
  ⟨row13_T_posDef s hs, row13_signedChain_posDef s hs⟩

/-- Separate block zero from the nine remaining blocks in their original order. -/
@[expose] noncomputable def row13SignedBlocks (s : ℝ) :
    Matrix (Fin 2 ⊕ Fin 18) (Fin 2 ⊕ Fin 18) ℝ :=
  (row13SignedChain s).submatrix finSumFinEquiv finSumFinEquiv

theorem row13_signedBlocks_top (s : ℝ) :
    (row13SignedBlocks s).toBlocks₁₁ = row13DEval s := by
  have hw : (lobattoBlocks 10).1[0]! = 1 := by decide +kernel
  ext i j
  have hi : i.val / 2 = 0 := Nat.div_eq_of_lt i.isLt
  have hj : j.val / 2 = 0 := Nat.div_eq_of_lt j.isLt
  simp only [row13SignedBlocks, toBlocks₁₁, submatrix_apply, of_apply, row13SignedChain,
    finSumFinEquiv_apply_left, Fin.val_castAdd, hi, hj, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt, Fin.eta, ↓reduceIte, hw, Rat.cast_one, one_mul, add_sub_cancel_right]

private theorem schur_pd (A : Square 2) (B : Matrix (Fin 2) (Fin 18) ℝ) (D : Square 18)
    (h : (fromBlocks A B Bᴴ D).PosDef) : (A - B * D⁻¹ * Bᴴ).PosDef := by
  have hd : D.PosDef := h.submatrix Sum.inr_injective
  let _ := hd.isUnit.invertible
  apply PosDef.of_dotProduct_mulVec_pos
    ((IsHermitian.fromBlocks₂₂ A B hd.isHermitian).mp h.isHermitian)
  intro x hx
  let y := -((D⁻¹ * Bᴴ) *ᵥ x)
  have hxy : (x ⊕ᵥ y) ≠ 0 := fun he => hx (funext fun i => congrFun he (Sum.inl i))
  have hp := h.dotProduct_mulVec_pos hxy
  rw [dotProduct_mulVec, schur_complement_eq₂₂ A B _ _ hd.isHermitian] at hp
  simpa only [y, add_neg_cancel, star_zero, zero_vecMul, zero_dotProduct, zero_add,
    dotProduct_mulVec] using hp

/-- Strict Lobatto lower bound on `d(s)` after eliminating blocks 1 through 9. -/
theorem row13_signedChain_schur_posDef (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    let B := (row13SignedBlocks s).toBlocks₁₂
    let D := (row13SignedBlocks s).toBlocks₂₂
    (row13DEval s - B * D⁻¹ * Bᴴ).PosDef := by
  have h : (row13SignedBlocks s).PosDef :=
    (row13_signedChain_posDef s hs).submatrix finSumFinEquiv.injective
  rw [← fromBlocks_toBlocks (row13SignedBlocks s)] at h
  have hb := (isHermitian_fromBlocks_iff.mp h.isHermitian).2.1
  rw [← hb, row13_signedBlocks_top] at h
  exact schur_pd _ _ _ h

end Paley.Higher
