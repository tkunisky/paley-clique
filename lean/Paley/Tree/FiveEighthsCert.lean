/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.BernsteinPositivity
public import Paley.Tree.TwoCopiesMatrix
public import Paley.Quartet.FreeModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two-copy certificate at five eighths

The data are rational perturbations of the witness in the verification certificate
Both outer tests use the same degree-nine polynomial and a slack of one millionth.
The coefficients and scalar parameters use denominator 100000. The rounded β and
both off-diagonal entries of P were decreased to keep the tests strict at depth four.

The final contradiction takes the face moments, exterior mean bound and two-column
energy inequality as hypotheses. The arithmetic transfer to those hypotheses is separate.
-/

public section

namespace Paley.Tree

open Matrix Finset

noncomputable section

/-- The compression matrix from the outer parameters of the verification certificate -/
@[expose] def fiveCertM : Matrix (Fin 2) (Fin 2) ℝ :=
  let m₀ : ℝ := 807841367609 / 200000000000
  let m₁ : ℝ := 25661391941 / 500000000000
  let m₂ : ℝ := 638697983 / 50000000000
  let γ : ℝ := 6939214913 / 500000000000
  let η : ℝ := 92075206593 / 1000000000000
  let r := 1 + η ^ 2 * m₀
  let b := (m₁ - γ / 2 * m₀) * r / η
  !![m₀ * r, b; b, (m₂ - γ * m₁ + γ ^ 2 / 4 * m₀) * r / η ^ 2]

/-- Positive-edge precision rounded down in the positive definite order. -/
@[expose] def fiveCertRplus : Matrix (Fin 2) (Fin 2) ℝ :=
  !![24202 / 100000, -4235 / 100000; -4235 / 100000, 67622 / 100000]

/-- Rounded upper edge. -/
@[expose] def fiveCertZ : ℝ := 35893 / 100000

/-- Rounded coefficient of the linear term. -/
@[expose] def fiveCertLam : ℝ := 1413 / 100000

/-- Positive-edge weight. -/
@[expose] def fiveCertP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 28116 / 100000; 28116 / 100000, 7907 / 100000]

/-- Negative-edge weight. -/
@[expose] def fiveCertN : Matrix (Fin 2) (Fin 2) ℝ :=
  !![354 / 100000, 1629 / 100000; 1629 / 100000, 7497 / 100000]

/-- Scalar parameters in the order α, p₀, a, β, x, y, h. -/
@[expose] def fiveCertPars : Fin 7 → ℝ :=
  ![61248 / 100000, 38 / 100000, 97793 / 100000, 7720 / 100000,
    25969 / 100000, 21725 / 100000, 26986 / 100000]

/-- Common strict margin of the mean and two pointwise inequalities. -/
@[expose] def fiveCertSlack : ℝ := 1 / 1000000

theorem fiveCertSlack_pos : 0 < fiveCertSlack := by norm_num [fiveCertSlack]

/-- Combined precision. -/
@[expose] def fiveCertR := twoCopiesR fiveCertRplus fiveCertP fiveCertN

/-- Combined tree energy. -/
@[expose] def fiveCertH := twoCopiesH fiveCertZ fiveCertLam fiveCertP fiveCertN

/-- Integer numerators of the Chebyshev coefficients. -/
@[expose] def fiveCertNumerators : Fin 10 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![30101, 16565, -2759, -327;
       16565, 23045, -1339, -569;
       -2759, -1339, 71552, 28768;
       -327, -569, 28768, 48063],
    !![35522, 24672, 5304, 4193;
       24672, 3210, 2749, 1775;
       5304, 2749, 16484, 508;
       4193, 1775, 508, 363],
    !![10984, 15625, 2933, 1712;
       15625, 24188, -336, -498;
       2933, -336, 3890, 1126;
       1712, -498, 1126, 800],
    !![1103, 350, 1208, 519;
       350, -154, 1628, 949;
       1208, 1628, 904, 360;
       519, 949, 360, 228],
    !![1978, 3206, -668, -622;
       3206, 5710, -1602, -1336;
       -668, -1602, 723, 456;
       -622, -1336, 456, 312],
    !![98, 124, 127, 69;
       124, 122, 101, 58;
       127, 101, 18, -9;
       69, 58, -9, -15],
    !![626, 1263, -355, -285;
       1263, 2572, -743, -574;
       -355, -743, 258, 190;
       -285, -574, 190, 141],
    !![-13, -17, 14, -4;
       -17, -27, 17, 2;
       14, 17, 8, 2;
       -4, 2, 2, -1],
    !![197, 437, -116, -101;
       437, 891, -267, -207;
       -116, -267, 83, 62;
       -101, -207, 62, 46],
    !![-13, -14, 6, 2;
       -14, -10, 11, 2;
       6, 11, 4, 1;
       2, 2, 1, -1]]

/-- The ten Chebyshev coefficient matrices. -/
@[expose] def fiveCertC (k : Fin 10) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 100000 : ℝ) • (fiveCertNumerators k).map (↑)

/-- Polynomial in the common upper left block of the two tests. -/
@[expose] def fiveCertQ (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  chebMatrix 9 (fun k => fiveCertC (Fin.ofNat 10 k)) t

private theorem pair_pos {a b d : ℝ} (ha : 0 < a) (hd : 0 < a * d - b ^ 2) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro v hv
  have hp : 0 < (a * v 0 + b * v 1) ^ 2 + (a * d - b ^ 2) * v 1 ^ 2 := by
    by_cases h : v 1 = 0
    · have h₀ : v 0 ≠ 0 := by
        intro hz
        apply hv
        ext i
        fin_cases i
        · exact hz
        · exact h
      simpa [h] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' h₀)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero h))
  apply pos_of_mul_pos_right _ ha.le
  simp [star_trivial, mulVec, dotProduct, Fin.sum_univ_two]
  linarith only [hp]

/-- The comparison uses the exact inverse of the source compression. -/
theorem fiveCertRplus_lt_exact : (fiveCertM⁻¹ - fiveCertRplus).PosDef := by
  let a := fiveCertM 0 0
  let b := fiveCertM 0 1
  let d := fiveCertM 1 1
  let Δ := a * d - b ^ 2
  have hi : fiveCertM⁻¹ = !![d / Δ, -b / Δ; -b / Δ, a / Δ] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Δ, a, b, d, fiveCertM]
  rw [hi]
  have he : !![d / Δ, -b / Δ; -b / Δ, a / Δ] - fiveCertRplus =
      (!![d / Δ - 24202 / 100000, -b / Δ - -4235 / 100000;
         -b / Δ - -4235 / 100000, a / Δ - 67622 / 100000] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  apply pair_pos <;> norm_num [Δ, a, b, d, fiveCertM]

theorem fiveCert_weights_posDef : fiveCertP.PosDef ∧ fiveCertN.PosDef := by
  unfold fiveCertP fiveCertN
  constructor <;> apply pair_pos <;> norm_num

theorem fiveCert_pars_valid :
    let α := fiveCertPars 0
    let p₀ := fiveCertPars 1
    let β := fiveCertPars 3
    0 < p₀ ∧ 0 < β ∧ ((38 / 100 : ℝ) * β / 2) ^ 2 < p₀ * (α - 3 * (5 / 8) * β / 4) := by
  norm_num [fiveCertPars]

private def rNum : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2463219850, 878427657, -423500000, -119071260;
     878427657, 1102438139, -119071260, -33486145;
     -423500000, -119071260, 6962057780, 2820944682;
     -119071260, -33486145, 2820944682, 4767268444]

private def hNum : Matrix (Fin 4) (Fin 4) ℤ :=
  !![12249400000, 3749935176, -141300000, -39727908;
     3749935176, 2462361902, -39727908, -11172591;
     -141300000, -39727908, -19929200000, -5297400000;
     -39727908, -11172591, -5297400000, -82000000]

private def meanNum : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2309850, 3177657, -950000, -771260;
     3177657, 7328139, -1971260, -1486145;
     -950000, -1971260, 1347780, 444682;
     -771260, -1486145, 444682, 958444]

private theorem r_entry (i j : Fin 4) : fiveCertR i j = (rNum i j : ℝ) / 10000000000 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [fiveCertR, twoCopiesR, twoCopiesTensor, twoCopiesBlock, twoCopiesRminus,
      fiveCertRplus, fiveCertP, fiveCertN, rNum]

private theorem h_entry (i j : Fin 4) : fiveCertH i j = (hNum i j : ℝ) / 20000000000 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [fiveCertH, twoCopiesH, twoCopiesBlock, fiveCertZ, fiveCertLam,
      fiveCertP, fiveCertN, hNum]

theorem fiveCert_mean_posDef :
    (fiveCertR - fiveCertC 0 + (1 / 2 : ℝ) • fiveCertC 2 - fiveCertSlack • 1).PosDef := by
  have hs : ∀ i j, meanNum j i = meanNum i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  refine checkPD_scaled_posDef (IsSymm.ext hs) (by decide +kernel)
    (q := 10000000000) (by norm_num) ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [r_entry, rNum, meanNum, fiveCertC, fiveCertNumerators, Matrix.one_apply,
      fiveCertSlack]

section Semicircle

open Quartet intervalIntegral

-- Twice the mixed moment of t^j T_k(t/2), with the recurrence in the second index.
private def mixed (j : ℕ) : ℕ → ℤ
  | 0 => if j % 2 = 0 then 2 * (catalan (j / 2) : ℤ) else 0
  | 1 => if (j + 1) % 2 = 0 then (catalan ((j + 1) / 2) : ℤ) else 0
  | k + 2 => mixed (j + 1) (k + 1) - mixed j k

private theorem cont_cheb (k : ℕ) : Continuous (chebHalf k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      rw [show chebHalf 0 = fun _ => 1 from funext fun _ => by rw [chebHalf]]
      exact continuous_const
    | 1 =>
      rw [show chebHalf 1 = fun t => t / 2 from funext fun _ => by rw [chebHalf]]
      exact continuous_id.div_const 2
    | k + 2 =>
      rw [show chebHalf (k + 2) = fun t => t * chebHalf (k + 1) t - chebHalf k t
        from funext fun _ => by rw [chebHalf]]
      exact (continuous_id.mul (ih _ (by omega))).sub (ih _ (by omega))

private theorem mixed_eq (j k : ℕ) :
    (∫ t in (-2 : ℝ)..2, t ^ j * chebHalf k t * semicircleDensity t) =
      (mixed j k : ℝ) / 2 := by
  have hm (n : ℕ) : (∫ t in (-2 : ℝ)..2, t ^ n * semicircleDensity t) =
      if n % 2 = 0 then (catalan (n / 2) : ℝ) else 0 := by
    split
    · have he := integral_semicircle_pow_even (n / 2)
      rwa [show 2 * (n / 2) = n by omega] at he
    · rw [show n = 2 * (n / 2) + 1 by omega]
      exact integral_semicircle_pow_odd _
  induction k using Nat.strong_induction_on generalizing j with
  | ind k ih =>
    match k with
    | 0 =>
      simp only [chebHalf, mul_one, hm, mixed, apply_ite Int.cast, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, Int.cast_zero]
      split <;> ring
    | 1 =>
      have he (t : ℝ) : t ^ j * chebHalf 1 t * semicircleDensity t =
          1 / 2 * (t ^ (j + 1) * semicircleDensity t) := by rw [chebHalf, pow_succ]; ring
      simp only [he, integral_const_mul, hm, mixed, apply_ite Int.cast,
        Int.cast_natCast, Int.cast_zero]
      ring
    | k + 2 =>
      have he (t : ℝ) : t ^ j * chebHalf (k + 2) t * semicircleDensity t =
          t ^ (j + 1) * chebHalf (k + 1) t * semicircleDensity t -
          t ^ j * chebHalf k t * semicircleDensity t := by rw [chebHalf, pow_succ]; ring
      simp_rw [he]
      rw [integral_sub, ih (k + 1) (by omega), ih k (by omega), mixed, Int.cast_sub, sub_div]
      all_goals
        exact Continuous.intervalIntegrable
          (((continuous_pow _).mul (cont_cheb _)).mul continuous_semicircleDensity) _ _

/-- The semicircle law retains just the constant and second Chebyshev coefficients. -/
theorem fiveCert_semicircle_mean_eq {n : ℕ} (B : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of fun i j => ∫ t in (-2 : ℝ)..2, chebMatrix 9 B t i j * semicircleDensity t) =
      B 0 - (1 / 2 : ℝ) • B 2 := by
  ext i j
  simp only [Matrix.of_apply, chebMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Finset.sum_mul]
  have he (k : ℕ) : (∫ t in (-2 : ℝ)..2, chebHalf k t * B k i j * semicircleDensity t) =
      B k i j * ((mixed 0 k : ℝ) / 2) := by
    simp_rw [mul_comm (chebHalf k _) (B k i j), mul_assoc, integral_const_mul]
    simpa only [pow_zero, one_mul] using congrArg (B k i j * ·) (mixed_eq 0 k)
  rw [integral_finsetSum]
  · have hh : ∀ k : Fin 10, mixed 0 k = if k.val = 0 then 2 else if k.val = 2 then -1 else 0 := by
      decide +kernel
    simp_rw [he]
    trans ∑ k ∈ range 10, B k i j *
      (((if k = 0 then 2 else if k = 2 then -1 else 0 : ℤ) : ℝ) / 2)
    · exact sum_congr rfl fun k hk => congrArg (fun m : ℤ => B k i j * ((m : ℝ) / 2))
        (hh ⟨k, mem_range.mp hk⟩)
    norm_num [sum_range_succ]
    ring
  · intro k _
    exact Continuous.intervalIntegrable
      (((cont_cheb k).mul continuous_const).mul continuous_semicircleDensity) _ _

end Semicircle

/-- Rounding the edge and the linear coefficient together increases the upper
bound for every contraction. Here u is the squared norm and v the quadratic form. -/
theorem fiveCert_edge_domination {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ u) :
    let z : ℝ := 296975081854929045746730498048248675 / 827395011296225172449620647651124964
    let l : ℝ := 2922533607749785816266433105282162 / 206848752824056293112405161912781241
    z * u - l * v ≤ fiveCertZ * u - fiveCertLam * v := by
  dsimp only [fiveCertZ, fiveCertLam]
  linarith only [hu, hv]

theorem fiveCertRplus_posDef : fiveCertRplus.PosDef := by
  unfold fiveCertRplus
  apply pair_pos <;> norm_num

theorem fiveCertR_posDef : fiveCertR.PosDef := by
  have hs : ∀ i j, rNum j i = rNum i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  refine checkPD_scaled_posDef (IsSymm.ext hs) (by decide +kernel)
    (q := 10000000000) (by norm_num) ?_
  intro i j
  rw [r_entry, mul_div_cancel₀ _ (by norm_num)]

/-- The concrete mean inequality with the integral taken entrywise. -/
theorem fiveCert_integral_posDef :
    (fiveCertR - (Matrix.of fun i j => ∫ t in (-2 : ℝ)..2,
      fiveCertQ t i j * Quartet.semicircleDensity t) - fiveCertSlack • 1).PosDef := by
  unfold fiveCertQ
  have he (A B C : Matrix (Fin 4) (Fin 4) ℝ) : A - (B - C) = A - B + C := by
    rw [sub_eq_add_neg, neg_sub, sub_eq_add_neg C, sub_eq_add_neg A, add_comm C, add_assoc]
  rw [fiveCert_semicircle_mean_eq, he]
  exact fiveCert_mean_posDef

section Interpolation

-- At integer nodes the rescaled Chebyshev recurrence is integral.
private def nodeT (z : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 2 * z - 1
  | k + 2 => (4 * z - 2) * nodeT z (k + 1) - nodeT z k

private theorem cast_nodeT (z : ℤ) (k : ℕ) :
    (nodeT z k : ℝ) = chebHalf k (4 * z - 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [nodeT, chebHalf]
    | 1 => simp [nodeT, chebHalf]; ring
    | k + 2 =>
      rw [nodeT, chebHalf]
      push_cast
      rw [ih (k + 1) (by omega), ih k (by omega)]

private def nodeSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => nodeSum f k + f k

private theorem cast_nodeSum (f : ℕ → ℤ) (d : ℕ) :
    (nodeSum f d : ℝ) = ∑ k ∈ range d, (f k : ℝ) := by
  induction d with
  | zero => simp [nodeSum]
  | succ d ih => rw [nodeSum, Int.cast_add, ih, sum_range_succ]

private abbrev Mat6 := Matrix (Fin 6) (Fin 6) ℤ

private def nodeCheck (A B : ℕ → Mat6) (l : Fin 10) (i j : Fin 6) : Prop :=
  let z : ℤ := l.val
  nodeSum (fun k => nodeT z k * B k i j) 10 =
    nodeSum (fun k => z ^ k * (1 - z) ^ (9 - k) * ((9 : ℕ).choose k : ℤ) * A k i j) 10

private instance (A B : ℕ → Mat6) (l : Fin 10) (i j : Fin 6) :
    Decidable (nodeCheck A B l i j) := by unfold nodeCheck; infer_instance

private def realCoeffs (B : ℕ → Mat6) (q : ℝ) (k : ℕ) : Matrix (Fin 6) (Fin 6) ℝ :=
  q⁻¹ • (B k).map (↑)

private theorem nodes_posDef (A : Fin 10 → Mat6) (B : ℕ → Mat6) (q : ℝ) (hq : 0 < q)
    (hs : ∀ k i j, A k j i = A k i j)
    (hc : verifyBernstein 9 4 (controlFamily A) = true)
    (he : ∀ l i j, nodeCheck (controlFamily A) B l i j)
    {t : ℝ} (ht : -2 ≤ t) (hu : t ≤ 2) :
    (chebMatrix 9 (realCoeffs B q) t).PosDef := by
  have hsym (k : ℕ) (hk : k ≤ 9) : (controlFamily A k).IsSymm := by
    rw [controlFamily, dite_eq_left (Nat.lt_succ_of_le hk)]
    exact IsSymm.ext (hs _)
  refine chebMatrix_posDef_of_nodes _ _ (z := fun l => l.val) hsym hc hq ?_ ?_ ht hu
  · intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℝ) hij)
  intro l
  ext i j
  have h := he l i j
  unfold nodeCheck at h
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  simp only [cast_nodeSum, Int.cast_mul, cast_nodeT, Int.cast_pow, Int.cast_sub, Int.cast_one,
    Int.cast_natCast] at h'
  simp only [chebMatrix, realCoeffs, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    map_apply, intBernstein, bernsteinEval, bernsteinBasis, Finset.mul_sum]
  refine Eq.trans ?_ h'
  refine sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, ← mul_assoc q, mul_inv_cancel₀ hq.ne', one_mul]

end Interpolation

private def innerCross : ℕ → Matrix (Fin 4) (Fin 2) ℤ
  | 0 => !![13301689479120, -600119150400;
            927233255088, -168770170800;
            32273786361600, 14217561197280;
            13426140727440, 24027032957760]
  | 1 => !![14167281252096, 0;
            17780122305792, 0;
            -1920381281280, 0;
            -540064546560, 0]
  | _ => 0

private def innerBottom : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![33235570077444, 8723036201985;
            8723036201985, 36907475358600]
  | 1 => !![-8598976013376, -2410176882960;
            -2410176882960, 0]
  | 2 => !![-2076364071936, 0;
            0, 0]
  | _ => 0

private def outerCross : ℕ → Matrix (Fin 4) (Fin 2) ℤ
  | 0 => !![-26680500000, -7501489380;
            -7501489380, -2109627135;
            438609640140, 177719514966;
            177719514966, 300337911972]
  | _ => 0

private def outerBottom : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![450282910140, 180982914966;
            180982914966, 302920281972]
  | 1 => !![-97272000000, 0;
            0, 0]
  | _ => 0

private def flatten : Fin 4 ⊕ Fin 2 ≃ Fin 6 := finSumFinEquiv

-- q is a multiple of a million, so the slack contributes exactly q / 10⁶.
private def assemble (s : ℤ) (X : ℕ → Matrix (Fin 4) (Fin 2) ℤ)
    (Y : ℕ → Matrix (Fin 2) (Fin 2) ℤ) (k : ℕ) : Mat6 :=
  let T := (10 * s) • fiveCertNumerators (Fin.ofNat 10 k) -
    if k = 0 then s • (1 : Matrix (Fin 4) (Fin 4) ℤ) else 0
  (fromBlocks T (X k) (X k)ᵀ (Y k)).submatrix flatten.symm flatten.symm

private def innerB := assemble 80640000 innerCross innerBottom
private def outerB := assemble 630000 outerCross outerBottom

private theorem checkAll (p : Fin 10 → Fin 6 → Fin 6 → Prop)
    [∀ k i j, Decidable (p k i j)]
    (h : ((List.finRange 10).all fun k => (List.finRange 6).all fun i =>
      (List.finRange 6).all fun j => decide (p k i j)) = true) : ∀ k i j, p k i j := by
  simpa [List.all_eq_true] using h

private def evalRect {m : ℕ} (s : ℤ) (X : ℕ → Matrix (Fin m) (Fin 2) ℤ) (t : ℝ) :
    Matrix (Fin m) (Fin 2) ℝ :=
  of fun i j => ∑ k ∈ range 10, chebHalf k t * ((1000000 * (s : ℝ))⁻¹ * (X k i j : ℝ))

private theorem r_symm : fiveCertRᵀ = fiveCertR := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem assemble_eq (s : ℤ) (hs : 0 < s)
    (X : ℕ → Matrix (Fin 4) (Fin 2) ℤ) (Y : ℕ → Matrix (Fin 2) (Fin 2) ℤ)
    (t : ℝ) (J : Matrix (Fin 4) (Fin 2) ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (hx : evalRect s X t = fiveCertR * J)
    (hy : evalRect s Y t = Jᵀ * (fiveCertR - fiveCertH) * J + K - fiveCertSlack • 1) :
    (chebMatrix 9 (realCoeffs (assemble s X Y) (1000000 * s)) t).submatrix flatten flatten =
      twoCopiesOuter (fiveCertQ t) fiveCertR fiveCertH J K - fiveCertSlack • 1 := by
  have hs' : (s : ℝ) ≠ 0 := (show (0 : ℝ) < s by exact_mod_cast hs).ne'
  have hl : Jᵀ * fiveCertR = (evalRect s X t)ᵀ := by rw [hx, transpose_mul, r_symm]
  ext i j
  simp only [submatrix_apply, chebMatrix, Matrix.sum_apply, realCoeffs, Matrix.smul_apply,
    smul_eq_mul, map_apply, assemble, Equiv.symm_apply_apply, twoCopiesOuter, Matrix.sub_apply]
  cases i <;> cases j
  · rename_i i j
    simp only [fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat, mul_sub, sum_sub_distrib,
      fiveCertQ, chebMatrix, Matrix.sum_apply, fiveCertC, map_apply]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      field_simp
      ring
    · rw [sum_eq_single 0]
      · by_cases h : i = j
        · subst j
          simp [chebHalf, fiveCertSlack]
          field_simp
        · simp [h]
      · intro k _ hk
        simp [hk]
      · simp
  · simp [← hx, evalRect]
  · simp [hl, evalRect]
  · rename_i i j
    simpa [evalRect, Matrix.one_apply] using congrArg (fun M => M i j) hy

private theorem inner_cross (t : ℝ) :
    evalRect 80640000 innerCross t = fiveCertR * twoCopiesW (5 / 8) t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [evalRect, sum_range_succ, innerCross, Matrix.mul_apply, Fin.sum_univ_four,
      r_entry, rNum, twoCopiesW, chebHalf] <;> ring

private theorem outer_cross (t : ℝ) :
    evalRect 630000 outerCross t = fiveCertR * twoCopiesY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [evalRect, sum_range_succ, outerCross, Matrix.mul_apply, Fin.sum_univ_four,
      r_entry, rNum, twoCopiesY, chebHalf]

/-- Interior correction with the rounded parameters. -/
@[expose] def fiveCertK (t : ℝ) :=
  twoCopiesK (5 / 8) (fiveCertPars 0) (fiveCertPars 1) (fiveCertPars 2) (fiveCertPars 4)
    (fiveCertPars 5) (fiveCertPars 6) t

/-- Exterior correction before subtraction. -/
@[expose] def fiveCertB (t : ℝ) :=
  twoCopiesB (fiveCertPars 2) (fiveCertPars 3) (fiveCertPars 4) t

private theorem inner_bottom (t : ℝ) :
    let J := twoCopiesW (5 / 8) t
    evalRect 80640000 innerBottom t =
      Jᵀ * (fiveCertR - fiveCertH) * J + fiveCertK t - fiveCertSlack • 1 := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [evalRect, sum_range_succ, innerBottom, Matrix.mul_apply, Fin.sum_univ_four,
      r_entry, h_entry, rNum, hNum, twoCopiesW, chebHalf, Matrix.one_apply, fiveCertSlack,
      fiveCertK, twoCopiesK, twoCopiesKScalar, fiveCertPars] <;> ring

private theorem outer_bottom (t : ℝ) :
    evalRect 630000 outerBottom t =
      twoCopiesYᵀ * (fiveCertR - fiveCertH) * twoCopiesY + -fiveCertB t - fiveCertSlack • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [evalRect, sum_range_succ, outerBottom, Matrix.mul_apply, Fin.sum_univ_four,
      r_entry, h_entry, rNum, hNum, twoCopiesY, chebHalf, Matrix.one_apply, fiveCertSlack,
      fiveCertB, twoCopiesB, fiveCertPars]
  ring

-- Integer Bernstein controls for the two outer tests, in source-major order.
-- Multiply the interior polynomial by 80640000000000 and the exterior by 630000000000.
-- Subdivision stops after 13 interior and 14 exterior pieces, at depth at most four.
private def innerControls : Fin 10 → Matrix (Fin 6) (Fin 6) ℤ :=
  ![!![5797128960000, 9661478400000, -6147993600000,
       -3549772800000, -865591772976, -600119150400;
       9661478400000, 42952815360000, -7090675200000,
       -4814208000000, -16852889050704, -168770170800;
       -6147993600000, -7090675200000, 47648482560000,
       23982336000000, 34194167642880, 14217561197280;
       -3549772800000, -4814208000000, 23982336000000,
       39342562560000, 13966205274000, 24027032957760;
       -865591772976, -16852889050704, 34194167642880,
       13966205274000, 39758182018884, 11133213084945;
       -600119150400, -168770170800, 14217561197280,
       24027032957760, 11133213084945, 36907475358600],
    !![-5764675840000, -18701760000000, 963200000000,
       1894860800000, 2282692949712, -600119150400;
       -18701760000000, -17076855040000, 9478515200000,
       7605427200000, -12901750760528, -168770170800;
       963200000000, 9478515200000, 44791676160000,
       20594380800000, 33767416247040, 14217561197280;
       1894860800000, 7605427200000, 20594380800000,
       36779644160000, 13846190930320, 24027032957760;
       2282692949712, -12901750760528, 33767416247040,
       13846190930320, 39692955413188, 10597618222065;
       -600119150400, -168770170800, 14217561197280,
       24027032957760, 10597618222065, 36907475358600],
    !![15021986560000, 17766694400000, -10967398400000,
       -7256166400000, 5430977672400, -600119150400;
       17766694400000, 50724002560000, -14127680000000,
       -9920332800000, -8950612470352, -168770170800;
       -10967398400000, -14127680000000, 53273928960000,
       25877196800000, 33340664851200, 14217561197280;
       -7256166400000, -9920332800000, 25877196800000,
       40922210560000, 13726176586640, 24027032957760;
       5430977672400, -8950612470352, 33340664851200,
       13726176586640, 39166314569284, 10062023359185;
       -600119150400, -168770170800, 14217561197280,
       24027032957760, 10062023359185, 36907475358600],
    !![-4227498240000, -28536614400000, 1418726400000,
       2573491200000, 8579262395088, -600119150400;
       -28536614400000, -45539293440000, 14515852800000,
       10321228800000, -4999474180176, -168770170800;
       1418726400000, 14515852800000, 48204053760000,
       19993958400000, 32913913455360, 14217561197280;
       2573491200000, 10321228800000, 19993958400000,
       36048687360000, 13606162242960, 24027032957760;
       8579262395088, -4999474180176, 32913913455360,
       13606162242960, 38178259487172, 9526428496305;
       -600119150400, -168770170800, 14217561197280,
       24027032957760, 9526428496305, 36907475358600],
    !![20338440960000, 11902092800000, -9696870400000,
       -5561472000000, 11727547117776, -600119150400;
       11902092800000, 20675592960000, -10515392000000,
       -6101478400000, -1048335890000, -168770170800;
       -9696870400000, -10515392000000, 54209045760000,
       23677900800000, 32487162059520, 14217561197280;
       -5561472000000, -6101478400000, 23677900800000,
       39556117760000, 13486147899280, 24027032957760;
       11727547117776, -1048335890000, 32487162059520,
       13486147899280, 36728790166852, 8990833633425;
       -600119150400, -168770170800, 14217561197280,
       24027032957760, 8990833633425, 36907475358600],
    !![19182728960000, 9075776000000, -6300134400000,
       -3773235200000, 14875831840464, -600119150400;
       9075776000000, 16918408960000, -5302873600000,
       -5303833600000, 2902802400176, -168770170800;
       -6300134400000, -5302873600000, 58500578560000,
       23940710400000, 32060410663680, 14217561197280;
       -3773235200000, -5303833600000, 23940710400000,
       38839164160000, 13366133555600, 24027032957760;
       14875831840464, 2902802400176, 32060410663680,
       13366133555600, 34817906608324, 8455238770545;
       -600119150400, -168770170800, 14217561197280,
       24027032957760, 8455238770545, 36907475358600],
    !![18003567360000, -9839424000000, 35174400000,
       3524966400000, 18024116563152, -600119150400;
       -9839424000000, -38487594240000, 8796556800000,
       8812416000000, 6853940690352, -168770170800;
       35174400000, 8796556800000, 53584815360000,
       19004006400000, 31633659267840, 14217561197280;
       3524966400000, 8812416000000, 19004006400000,
       36008597760000, 13246119211920, 24027032957760;
       18024116563152, 6853940690352, 31633659267840,
       13246119211920, 32445608811588, 7919643907665;
       -600119150400, -168770170800, 14217561197280,
       24027032957760, 7919643907665, 36907475358600],
    !![41783176960000, 36588249600000, -7920460800000,
       -4655795200000, 21172401285840, -600119150400;
       36588249600000, 51848124160000, -13745267200000,
       -10439654400000, 10805078980528, -168770170800;
       -7920460800000, -13745267200000, 66484911360000,
       25560729600000, 31206907872000, 14217561197280;
       -4655795200000, -10439654400000, 25560729600000,
       40436578560000, 13126104868240, 24027032957760;
       21172401285840, 10805078980528, 31206907872000,
       13126104868240, 29611896776644, 7384049044785;
       -600119150400, -168770170800, 14217561197280,
       24027032957760, 7384049044785, 36907475358600],
    !![36858940160000, 11426240000000, 4347392000000,
       5819520000000, 24320686008528, -600119150400;
       11426240000000, -12993424640000, 8986432000000,
       7788569600000, 14756217270704, -168770170800;
       4347392000000, 8986432000000, 63641724160000,
       20657817600000, 30780156476160, 14217561197280;
       5819520000000, 7788569600000, 20657817600000,
       37020847360000, 13006090524560, 24027032957760;
       24320686008528, 14756217270704, 30780156476160,
       13006090524560, 26316770503492, 6848454181905;
       -600119150400, -168770170800, 14217561197280,
       24027032957760, 6848454181905, 36907475358600],
    !![64982050560000, 50166950400000, 4591641600000,
       4157798400000, 27468970731216, -600119150400;
       50166950400000, 48018620160000, 176601600000,
       -320947200000, 18707355560880, -168770170800;
       4591641600000, 176601600000, 75740232960000,
       25372569600000, 30353405080320, 14217561197280;
       4157798400000, -320947200000, 25372569600000,
       40268309760000, 12886076180880, 24027032957760;
       27468970731216, 18707355560880, 30353405080320,
       12886076180880, 22560229992132, 6312859319025;
       -600119150400, -168770170800, 14217561197280,
       24027032957760, 6312859319025, 36907475358600]]

private def outerControls : Fin 10 → Matrix (Fin 6) (Fin 6) ℤ :=
  ![!![45290070000, 75480300000, -48031200000, -27732600000, -26680500000, -7501489380;
       75480300000, 335568870000, -55395900000, -37611000000, -7501489380, -2109627135;
       -48031200000, -55395900000, 372253770000, 187362000000, 438609640140, 177719514966;
       -27732600000, -37611000000, 187362000000, 307363770000, 177719514966, 300337911972;
       -26680500000, -7501489380, 438609640140, 177719514966, 547554910140, 180982914966;
       -7501489380, -2109627135, 177719514966, 300337911972, 180982914966, 302920281972],
    !![-45036530000, -146107500000, 7525000000, 14803600000, -26680500000, -7501489380;
       -146107500000, -133412930000, 74050900000, 59417400000, -7501489380, -2109627135;
       7525000000, 74050900000, 349934970000, 160893600000, 438609640140, 177719514966;
       14803600000, 59417400000, 160893600000, 287340970000, 177719514966, 300337911972;
       -26680500000, -7501489380, 438609640140, 177719514966, 525938910140, 180982914966;
       -7501489380, -2109627135, 177719514966, 300337911972, 180982914966, 302920281972],
    !![117359270000, 138802300000, -85682800000, -56688800000, -26680500000, -7501489380;
       138802300000, 396281270000, -110372500000, -77502600000, -7501489380, -2109627135;
       -85682800000, -110372500000, 416202570000, 202165600000, 438609640140, 177719514966;
       -56688800000, -77502600000, 202165600000, 319704770000, 177719514966, 300337911972;
       -26680500000, -7501489380, 438609640140, 177719514966, 504322910140, 180982914966;
       -7501489380, -2109627135, 177719514966, 300337911972, 180982914966, 302920281972],
    !![-33027330000, -222942300000, 11083800000, 20105400000, -26680500000, -7501489380;
       -222942300000, -355775730000, 113405100000, 80634600000, -7501489380, -2109627135;
       11083800000, 113405100000, 376594170000, 156202800000, 438609640140, 177719514966;
       20105400000, 80634600000, 156202800000, 281630370000, 177719514966, 300337911972;
       -26680500000, -7501489380, 438609640140, 177719514966, 482706910140, 180982914966;
       -7501489380, -2109627135, 177719514966, 300337911972, 180982914966, 302920281972],
    !![158894070000, 92985100000, -75756800000, -43449000000, -26680500000, -7501489380;
       92985100000, 161528070000, -82151500000, -47667800000, -7501489380, -2109627135;
       -75756800000, -82151500000, 423508170000, 184983600000, 438609640140, 177719514966;
       -43449000000, -47667800000, 184983600000, 309032170000, 177719514966, 300337911972;
       -26680500000, -7501489380, 438609640140, 177719514966, 461090910140, 180982914966;
       -7501489380, -2109627135, 177719514966, 300337911972, 180982914966, 302920281972],
    !![149865070000, 70904500000, -49219800000, -29478400000, -26680500000, -7501489380;
       70904500000, 132175070000, -41428700000, -41436200000, -7501489380, -2109627135;
       -49219800000, -41428700000, 457035770000, 187036800000, 438609640140, 177719514966;
       -29478400000, -41436200000, 187036800000, 303430970000, 177719514966, 300337911972;
       -26680500000, -7501489380, 438609640140, 177719514966, 439474910140, 180982914966;
       -7501489380, -2109627135, 177719514966, 300337911972, 180982914966, 302920281972],
    !![140652870000, -76870500000, 274800000, 27538800000, -26680500000, -7501489380;
       -76870500000, -300684330000, 68723100000, 68847000000, -7501489380, -2109627135;
       274800000, 68723100000, 418631370000, 148468800000, 438609640140, 177719514966;
       27538800000, 68847000000, 148468800000, 281317170000, 177719514966, 300337911972;
       -26680500000, -7501489380, 438609640140, 177719514966, 417858910140, 180982914966;
       -7501489380, -2109627135, 177719514966, 300337911972, 180982914966, 302920281972],
    !![326431070000, 285845700000, -61878600000, -36373400000, -26680500000, -7501489380;
       285845700000, 405063470000, -107384900000, -81559800000, -7501489380, -2109627135;
       -61878600000, -107384900000, 519413370000, 199693200000, 438609640140, 177719514966;
       -36373400000, -81559800000, 199693200000, 315910770000, 177719514966, 300337911972;
       -26680500000, -7501489380, 438609640140, 177719514966, 396242910140, 180982914966;
       -7501489380, -2109627135, 177719514966, 300337911972, 180982914966, 302920281972],
    !![287960470000, 89267500000, 33964000000, 45465000000, -26680500000, -7501489380;
       89267500000, -101511130000, 70206500000, 60848200000, -7501489380, -2109627135;
       33964000000, 70206500000, 497200970000, 161389200000, 438609640140, 177719514966;
       45465000000, 60848200000, 161389200000, 289225370000, 177719514966, 300337911972;
       -26680500000, -7501489380, 438609640140, 177719514966, 374626910140, 180982914966;
       -7501489380, -2109627135, 177719514966, 300337911972, 180982914966, 302920281972],
    !![507672270000, 391929300000, 35872200000, 32482800000, -26680500000, -7501489380;
       391929300000, 375145470000, 1379700000, -2507400000, -7501489380, -2109627135;
       35872200000, 1379700000, 591720570000, 198223200000, 438609640140, 177719514966;
       32482800000, -2507400000, 198223200000, 314596170000, 177719514966, 300337911972;
       -26680500000, -7501489380, 438609640140, 177719514966, 353010910140, 180982914966;
       -7501489380, -2109627135, 177719514966, 300337911972, 180982914966, 302920281972]]

private theorem innerSymm : ∀ k i j, innerControls k j i = innerControls k i j := by
  refine @checkAll _ (fun _ _ _ => inferInstance) ?_
  decide +kernel

set_option maxHeartbeats 2000000 in
-- Kernel-checked interpolation at 10 nodes for the 6x6 interior block matrix.
private theorem innerNodes : ∀ l i j, nodeCheck (controlFamily innerControls) innerB l i j := by
  apply checkAll
  decide +kernel

private theorem outerSymm : ∀ k i j, outerControls k j i = outerControls k i j := by
  refine @checkAll _ (fun _ _ _ => inferInstance) ?_
  decide +kernel

set_option maxHeartbeats 2000000 in
-- Kernel-checked interpolation at 10 nodes for the 6x6 exterior block matrix.
private theorem outerNodes : ∀ l i j, nodeCheck (controlFamily outerControls) outerB l i j := by
  apply checkAll
  decide +kernel

set_option maxHeartbeats 8000000 in
-- Kernel-checked degree-9 Bernstein subdivision (13 intervals, depth 4) for interior block.
private theorem innerPass : verifyBernstein 9 4 (controlFamily innerControls) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
-- Kernel-checked degree-9 Bernstein subdivision (14 intervals, depth 4) for exterior block.
private theorem outerPass : verifyBernstein 9 4 (controlFamily outerControls) = true := by
  decide +kernel

/-- Strict interior block test on the closed spectral interval. -/
theorem fiveCert_interior_posDef {t : ℝ} (ht : -2 ≤ t) (hu : t ≤ 2) :
    (twoCopiesOuter (fiveCertQ t) fiveCertR fiveCertH (twoCopiesW (5 / 8) t) (fiveCertK t) -
      fiveCertSlack • 1).PosDef := by
  have h := nodes_posDef innerControls innerB (1000000 * ((80640000 : ℤ) : ℝ)) (by norm_num)
    innerSymm innerPass innerNodes ht hu
  rw [← assemble_eq 80640000 (by decide) innerCross innerBottom t _ _
    (inner_cross t) (inner_bottom t)]
  exact h.submatrix flatten.injective

/-- Strict exterior block test on the closed spectral interval. -/
theorem fiveCert_exterior_posDef {t : ℝ} (ht : -2 ≤ t) (hu : t ≤ 2) :
    (twoCopiesOuter (fiveCertQ t) fiveCertR fiveCertH twoCopiesY (-fiveCertB t) -
      fiveCertSlack • 1).PosDef := by
  have h := nodes_posDef outerControls outerB (1000000 * ((630000 : ℤ) : ℝ)) (by norm_num)
    outerSymm outerPass outerNodes ht hu
  rw [← assemble_eq 630000 (by decide) outerCross outerBottom t _ _
    (outer_cross t) (outer_bottom t)]
  exact h.submatrix flatten.injective

/-- The common polynomial is invertible everywhere on the closed interval. -/
theorem fiveCertQ_posDef {t : ℝ} (ht : -2 ≤ t) (hu : t ≤ 2) : (fiveCertQ t).PosDef := by
  have h := (fiveCert_exterior_posDef ht hu).add_posSemidef
    (PosSemidef.one.smul fiveCertSlack_pos.le)
  rw [sub_add_cancel] at h
  exact h.submatrix Sum.inl_injective

private theorem outer_bound {M : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ}
    (h : (M - fiveCertSlack • 1).PosDef) (v : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    fiveCertSlack * (u ⬝ᵥ u) ≤ Sum.elim v u ⬝ᵥ M *ᵥ Sum.elim v u := by
  have hv : 0 ≤ v ⬝ᵥ v := by simpa only [star_trivial] using dotProduct_self_star_nonneg v
  have hp := h.posSemidef.dotProduct_mulVec_nonneg (Sum.elim v u)
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, sumElim_dotProduct_sumElim, sub_nonneg] at hp
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hv) fiveCertSlack_pos.le) hp

/-- Energy of one row after taking the Schur complement. -/
@[expose] def fiveCertEnergy (t : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  v ⬝ᵥ (twoCopiesG fiveCertR (fiveCertQ t)⁻¹ - fiveCertH) *ᵥ v

private theorem energy_bound {t : ℝ} (ht : -2 ≤ t) (hu : t ≤ 2)
    {J : Matrix (Fin 4) (Fin 2) ℝ} {K : Matrix (Fin 2) (Fin 2) ℝ}
    (h : (twoCopiesOuter (fiveCertQ t) fiveCertR fiveCertH J K - fiveCertSlack • 1).PosDef)
    (u : Fin 2 → ℝ) :
    fiveCertSlack * (u ⬝ᵥ u) ≤ fiveCertEnergy t (J *ᵥ u) + u ⬝ᵥ K *ᵥ u := by
  have hi := (fiveCertQ t).mul_nonsing_inv
    ((fiveCertQ t).isUnit_iff_isUnit_det.mp (fiveCertQ_posDef ht hu).isUnit)
  exact twoCopies_outer_schur r_symm hi (outer_bound h) u

-- After averaging, the parameters a and x cancel. The new β is slightly smaller,
-- while α and p₀ are larger. Since d ≥ 0, the rounded scalar obstruction implies
-- the original one after normalizing the coefficient of W₀.
private theorem original_scalar {ι : Type*} (E : (ι → ℝ) →ₗ[ℝ] ℝ) (t m : ι → ℝ)
    (d J W₀ : ℝ) (hOne : E 1 = 1) (hD : E (fun i => t i - 5 / 8) = d) (hm : E m = d)
    (hmD : E (fun i => m i * (t i - 5 / 8)) = J) (hmm : E (fun i => m i ^ 2) = J)
    (hd : 0 ≤ d) (hw : -3 * (5 / 8) * d / 4 - 38 / 100 * Real.sqrt d ≤ W₀)
    (h : fiveCertPars 0 * d + fiveCertPars 1 + fiveCertPars 3 * W₀ + fiveCertSlack ≤ 0) :
    False := by
  let a : ℝ := 9779282588189993 / 10000000000000000
  let β : ℝ := 7720831598971388 / 100000000000000000
  let x : ℝ := 259688208983558 / 1000000000000000
  let c : ℝ := 5 / 8
  let L := a * ((1 - c ^ 2 + 3 * c * d) / 4) + β * W₀ +
    2 * x * ((1 - c ^ 2) * d / 4 + 3 * c * J / 4)
  apply twoCopies_five_contradiction E t m d J W₀ L (-L) fiveCertSlack
    hOne hD hm hmD hmm hd fiveCertSlack_pos hw le_rfl _ (add_neg_cancel L).le
  rw [twoCopiesK_mean E t m _ _ _ _ _ _ _ d J hOne hD hm hmD hmm]
  have hb := fiveCert_pars_valid.2.1
  apply (mul_le_mul_iff_right₀ hb).mp
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ β by unfold β; norm_num)
  norm_num [L, a, β, x, c, fiveCertPars, fiveCertSlack] at h' ⊢
  linarith only [h', hd]

/-- The finite moment and energy contradiction at c = 5/8. The two positive
functionals average the interior and exterior rows. Only the first is normalized.
The last hypothesis is the combined two-column energy inequality. -/
theorem fiveCert_contradiction {ι κ : Type*}
    (E : (ι → ℝ) →ₗ[ℝ] ℝ) (F : (κ → ℝ) →ₗ[ℝ] ℝ) (hE : Monotone E) (hF : Monotone F)
    (t m : ι → ℝ) (s w w' : κ → ℝ) (d J : ℝ)
    (ht : ∀ i, -2 ≤ t i ∧ t i ≤ 2) (hs : ∀ i, -2 ≤ s i ∧ s i ≤ 2)
    (hOne : E 1 = 1) (hD : E (fun i => t i - 5 / 8) = d) (hm : E m = d)
    (hmD : E (fun i => m i * (t i - 5 / 8)) = J) (hmm : E (fun i => m i ^ 2) = J)
    (hd : 0 ≤ d)
    (hww : F (fun i => w i ^ 2) = (1 - (5 / 8) ^ 2 + 3 * (5 / 8) * d) / 4)
    (hww' : F (fun i => w i * w' i) = (1 - (5 / 8) ^ 2) * d / 4 + 3 * (5 / 8) * J / 4)
    (hw : -3 * (5 / 8) * d / 4 - 38 / 100 * Real.sqrt d ≤ F (fun i => s i * w i ^ 2))
    (htotal : E (fun i => fiveCertEnergy (t i) ![1, t i - 5 / 8, 5 / 8, 5 / 8 * m i]) +
      F (fun i => fiveCertEnergy (s i) ![0, 0, w i, w' i]) ≤ 0) : False := by
  have hi : E (fiveCertSlack • (1 : ι → ℝ) -
      (fun i => ![1, m i] ⬝ᵥ fiveCertK (t i) *ᵥ ![1, m i])) ≤
      E (fun i => fiveCertEnergy (t i) ![1, t i - 5 / 8, 5 / 8, 5 / 8 * m i]) := by
    apply hE
    intro i
    have h := energy_bound (ht i).1 (ht i).2
      (fiveCert_interior_posDef (ht i).1 (ht i).2) ![1, m i]
    rw [twoCopiesW_mulVec, show ![1, m i] ⬝ᵥ ![1, m i] = 1 + m i ^ 2 by
      simp [dotProduct, Fin.sum_univ_two, sq]] at h
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact sub_le_iff_le_add.mpr ((le_mul_of_one_le_right fiveCertSlack_pos.le
      (le_add_of_nonneg_right (sq_nonneg _))).trans h)
  have he : F (fiveCertPars 2 • (fun i => w i ^ 2) +
      fiveCertPars 3 • (fun i => s i * w i ^ 2) +
      (2 * fiveCertPars 4) • (fun i => w i * w' i)) ≤
      F (fun i => fiveCertEnergy (s i) ![0, 0, w i, w' i]) := by
    apply hF
    intro i
    have h := energy_bound (hs i).1 (hs i).2
      (fiveCert_exterior_posDef (hs i).1 (hs i).2) ![w i, w' i]
    rw [twoCopiesY_mulVec, neg_mulVec, dotProduct_neg, fiveCertB, twoCopiesB_quad,
      ← sub_eq_add_neg] at h
    have hn : 0 ≤ ![w i, w' i] ⬝ᵥ ![w i, w' i] := by
      simpa only [star_trivial] using dotProduct_self_star_nonneg ![w i, w' i]
    exact sub_nonneg.mp ((mul_nonneg fiveCertSlack_pos.le hn).trans h)
  have h := (add_le_add hi he).trans htotal
  simp only [map_sub, map_add, map_smul, smul_eq_mul, hOne, mul_one,
    hww, hww', fiveCertK] at h
  rw [twoCopiesK_mean E t m _ _ _ _ _ _ _ d J hOne hD hm hmD hmm] at h
  apply original_scalar E t m d J _ hOne hD hm hmD hmm hd hw
  linarith only [h]

end

end Paley.Tree
