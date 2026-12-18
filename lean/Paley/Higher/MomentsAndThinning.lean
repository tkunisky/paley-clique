/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
public import Paley.Quartet.Operators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Paley.Tree.FiniteFaceTest
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quartet moments, inverse rules and thinning

Algebra and finite averaging from Sections 19 and 20 of
the manuscript.
The final implication takes the three interval exclusions and the existence and thinning
of clique limits as hypotheses.
-/

open scoped Matrix
open Paley.Quartet

public section

namespace Paley.Higher

section Quartet

variable {k : ℕ} (z : Fin 4 → Fin k → ℝ)

/-- Deviations from the quartet mean sum to zero coordinatewise. -/
theorem quartet_sum_dev_eq_zero :
    let y := (1 / 4 : ℝ) • ∑ i, z i
    let d := fun i => z i - y
    ∑ i, d i = 0 := by
  funext j
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  ring

/-- The three triples containing point zero omit one of the other three points. -/
theorem quartet_mx_eq (j : Fin k) :
    let y := (1 / 4 : ℝ) • ∑ i, z i
    let d := fun i => z i - y
    (1 / 3 : ℝ) * (z 1 j + z 2 j + z 3 j) = y j - d 0 j / 3 := by
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Subtracting the four diagonal terms gives the mean and deviation coefficients.
The identity works for every matrix, including every symmetric test. -/
theorem quartet_cross_form_eq (P : Matrix (Fin k) (Fin k) ℝ) :
    let y := (1 / 4 : ℝ) • ∑ i, z i
    let d := fun i => z i - y
    ∑ i, ∑ j ∈ Finset.univ.erase i, dotProduct (z i) (P *ᵥ z j) =
      12 * dotProduct y (P *ᵥ y) - ∑ i, dotProduct (d i) (P *ᵥ d i) := by
  intro y d
  have hsum : ∑ i, z i = (4 : ℝ) • y := by
    simp [y, smul_smul]
  simp only [d, Finset.sum_erase_eq_sub (Finset.mem_univ _), Matrix.mulVec_sub,
    sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  simp only [← dotProduct_sum, ← Matrix.mulVec_sum, ← sum_dotProduct]
  simp only [hsum, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

end Quartet

/-- Even exterior moments in Lemma 19.1, before taking limits. -/
theorem exterior_moment_chain {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ z, |f z| ≤ 1) {s : ℝ} (hs : 0 < s) :
    let H := fun j : ℕ => s * ∑ z, f z ^ j
    0 ≤ H 8 ∧ H 8 ≤ H 6 ∧ H 6 ≤ H 4 := by
  have hsq (z : α) : f z ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hf z)
  refine ⟨mul_nonneg hs.le (Finset.sum_nonneg fun z _ => by positivity),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hs.le,
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hs.le⟩
  · simpa only [← pow_mul] using
      pow_le_pow_of_le_one (sq_nonneg (f z)) (hsq z) (by decide : 3 ≤ 4)
  · simpa only [← pow_mul] using
      pow_le_pow_of_le_one (sq_nonneg (f z)) (hsq z) (by decide : 2 ≤ 3)

/-- If each variance level is shared equally among subsets of its size, conditioning on
successive coordinates retains an increasing and convex sequence of second moments. -/
theorem anova_moment_chain {M₀ M₁ M₂ M₃ Δ v₀ v₁ v₂ v₃ v₄ : ℝ}
    (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₃ : 0 ≤ v₃) (hv₄ : 0 ≤ v₄)
    (h₀ : M₀ = v₀) (h₁ : M₁ = v₀ + 1 / 4 * v₁)
    (h₂ : M₂ = v₀ + 1 / 2 * v₁ + 1 / 6 * v₂)
    (h₃ : M₃ = v₀ + 3 / 4 * v₁ + 1 / 2 * v₂ + 1 / 4 * v₃)
    (hΔ : Δ = v₀ + v₁ + v₂ + v₃ + v₄) :
    0 ≤ M₀ ∧ M₀ ≤ M₁ ∧ M₁ ≤ M₂ ∧ M₂ ≤ M₃ ∧ M₃ ≤ Δ ∧
      2 * M₂ ≤ M₁ + M₃ ∧ 2 * M₁ - M₀ ≤ M₂ := by
  rw [h₀, h₁, h₂, h₃, hΔ]
  exact ⟨hv₀, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma triple_product_le (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  have h : 0 ≤ (x + y - 2 * z) ^ 2 * (4 * (x + y) + z) + 27 * z * (x - y) ^ 2 := by
    positivity
  linarith only [h]

/-- Linear test from the homogeneous estimate of Lemma 19.2. -/
theorem holder_linearization {a H₆ H Δ u v w lam P₀ : ℝ}
    (_ha : 0 ≤ a) (h₆ : 0 ≤ H₆) (hH : 0 ≤ H) (hΔ : 0 ≤ Δ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hlam : 0 ≤ lam) (hP : 0 ≤ P₀)
    (hholder : P₀ ^ 3 ≤ a * H₆ * H * Δ) (hdual : a * lam ^ 3 ≤ u * v * w) :
    3 * lam * P₀ ≤ u * H₆ + v * H + w * Δ := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  calc
    (3 * lam * P₀) ^ 3 = 27 * lam ^ 3 * P₀ ^ 3 := by ring
    _ ≤ 27 * lam ^ 3 * (a * H₆ * H * Δ) :=
      mul_le_mul_of_nonneg_left hholder (by positivity)
    _ = (a * lam ^ 3) * (27 * H₆ * H * Δ) := by ring
    _ ≤ (u * v * w) * (27 * H₆ * H * Δ) :=
      mul_le_mul_of_nonneg_right hdual (by positivity)
    _ = 27 * ((u * H₆) * (v * H) * (w * Δ)) := by ring
    _ ≤ _ := triple_product_le _ _ _ (by positivity) (by positivity) (by positivity)

/-- The exact slack in the secant substitution of Lemma 19.4. -/
theorem secant_substitution_gap (c l H u : ℝ) :
    ((l + u) * H - l * u) / c ^ 2 - H ^ 2 / c ^ 2 = (H - l) * (u - H) / c ^ 2 := by
  ring

/-- The secant gives an upper bound on the interval. -/
theorem secant_substitution_ge {c l H u : ℝ} (hc : c ≠ 0) (hl : l ≤ H) (hu : H ≤ u) :
    H ^ 2 / c ^ 2 ≤ ((l + u) * H - l * u) / c ^ 2 := by
  rw [← sub_nonneg, secant_substitution_gap]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
    (sq_pos_of_ne_zero hc).le

section InverseRules

/-- The symmetric four-node rule has total mass one and second moment `v`. -/
theorem fourPoint_weights {A v b : ℝ} (hAv : A < v) (hvb : v < b ^ 2) :
    let pOut := (v - A) / (b ^ 2 - A)
    let pIn := (b ^ 2 - v) / (b ^ 2 - A)
    0 < pOut ∧ 0 < pIn ∧ pOut + pIn = 1 ∧ pIn * A + pOut * b ^ 2 = v := by
  have hd := sub_pos.mpr (hAv.trans hvb)
  refine ⟨div_pos (sub_pos.mpr hAv) hd, div_pos (sub_pos.mpr hvb) hd, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- Expected inverse after averaging each pair of opposite nodes. -/
@[expose] noncomputable def fourPointExpectation (A v b x : ℝ) : ℝ :=
  let pOut := (v - A) / (b ^ 2 - A)
  let pIn := (b ^ 2 - v) / (b ^ 2 - A)
  pIn / (1 - A * x ^ 2) + pOut / (1 - b ^ 2 * x ^ 2)

/-- The inverse identity with the removable singularity cleared, valid also at zero. -/
theorem fourPoint_moment_rule_mul {A v b x : ℝ}
    (hAv : A < v) (hvb : v < b ^ 2) (hx : |x| < 1 / b) :
    (1 - b ^ 2 * x ^ 2) * (fourPointExpectation A v b x - 1) =
      x ^ 2 * ((v - b ^ 2 * A * x ^ 2) / (1 - A * x ^ 2)) := by
  have hb : 0 < b := one_div_pos.mp ((abs_nonneg x).trans_lt hx)
  have hbx : b ^ 2 * x ^ 2 < 1 := by
    have ht := (lt_div_iff₀ hb).mp hx
    rw [mul_comm, ← sq_abs x, ← mul_pow]
    exact pow_lt_one₀ (by positivity) ht (by decide)
  have ha : A * x ^ 2 < 1 :=
    (mul_le_mul_of_nonneg_right (hAv.trans hvb).le (sq_nonneg x)).trans_lt hbx
  have hd := sub_pos.mpr (hAv.trans hvb)
  have h₁ := sub_pos.mpr hbx
  have h₂ := sub_pos.mpr ha
  unfold fourPointExpectation
  dsimp only
  rw [mul_comm A (x ^ 2)] at h₂ ⊢
  field_simp [hd.ne', h₁.ne', h₂.ne']
  ring

/-- The quotient in Lemma 20.2 requires a nonzero argument. -/
theorem fourPoint_moment_rule {A v b x : ℝ} (hAv : A < v) (hvb : v < b ^ 2)
    (hx : |x| < 1 / b) (hx₀ : x ≠ 0) :
    (1 - b ^ 2 * x ^ 2) * (fourPointExpectation A v b x - 1) / x ^ 2 =
      (v - b ^ 2 * A * x ^ 2) / (1 - A * x ^ 2) := by
  rw [fourPoint_moment_rule_mul hAv hvb hx, mul_div_cancel_left₀ _ (pow_ne_zero 2 hx₀)]

private lemma jacobi_det (x a d e : ℝ) :
    (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      !![0, a, 0, 0; a, 0, d, 0; 0, d, 0, e; 0, 0, e, 0]).det =
      x ^ 4 - (a ^ 2 + d ^ 2 + e ^ 2) * x ^ 2 + a ^ 2 * e ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.one_apply, Fin.succAbove]
  ring

/-- The symmetric tridiagonal Jacobi matrix has nodes `±√A` and `±b`. -/
theorem fourPoint_jacobi_charpoly {A v b : ℝ} (hA : 0 < A) (hAv : A < v)
    (hvb : v < b ^ 2) (x : ℝ) :
    let a := Real.sqrt v
    let d := Real.sqrt ((v - A) * (b ^ 2 - v) / v)
    let e := Real.sqrt (A * b ^ 2 / v)
    let J : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, a, 0, 0; a, 0, d, 0; 0, d, 0, e; 0, 0, e, 0]
    (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - J).det = (x ^ 2 - A) * (x ^ 2 - b ^ 2) := by
  have hv := hA.trans hAv
  have hd := div_pos (mul_pos (sub_pos.mpr hAv) (sub_pos.mpr hvb)) hv
  dsimp only
  rw [jacobi_det, Real.sq_sqrt hv.le, Real.sq_sqrt hd.le, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- Three-node comparison in the proof of the square-kernel bound (lines 2479–2487).
The quadratic upper bound has its vertex at `|x| = 1/77`. -/
theorem threePoint_inverse_moment_bound {x : ℝ} (hx : |x| < 1 / (5 / 2 : ℝ)) :
    let m := (1 / 4 : ℝ)
    let s := (1 / 32 : ℝ)
    let t := (23 / 128 : ℝ)
    let b := (5 / 2 : ℝ)
    (1 - b ^ 2 * x ^ 2) * (m + s * |x|) + (1 + b * |x|) * t * x ^ 2 ≤
      m + s ^ 2 / (4 * (b ^ 2 * m - 2 * t)) ∧
    m + s ^ 2 / (4 * (b ^ 2 * m - 2 * t)) < 251 / 1000 := by
  have ht := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 5 / 2)).mp hx
  dsimp only
  constructor
  · rw [← sq_abs x]
    linarith only [sq_nonneg (|x| - 1 / 77),
      mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg |x|), pow_nonneg (abs_nonneg x) 3]
  · norm_num

end InverseRules

/-- The three lower bounds contradict the upper bound and balance in `prop:final`. -/
theorem certificate_contradiction
    {E_int_mean E_int_dev E_ext C_upper K_star_mean P_mean P_dev K_ext ε : ℝ}
    (hε : 0 < ε) (hupper : E_int_mean + E_int_dev + E_ext ≤ C_upper)
    (hbalance : C_upper + (K_star_mean + 3 * P_mean - P_dev) + K_ext ≤ 0)
    (hmean : ε ≤ E_int_mean + K_star_mean + 3 * P_mean)
    (hdev : 0 ≤ E_int_dev - P_dev) (hext : 0 ≤ E_ext + K_ext) : False := by
  linarith

/-- Block version of the certificate. The lower-right blocks already include the charges
from the three tests. The constant input makes the mean vector nonzero. -/
theorem certificate_contradiction_of_blockSchur
    {m n md nd me ne : ℕ} {ε C_upper : ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ}
    {Qd : Matrix (Fin md) (Fin md) ℝ} {Bd : Matrix (Fin md) (Fin nd) ℝ}
    {Wd : Matrix (Fin nd) (Fin nd) ℝ}
    {QE : Matrix (Fin me) (Fin me) ℝ} {BE : Matrix (Fin me) (Fin ne) ℝ}
    {WE : Matrix (Fin ne) (Fin ne) ℝ}
    {x : Fin n → ℝ} {y : Fin m → ℝ} {xd : Fin nd → ℝ} {yd : Fin md → ℝ}
    {xE : Fin ne → ℝ} {yE : Fin me → ℝ}
    (hε : 0 < ε) (hx : 0 < dotProduct x x)
    (hW : ∀ u v, ε * dotProduct v v ≤
      dotProduct u (Q *ᵥ u) + 2 * dotProduct u (B *ᵥ v) + dotProduct v (W *ᵥ v))
    (hWd : ∀ u v, 0 ≤
      dotProduct u (Qd *ᵥ u) + 2 * dotProduct u (Bd *ᵥ v) + dotProduct v (Wd *ᵥ v))
    (hWE : ∀ u v, 0 ≤
      dotProduct u (QE *ᵥ u) + 2 * dotProduct u (BE *ᵥ v) + dotProduct v (WE *ᵥ v))
    (hsolve : Q *ᵥ y = -(B *ᵥ x)) (hsolved : Qd *ᵥ yd = -(Bd *ᵥ xd))
    (hsolveE : QE *ᵥ yE = -(BE *ᵥ xE))
    (hupper : dotProduct y (B *ᵥ x) + dotProduct yd (Bd *ᵥ xd) +
      dotProduct yE (BE *ᵥ xE) ≤ C_upper)
    (hbalance : C_upper + dotProduct x (W *ᵥ x) + dotProduct xd (Wd *ᵥ xd) +
      dotProduct xE (WE *ᵥ xE) ≤ 0) : False := by
  have hmean := Tree.blockSchur_quad_ge hW hsolve
  have hdev := Tree.blockSchur_quad_ge (ε := 0) (C := Wd)
    (fun u v => by simpa only [zero_mul] using hWd u v) hsolved
  have hext := Tree.blockSchur_quad_ge (ε := 0) (C := WE)
    (fun u v => by simpa only [zero_mul] using hWE u v) hsolveE
  linarith only [mul_pos hε hx, hmean, hdev, hext, hupper, hbalance]

/-- Block-Schur contradiction matching `prop:final` directly, where the positive margin
`ε e₀ e₀ᵀ` sits only on the constant-input coordinate `v 0` (`x 0 ≠ 0`). -/
theorem certificate_contradiction_of_blockSchur_e0
    {m n md nd me ne : ℕ} {ε C_upper : ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin (n + 1)) ℝ}
    {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {Qd : Matrix (Fin md) (Fin md) ℝ} {Bd : Matrix (Fin md) (Fin nd) ℝ}
    {Wd : Matrix (Fin nd) (Fin nd) ℝ}
    {QE : Matrix (Fin me) (Fin me) ℝ} {BE : Matrix (Fin me) (Fin ne) ℝ}
    {WE : Matrix (Fin ne) (Fin ne) ℝ}
    {x : Fin (n + 1) → ℝ} {y : Fin m → ℝ} {xd : Fin nd → ℝ} {yd : Fin md → ℝ}
    {xE : Fin ne → ℝ} {yE : Fin me → ℝ}
    (hε : 0 < ε) (hx0 : x 0 ≠ 0)
    (hW : ∀ u v, ε * (v 0) ^ 2 ≤
      dotProduct u (Q *ᵥ u) + 2 * dotProduct u (B *ᵥ v) + dotProduct v (W *ᵥ v))
    (hWd : ∀ u v, 0 ≤
      dotProduct u (Qd *ᵥ u) + 2 * dotProduct u (Bd *ᵥ v) + dotProduct v (Wd *ᵥ v))
    (hWE : ∀ u v, 0 ≤
      dotProduct u (QE *ᵥ u) + 2 * dotProduct u (BE *ᵥ v) + dotProduct v (WE *ᵥ v))
    (hsolve : Q *ᵥ y = -(B *ᵥ x)) (hsolved : Qd *ᵥ yd = -(Bd *ᵥ xd))
    (hsolveE : QE *ᵥ yE = -(BE *ᵥ xE))
    (hupper : dotProduct y (B *ᵥ x) + dotProduct yd (Bd *ᵥ xd) +
      dotProduct yE (BE *ᵥ xE) ≤ C_upper)
    (hbalance : C_upper + dotProduct x (W *ᵥ x) + dotProduct xd (Wd *ᵥ xd) +
      dotProduct xE (WE *ᵥ xE) ≤ 0) : False := by
  have hmean : ε * (x 0) ^ 2 ≤ dotProduct y (B *ᵥ x) + dotProduct x (W *ᵥ x) := by
    have hq := hW y x
    rw [hsolve, dotProduct_neg] at hq
    linarith
  have hdev := Tree.blockSchur_quad_ge (ε := 0) (C := Wd)
    (fun u v => by simpa only [zero_mul] using hWd u v) hsolved
  have hext := Tree.blockSchur_quad_ge (ε := 0) (C := WE)
    (fun u v => by simpa only [zero_mul] using hWE u v) hsolveE
  have hpos : 0 < ε * (x 0) ^ 2 := mul_pos hε (sq_pos_of_ne_zero hx0)
  linarith only [hpos, hmean, hdev, hext, hupper, hbalance]

section Thinning

variable {α : Type*} [DecidableEq α]

/-- Mean over ordered quadruples without replacement.
For the affine Paley mean use `fun a b c d => quartetV K (some a) (some b) (some c) (some d)`. -/
@[expose] noncomputable def quartetMean (A : Finset α) (f : α → α → α → α → ℝ) : ℝ :=
  (∑ q ∈ orderedQuadruples A, f q.1 q.2.1 q.2.2.1 q.2.2.2) /
    (orderedQuadruples A).card

private def quadSupport (q : α × α × α × α) : Finset α :=
  {q.1, q.2.1, q.2.2.1, q.2.2.2}

private lemma quadSupport_subset (q : α × α × α × α) (A : Finset α) :
    quadSupport q ⊆ A ↔ q ∈ A ×ˢ A ×ˢ A ×ˢ A := by
  simp only [quadSupport, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.mem_product]

private lemma quadSupport_card {q : α × α × α × α} {A : Finset α}
    (hq : q ∈ orderedQuadruples A) : (quadSupport q).card = 4 := by
  obtain ⟨_, hab, hac, had, hbc, hbd, hcd⟩ := Finset.mem_filter.mp hq
  rw [quadSupport, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]

private lemma orderedQuadruples_filter {A B : Finset α} (h : B ⊆ A) :
    orderedQuadruples B = (orderedQuadruples A).filter (fun q => quadSupport q ⊆ B) := by
  ext q
  simp only [orderedQuadruples, Finset.mem_filter, ← quadSupport_subset]
  exact ⟨fun ⟨hs, hd⟩ => ⟨⟨hs.trans h, hd⟩, hs⟩, fun ⟨⟨_, hd⟩, hs⟩ => ⟨hs, hd⟩⟩

/-- Every ordered quadruple occurs in the same number of subsets of size `r`. -/
theorem sum_powersetCard_quartets (A : Finset α) {r : ℕ} (hr : 4 ≤ r)
    (g : α × α × α × α → ℝ) :
    ∑ B ∈ A.powersetCard r, ∑ q ∈ orderedQuadruples B, g q =
      (Nat.choose (A.card - 4) (r - 4) : ℝ) * ∑ q ∈ orderedQuadruples A, g q := by
  calc
    _ = ∑ B ∈ A.powersetCard r, ∑ q ∈ orderedQuadruples A,
        if quadSupport q ⊆ B then g q else 0 := by
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [orderedQuadruples_filter (Finset.mem_powersetCard.mp hB).1, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hs := (quadSupport_subset q A).mpr (Finset.mem_filter.mp hq).1
      have hc := quadSupport_card hq
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        Finset.card_filter_powersetCard_subset _ _ _ hs (hc.le.trans hr), hc]

private noncomputable def quartetCount (n : ℕ) : ℝ :=
  (n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ)

private lemma quartetCount_pos {n : ℕ} (hn : 4 ≤ n) : 0 < quartetCount n := by
  have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
  unfold quartetCount
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

private lemma card_orderedQuadruples_real (A : Finset α) :
    ((orderedQuadruples A).card : ℝ) = quartetCount A.card := by
  have h := sum_orderedQuadruples_signs A (fun _ => 1) (fun _ _ => by norm_num)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h, quartetCount]
  ring

private lemma centered_quartet_sum (A : Finset α) (hA : 4 ≤ A.card)
    (f : α → α → α → α → ℝ) (m : ℝ) :
    ∑ q ∈ orderedQuadruples A, (f q.1 q.2.1 q.2.2.1 q.2.2.2 - m) =
      quartetCount A.card * (quartetMean A f - m) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, quartetMean,
    card_orderedQuadruples_real, mul_sub, mul_div_cancel₀ _ (quartetCount_pos hA).ne']

/-- Centering at the original mean gives zero total deviation across the uniform sample. -/
theorem sum_powersetCard_quartetMean (A : Finset α) {r : ℕ} (hr : 4 ≤ r) (hrA : r ≤ A.card)
    (f : α → α → α → α → ℝ) :
    ∑ B ∈ A.powersetCard r, quartetMean B f =
      (A.powersetCard r).card * quartetMean A f := by
  have h := sum_powersetCard_quartets A hr
    (fun q => f q.1 q.2.1 q.2.2.1 q.2.2.2 - quartetMean A f)
  rw [centered_quartet_sum A (hr.trans hrA) f, sub_self, mul_zero, mul_zero] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero_iff_left (quartetCount_pos hr).ne').mp
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun B hB => ?_) h
  have hc := (Finset.mem_powersetCard.mp hB).2
  rw [centered_quartet_sum B (hr.trans hc.ge) f, hc]

/-- Finite thinning in Lemma 20.5. No symmetry assumption is needed on the quartet statistic. -/
theorem exists_subclique_quartet_mean_ge (A : Finset α) {r : ℕ} (hr : 4 ≤ r)
    (hrA : r ≤ A.card) (f : α → α → α → α → ℝ) :
    ∃ B ⊆ A, B.card = r ∧ quartetMean A f ≤ quartetMean B f := by
  have h : ∑ _B ∈ A.powersetCard r, quartetMean A f ≤
      ∑ B ∈ A.powersetCard r, quartetMean B f := by
    rw [Finset.sum_const, nsmul_eq_mul, sum_powersetCard_quartetMean A hr hrA]
  obtain ⟨B, hB, hmean⟩ := Finset.exists_le_of_sum_le (Finset.powersetCard_nonempty.mpr hrA) h
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hB
  exact ⟨B, hsub, hcard, hmean⟩

end Thinning

/-- Apply the limiting fourth-moment identity to both sequences in Lemma 20.5. -/
theorem thinning_H_ge {r c μr μc Hr Hc : ℝ} (hr : 0 < r) (hrc : r < c)
    (hμ : μc ≤ μr) (hc : Hc = c * (μc - c)) (hr' : Hr = r * (μr - r)) :
    r * (Hc / c + c - r) ≤ Hr := by
  rw [hc, hr', mul_div_cancel_left₀ _ (hr.trans hrc).ne', sub_add_cancel]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hμ r) hr.le

/-- The exact overlap of the high interval after thinning with the middle interval. -/
theorem final_thinning_overlap :
    let c : ℚ := 11879 / 20000
    let r : ℚ := 2969 / 5000
    c * ((3 / 500) / r + r - c) = 7021593747 / 1187600000000 ∧
      (7021593747 / 1187600000000 : ℚ) < 3 / 500 := by
  norm_num

/-- The two rational presentations of the final ratio agree in the reals. -/
theorem final_ratio_decimal : (11879 / 20000 : ℝ) = 59395 / 100000 := by
  norm_num

private lemma thinning_cover {c r H t : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hoverlap : c * (t / r + r - c) < t) (ht : t ≤ H) :
    t ≤ r * (H / c + c - r) := by
  have h := (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hoverlap.le.trans ht :
    (t / r + r - c) * c ≤ H)
  rw [mul_comm r, ← div_le_iff₀ hr]
  linarith only [h]

/-- Final interval argument of Theorem 20.6. `Realizes c H` records the limiting ratio
and fourth moment of a clique sequence. The first two exclusions apply at the target ratio,
and the last one applies to the thinned sequence. -/
theorem final_bound_of_three_exclusions (Realizes : ℝ → ℝ → Prop)
    (hlow : ∀ H, Realizes (11879 / 20000) H → 0 ≤ H → H ≤ 161 / 100000 → False)
    (hmid : ∀ H, Realizes (11879 / 20000) H → 161 / 100000 ≤ H → H ≤ 3 / 500 → False)
    (hhigh : ∀ Hr, Realizes (2969 / 5000) Hr → 3 / 500 ≤ Hr → False)
    (hexists : ((11879 / 20000 : ℝ) : EReal) ≤ paleyCliqueConst →
      ∃ H, Realizes (11879 / 20000) H ∧ 0 ≤ H)
    (hthin : ∀ H, Realizes (11879 / 20000) H → ∃ Hr, Realizes (2969 / 5000) Hr ∧
      2969 / 5000 * (H / (11879 / 20000) + 11879 / 20000 - 2969 / 5000) ≤ Hr) :
    paleyCliqueConst < ((11879 / 20000 : ℝ) : EReal) := by
  by_contra! hlarge
  obtain ⟨H, hH, h₀⟩ := hexists hlarge
  rcases le_or_gt H (161 / 100000) with hl | hl
  · exact hlow H hH h₀ hl
  rcases le_or_gt H (3 / 500) with hm | hm
  · exact hmid H hH hl.le hm
  obtain ⟨Hr, hr, hh⟩ := hthin H hH
  have hq := final_thinning_overlap.left.trans_lt final_thinning_overlap.right
  have hoverlap := (Rat.cast_lt (K := ℝ)).mpr hq
  push_cast at hoverlap
  exact hhigh Hr hr ((thinning_cover (by norm_num) (by norm_num) hoverlap hm.le).trans hh)

end Paley.Higher

end
