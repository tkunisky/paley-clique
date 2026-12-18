/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SlotIdentification

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residual slots of the final `0.59395` input

`FinalSlotIdentification.FinalSlotInput` reduces `Paley.main` at `0.59395` to chart cores,
exterior trace limits and Gram trace limits, together with a residual: the normalization
`m 0 = 1`, the `7 × 7` exterior Gram block, the box bounds `small` and `long`, and on the first
interval `LowResidual.cross`, `LowResidual.fourth` and two Jensen trace limits.
This file proves `m 0 = 1`, `cross` and `fourth` from finite-field facts passed to the limit,
and fixes the two matrices of Lemma `lem:twomatrix` to the concrete clique matrices, so that
the Hilbert–Schmidt limit and the diagonal `b₀` of `GramTraceLimits` are derived as well.

Throughout, `S` is a clique of `ℙ¹(K)` with `q = |K| ≡ 1 (mod 4)`, `n = |S|`, `E = Sᶜ`,
`f = cliqueBias K S`, `d = f²`, `h = cliqueCorrH K S`, `r = n / √q` and `H_{2j} = moment S j`.

* The last cross entry (`abs_cross_bias_le`): at every finite field and every cutoff `δ`,
 the cut cross pairing `AE'` with the bias product (whose limit is the slot `T₀ - c H₆`)
 obeys `|AE'| ≤ H₄ / r + √((q + 1) / n³)`.
 The proof splits `AE' = BC' - n⁻¹ ⟨1, E'⟩` on the cut square (`cross_bias_split`), bounds
 `|BC'| ≤ √(BB · C'C') ≤ √(H₄ / r² · H₄)` by Cauchy–Schwarz, `BB_le` and the exterior row
 bound `∑_{u ∉ S} h_{zu}² ≤ q / n` (`abs_sum_pairB_pairC'_le`), and bounds the centering term
 by `(q + 1) / n³` (`sq_centering_le`).
 Along the family the error tends to zero (`centering_tendsto`), so
 `|m 11 - c m 9| ≤ m 1 / c` (`cross_le`), which is `LowBounds.cross`.
* The concrete matrices (`cliqueBMat`, `cliqueDMat`): `𝓑 = U ∘ B`, `𝓓 = U ∘ D` with
 `B_{zu} = f_z f_u h_{zu}`, `D_{zu} = d_z d_u` on the exterior.
 Their Hilbert–Schmidt Gram is exactly
 `!![BB - H₄ / n, BD - H₆ / n; BD - H₆ / n, (H₄ / r)² - H₈ / n]` (`gramHS_clique`), using
 `U_{zu}² = [z ≠ u] / q` and `h_{zz} = 1` off the clique, and it converges to
 `!![M₂, M₁; M₁, (H / c)²]` (`gramHS_clique_tendsto`).
* `m 0 = 1` (`one_of_gramC`): the `(0, 0)` entry of the unweighted exterior Gram matrix is
 `‖W‖² = 1 - c_q²` at every finite field, and its limit is `(1 - c²) m 0`.
* `fourth` (`gram_m48_le`, `gram_fourth`): the `(1, 1)` entry of the limit of the two-matrix
 projection bound gives `m 48 + c² / (1 - c²) · m 38 ≤ b₀`, with `m 38 ≥ 0`; for the concrete
 matrices `b₀ = (H / c)²`, so `c² m 48 ≤ H²`, which is Lemma `lem:comm`.
* The side condition `(H / c)² ≤ b` of `GramTraceLimits` holds on every interval: by the
 secant bound and `m 0 = 1` on the first two (`sq_div_le_b_of_interval`), and by the ANOVA
 levels (`FinalSlotIdentification.anovaLevels_of_cubeTrace`) on the last one
 (`sq_div_le_b_of_hi_zero`).
* Reduction (`FinalResidualInput`, `main_of_residualInput`): `Paley.main` at `0.59395`, the
 Table 1 cascade (Rows 6–22) and Row 12 follow from chart cores, exterior trace limits
 (including `BT → m 2`), Gram trace limits with the concrete matrices, the exterior residual
 and, on the first interval, the two Jensen trace limits.

What is not proved here, and remains as hypotheses of `FinalResidualInput`:

* `ChartCore` itself, including the signed and tree source estimate `upper`
 (`thm:open`, `lem:marginal`, `lem:chart`).
* The trace limit `BT → m 2` (the cubic-overlap trace of `FinalSlotIdentification`).
* The trace limits of `ExteriorTraceLimits` and the remaining Gram trace limits
 (`hC`, `hD`, `hL`, `hM`), which identify slots of the chart vector with finite-field traces.
* The `7 × 7` exterior Gram block (`readGram a.exterior m`, Lemma `lem:sixgram` with the
 seventh vector `N`), which needs the identification of all its slots as pairings of one
 family of concrete vectors.
* The box bounds `small` and `long`, which concern slots that are not all identified with
 finite-field traces in this formalization.
* On the first interval, the Jensen trace limits `Y₁[1,1] → m 25` and `t₃ → m 22`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalResidualBridge

open Filter Finset Matrix Topology
open Paley.Spectral Paley.Tree Paley.Higher.Exterior

/-! ## The last cross entry at a finite field -/

section FiniteCross

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] (S : Finset (Option K))

local notation "p" => (Fintype.card K : ℝ)
local notation "n" => (S.card : ℝ)
local notation "f" => cliqueBias K S
local notation "h" => cliqueCorrH K S
local notation "C" => projConfR K
local notation "E" => (Sᶜ : Finset (Option K))
local notation "d" => biasSq S

/-- The vector `B = f_z f_u h_{zu}` of Lemma `lem:sixgram`, on ordered exterior pairs. -/
def pairB (t : Option K × Option K) : ℝ := f t.1 * f t.2 * h t.1 t.2

/-- The vector `C' = (n / √p) C_{zu} h_{zu} (f_z² + f_u²) / 2` of Lemma `lem:sixgram`. -/
def pairC' (t : Option K × Option K) : ℝ :=
  n / Real.sqrt p * C t.1 t.2 * h t.1 t.2 * ((d t.1 + d t.2) / 2)

/-- The vector `E' = (n / √p) C_{zu} f_z f_u (f_z² + f_u²) / 2` of Lemma `lem:sixgram`. -/
def pairE' (t : Option K × Option K) : ℝ :=
  n / Real.sqrt p * C t.1 t.2 * (f t.1 * f t.2) * ((d t.1 + d t.2) / 2)

variable {S}

/-- The cut cross pairing `AE'` is `BC'` minus the centering term `n⁻¹ ⟨1, E'⟩`, on the same
cut square `Ω_δ`. -/
theorem cross_bias_split (δ : ℝ) :
    cross S δ (fun z u => f z * f u) =
      (∑ t ∈ omega S δ, pairB S t * pairC' S t) / p -
        n⁻¹ * (∑ t ∈ omega S δ, pairE' S t) / p := by
  unfold cross
  rw [Finset.mul_sum, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [overlap, pairB, pairC', pairE']
  ring

theorem omega_subset (δ : ℝ) : omega S δ ⊆ E ×ˢ E := by
  unfold omega
  exact sdiff_subset

/-- An exterior row of `h²` has total at most `p / n`. -/
theorem sum_ext_corr_sq_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) {z : Option K}
    (hz : z ∉ S) : ∑ u ∈ E, h z u ^ 2 ≤ p / n :=
  (sum_le_univ_sum_of_nonneg fun u => sq_nonneg (h z u)).trans_eq
    (sum_cliqueCorrH_sq_eq hq hs hz)

theorem corr_symm (z u : Option K) : h z u = h u z := by
  simp only [cliqueCorrH, mul_comm]

/-- The squared norm of `C'` over the full exterior square is at most `p H₄`. -/
theorem sum_pairC'_sq_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    ∑ t ∈ E ×ˢ E, pairC' S t ^ 2 ≤ p * moment S 2 := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  have hr : (n / Real.sqrt p) ^ 2 = n ^ 2 / p := by rw [div_pow, Real.sq_sqrt hp.le]
  have row : (∑ z ∈ E, ∑ u ∈ E, d z ^ 2 * h z u ^ 2) ≤ (∑ z ∈ E, d z ^ 2) * (p / n) := by
    rw [Finset.sum_mul]
    refine sum_le_sum fun z hz => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_ext_corr_sq_le hq hs (mem_compl.mp hz)) (sq_nonneg _)
  have col : (∑ z ∈ E, ∑ u ∈ E, d u ^ 2 * h z u ^ 2) ≤ (∑ z ∈ E, d z ^ 2) * (p / n) := by
    rw [sum_comm]
    simpa only [corr_symm (S := S)] using row
  have hterm (z u : Option K) :
      pairC' S (z, u) ^ 2 ≤ n ^ 2 / p * ((d z ^ 2 * h z u ^ 2 + d u ^ 2 * h z u ^ 2) / 2) := by
    have hC : C z u ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (conf_abs_le hq z u) 2
    have he : pairC' S (z, u) ^ 2 =
        (n / Real.sqrt p) ^ 2 * C z u ^ 2 * (h z u ^ 2 * ((d z + d u) / 2) ^ 2) := by
      simp only [pairC']
      ring
    have hamgm : ((d z + d u) / 2) ^ 2 ≤ (d z ^ 2 + d u ^ 2) / 2 := by
      nlinarith [sq_nonneg (d z - d u)]
    rw [he, hr]
    have h1 : 0 ≤ n ^ 2 / p := by positivity
    calc n ^ 2 / p * C z u ^ 2 * (h z u ^ 2 * ((d z + d u) / 2) ^ 2)
        ≤ n ^ 2 / p * 1 * (h z u ^ 2 * ((d z ^ 2 + d u ^ 2) / 2)) := by
          gcongr
      _ = _ := by ring
  rw [sum_product]
  calc ∑ z ∈ E, ∑ u ∈ E, pairC' S (z, u) ^ 2
      ≤ ∑ z ∈ E, ∑ u ∈ E, n ^ 2 / p * ((d z ^ 2 * h z u ^ 2 + d u ^ 2 * h z u ^ 2) / 2) :=
        sum_le_sum fun z _ => sum_le_sum fun u _ => hterm z u
    _ = n ^ 2 / p / 2 * ((∑ z ∈ E, ∑ u ∈ E, d z ^ 2 * h z u ^ 2) +
          ∑ z ∈ E, ∑ u ∈ E, d u ^ 2 * h z u ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine sum_congr rfl fun z _ => sum_congr rfl fun u _ => ?_
        ring
    _ ≤ n ^ 2 / p / 2 * ((∑ z ∈ E, d z ^ 2) * (p / n) + (∑ z ∈ E, d z ^ 2) * (p / n)) := by
        gcongr
    _ = p * moment S 2 := by
        unfold moment
        field_simp
        ring

/-- The squared norm of `B` over the full exterior square is `p · BB`. -/
theorem sum_pairB_sq (hp : 0 < (Fintype.card K : ℝ)) :
    ∑ t ∈ E ×ˢ E, pairB S t ^ 2 = p * BB S := by
  rw [sum_product, BB, mul_div_cancel₀ _ hp.ne']
  rfl

/-- `|⟨B, C'⟩_{Ω_δ}| ≤ H₄ / (n / √p)`, by Cauchy–Schwarz, `BB ≤ H₄ / (n / √p)²` and
`C'C' ≤ H₄`. -/
theorem abs_sum_pairB_pairC'_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) (δ : ℝ) :
    |(∑ t ∈ omega S δ, pairB S t * pairC' S t) / p| ≤ moment S 2 / (n / Real.sqrt p) := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  have hr : 0 < n / Real.sqrt p := div_pos hn (Real.sqrt_pos.mpr hp)
  have hH : 0 ≤ moment S 2 := FinalCliqueChartBridge.moment_nonneg hq 2
  have hBB : (n / Real.sqrt p) ^ 2 * BB S ≤ moment S 2 := BB_le hq hs
  have hBB0 : 0 ≤ BB S := FinalCliqueChartBridge.BB_nonneg S
  have hsub := omega_subset (S := S) δ
  have hb : ∑ t ∈ omega S δ, pairB S t ^ 2 ≤ p * BB S :=
    (sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => sq_nonneg _).trans_eq (sum_pairB_sq hp)
  have hc : ∑ t ∈ omega S δ, pairC' S t ^ 2 ≤ p * moment S 2 :=
    (sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => sq_nonneg _).trans
      (sum_pairC'_sq_le hq hs)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (omega S δ) (pairB S) (pairC' S)
  refine abs_le_of_sq_le_sq ?_ (div_nonneg hH hr.le)
  have hbb : BB S ≤ moment S 2 / (n / Real.sqrt p) ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hBB
  calc ((∑ t ∈ omega S δ, pairB S t * pairC' S t) / p) ^ 2
      = (∑ t ∈ omega S δ, pairB S t * pairC' S t) ^ 2 / p ^ 2 := by rw [div_pow]
    _ ≤ (p * BB S) * (p * moment S 2) / p ^ 2 := by
        gcongr
        exact hcs.trans (mul_le_mul hb hc (sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity))
    _ = BB S * moment S 2 := by field_simp
    _ ≤ moment S 2 / (n / Real.sqrt p) ^ 2 * moment S 2 := by gcongr
    _ = (moment S 2 / (n / Real.sqrt p)) ^ 2 := by ring

/-- The exterior total of the squared bias is at most `p / n`. -/
theorem sum_biasSq_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) : ∑ z ∈ E, d z ≤ p / n := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  have h1 : moment S 1 ≤ 1 := by
    rw [moment_one hq hs hc]
    linarith [sq_nonneg (cliqueCp S)]
  have he : ∑ z ∈ E, d z = p / n * moment S 1 := by
    unfold moment
    simp only [pow_one]
    field_simp
  rw [he]
  exact mul_le_of_le_one_right (by positivity) h1

/-- The centering term of the cut cross pairing is small:
`(n⁻¹ ⟨1, E'⟩_{Ω_δ} / p)² ≤ (p + 1) / n³`. -/
theorem sq_centering_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (δ : ℝ) :
    (n⁻¹ * (∑ t ∈ omega S δ, pairE' S t) / p) ^ 2 ≤ (p + 1) / n ^ 3 := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  set r := n / Real.sqrt p with hr_def
  have hr : 0 < r := div_pos hn (Real.sqrt_pos.mpr hp)
  have hr2 : r ^ 2 = n ^ 2 / p := by rw [hr_def, div_pow, Real.sq_sqrt hp.le]
  set A := ∑ z ∈ E, |f z|
  set B := ∑ z ∈ E, |f z| * d z
  set D := ∑ z ∈ E, d z
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have hB0 : 0 ≤ B := sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hD : D ≤ p / n := sum_biasSq_le hq hs hc
  have hBD : B ≤ D := sum_le_sum fun z _ =>
    mul_le_of_le_one_left (sq_nonneg _) (bias_abs_le hq S z)
  have hE : ((Sᶜ).card : ℝ) ≤ p + 1 := by
    have := Finset.card_le_univ (Sᶜ)
    rw [Fintype.card_option] at this
    exact_mod_cast this
  have hA : A ^ 2 ≤ (p + 1) * D := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun z => |f z|)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hE (sum_nonneg fun _ _ => sq_nonneg _))
  -- the absolute total of `E'` over the full exterior square
  have hterm (z u : Option K) :
      |pairE' S (z, u)| ≤ r * ((|f z| * (|f u| * d u) + |f u| * (|f z| * d z)) / 2) := by
    have hC := conf_abs_le hq z u
    have hdz : 0 ≤ d z := sq_nonneg _
    have hdu : 0 ≤ d u := sq_nonneg _
    simp only [pairE']
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hr,
      abs_of_nonneg (by positivity : 0 ≤ (d z + d u) / 2)]
    calc r * |C z u| * (|f z| * |f u|) * ((d z + d u) / 2)
        ≤ r * 1 * (|f z| * |f u|) * ((d z + d u) / 2) := by gcongr
      _ = _ := by ring
  have htot : |∑ t ∈ omega S δ, pairE' S t| ≤ r * (A * B) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (omega_subset δ)
      fun t _ _ => abs_nonneg _).trans ?_
    rw [sum_product]
    refine (sum_le_sum fun z _ => sum_le_sum fun u _ => hterm z u).trans_eq ?_
    have e1 : ∑ z ∈ E, |f z| * ∑ u ∈ E, |f u| * d u = A * B := (Finset.sum_mul _ _ _).symm
    have e2 : ∑ z ∈ E, ∑ u ∈ E, |f u| * (|f z| * d z) = A * B := by
      rw [Finset.sum_comm, Finset.sum_mul_sum]
    simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [e1, e2]
    ring
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (∑ t ∈ omega S δ, pairE' S t) ^ 2 ≤ r ^ 2 * ((p + 1) * D * D ^ 2) := by
    rw [← sq_abs]
    calc |∑ t ∈ omega S δ, pairE' S t| ^ 2 ≤ (r * (A * B)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) htot 2
      _ = r ^ 2 * (A ^ 2 * B ^ 2) := by ring
      _ ≤ r ^ 2 * ((p + 1) * D * D ^ 2) := by
          gcongr
  calc (n⁻¹ * (∑ t ∈ omega S δ, pairE' S t) / p) ^ 2
      = (∑ t ∈ omega S δ, pairE' S t) ^ 2 / (n ^ 2 * p ^ 2) := by
        field_simp
    _ ≤ r ^ 2 * ((p + 1) * D * D ^ 2) / (n ^ 2 * p ^ 2) := by gcongr
    _ ≤ r ^ 2 * ((p + 1) * (p / n) * (p / n) ^ 2) / (n ^ 2 * p ^ 2) := by gcongr
    _ = (p + 1) / n ^ 3 := by
        rw [hr2]
        field_simp

/-- **The last cross entry at a finite field.**
For every clique `S` and every cutoff `δ`, the cut cross pairing `AE'` with the bias product
(slot `T₀ - c H₆`) obeys `|AE'| ≤ H₄ / (n / √p) + √((p + 1) / n³)`. -/
theorem abs_cross_bias_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (δ : ℝ) :
    |cross S δ (fun z u => f z * f u)| ≤
      moment S 2 / (n / Real.sqrt p) + Real.sqrt ((p + 1) / n ^ 3) := by
  rw [cross_bias_split]
  refine (abs_sub _ _).trans (add_le_add (abs_sum_pairB_pairC'_le hq hs δ) ?_)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_centering_le hq hs hc δ)

end FiniteCross

/-! ## The two concrete matrices of Lemma `lem:twomatrix` -/

section TwoMatrices

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] (S : Finset (Option K))

local notation "p" => (Fintype.card K : ℝ)
local notation "n" => (S.card : ℝ)
local notation "f" => cliqueBias K S
local notation "h" => cliqueCorrH K S
local notation "C" => projConfR K
local notation "E" => (Sᶜ : Finset (Option K))
local notation "d" => biasSq S

/-- The matrix `𝓑 = U ∘ B` on the exterior, with `B_{zu} = f_z f_u h_{zu}`. -/
def cliqueBMat : Matrix ↥(Sᶜ) ↥(Sᶜ) ℝ :=
  Matrix.of fun z u => projU K z.val u.val * (f z.val * f u.val * h z.val u.val)

/-- The matrix `𝓓 = U ∘ D` on the exterior, with `D_{zu} = f_z² f_u²`. -/
def cliqueDMat : Matrix ↥(Sᶜ) ↥(Sᶜ) ℝ :=
  Matrix.of fun z u => projU K z.val u.val * (d z.val * d u.val)

variable {S}

theorem projU_sq (hq : Fintype.card K % 4 = 1) (z u : Option K) :
    projU K z u ^ 2 = (if z = u then 0 else 1) / p := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  simp only [projU, Matrix.smul_apply, smul_eq_mul, mul_pow, div_pow, one_pow,
    Real.sq_sqrt hp]
  by_cases hzu : z = u
  · simp [hzu, projConfR_diag hq]
  · simp [hzu, projConfR_sq_eq_one_of_ne hq hzu]

/-- A Hilbert–Schmidt sum with the squared kernel of `U` deletes the diagonal and divides by
`p`. -/
theorem sum_ext_projU_sq_mul (hq : Fintype.card K % 4 = 1) (X : Option K → Option K → ℝ) :
    ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ), projU K z u ^ 2 * X z u =
      (∑ z ∈ E, ∑ u ∈ E, X z u - ∑ z ∈ E, X z z) / p := by
  have h1 (z : Option K) : ∑ u : ↥(Sᶜ), projU K z u ^ 2 * X z u =
      ∑ u ∈ E, projU K z u ^ 2 * X z u :=
    Finset.sum_coe_sort _ (fun u => projU K z u ^ 2 * X z u)
  simp_rw [h1]
  rw [Finset.sum_coe_sort (Sᶜ) (fun z => ∑ u ∈ E, projU K z u ^ 2 * X z u), sub_div,
    Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have e (u : Option K) : projU K z u ^ 2 * X z u = X z u / p - if z = u then X z u / p else 0 := by
    rw [projU_sq hq]
    split_ifs <;> ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left_of_eq_true _ _ (eq_true hz),
    Finset.sum_div]

/-- The exterior diagonal of `h` is one. -/
theorem corr_self_of_not_mem (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) {z : Option K}
    (hz : z ∉ S) : h z z = 1 := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  rw [cliqueCorrH, Finset.sum_congr rfl fun a ha => by
    rw [← sq, projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem ha hz).symm],
    Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn.ne']

theorem sum_cliqueBMat_sq (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ), cliqueBMat S z u ^ 2 = BB S - moment S 2 / n := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  have e (z u : ↥(Sᶜ)) : cliqueBMat S z u ^ 2 =
      projU K z u ^ 2 * (f z * f u * h z u) ^ 2 := by
    simp only [cliqueBMat, of_apply]
    ring
  simp_rw [e]
  rw [sum_ext_projU_sq_mul hq (fun z u => (f z * f u * h z u) ^ 2)]
  have hd : ∑ z ∈ E, (f z * f z * h z z) ^ 2 = ∑ z ∈ E, d z ^ 2 :=
    Finset.sum_congr rfl fun z hz => by
      rw [corr_self_of_not_mem hq hs (mem_compl.mp hz), biasSq]
      ring
  rw [hd, BB, moment]
  field_simp

theorem sum_cliqueBMat_mul_cliqueDMat (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ), cliqueBMat S z u * cliqueDMat S z u = BD S - moment S 3 / n := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  have e (z u : ↥(Sᶜ)) : cliqueBMat S z u * cliqueDMat S z u =
      projU K z u ^ 2 * (f z * f u * h z u * (d z * d u)) := by
    simp only [cliqueBMat, cliqueDMat, of_apply]
    ring
  simp_rw [e]
  rw [sum_ext_projU_sq_mul hq (fun z u => f z * f u * h z u * (d z * d u))]
  have hd : ∑ z ∈ E, f z * f z * h z z * (d z * d z) = ∑ z ∈ E, d z ^ 3 :=
    Finset.sum_congr rfl fun z hz => by
      rw [corr_self_of_not_mem hq hs (mem_compl.mp hz), biasSq]
      ring
  rw [hd, BD, moment]
  field_simp

theorem sum_cliqueDMat_sq (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    ∑ z : ↥(Sᶜ), ∑ u : ↥(Sᶜ), cliqueDMat S z u ^ 2 =
      (moment S 2 / (n / Real.sqrt p)) ^ 2 - moment S 4 / n := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  have e (z u : ↥(Sᶜ)) : cliqueDMat S z u ^ 2 = projU K z u ^ 2 * (d z ^ 2 * d u ^ 2) := by
    simp only [cliqueDMat, of_apply]
    ring
  simp_rw [e]
  rw [sum_ext_projU_sq_mul hq (fun z u => d z ^ 2 * d u ^ 2)]
  have hd : ∑ z ∈ E, d z ^ 2 * d z ^ 2 = ∑ z ∈ E, d z ^ 4 :=
    Finset.sum_congr rfl fun z _ => by ring
  have hsq : ∑ z ∈ E, ∑ u ∈ E, d z ^ 2 * d u ^ 2 = (∑ z ∈ E, d z ^ 2) ^ 2 := by
    rw [sq (Finset.sum _ _), Finset.sum_mul_sum]
  rw [hd, hsq, moment, moment, div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt hp.le]
  field_simp

/-- The Hilbert–Schmidt Gram of the two concrete matrices, exactly: the traces `BB`, `BD` and
`(H₄ / (n / √p))²` of Lemma `lem:sixgram`, less the diagonal deletions `H₄ / n`, `H₆ / n`,
`H₈ / n`. -/
theorem gramHS_clique (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    gramHS (cliqueBMat S) (cliqueDMat S) =
      !![BB S - moment S 2 / n, BD S - moment S 3 / n;
        BD S - moment S 3 / n, (moment S 2 / (n / Real.sqrt p)) ^ 2 - moment S 4 / n] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [gramHS] using sum_cliqueBMat_sq hq hs
  · simpa [gramHS] using sum_cliqueBMat_mul_cliqueDMat hq hs
  · simpa [gramHS] using sum_cliqueBMat_mul_cliqueDMat hq hs
  · simpa [gramHS] using sum_cliqueDMat_sq hq hs

end TwoMatrices

/-! ## Limits along a family of cliques -/

section Limits

open FinalCliqueChartBridge FinalSlotIdentification FinalAssembly

variable {a : Replay} {m : Fin 64 → ℝ} (e : ExteriorTraceLimits a m)
include e

/-- The centering error `(p + 1) / n³ = (1 / n) (√p / n)² + (1 / n)³` tends to zero. -/
theorem centering_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => ((Fintype.card (e.K i) : ℝ) + 1) / ((e.S i).card : ℝ) ^ 3) e.l (𝓝 0) := by
  have h := (e.hx.mul ((sqrt_div_card_tendsto e hc).pow 2)).add (e.hx.pow 3)
  rw [zero_mul, zero_add, zero_pow three_ne_zero] at h
  refine h.congr fun i => ?_
  have hn : 0 < ((e.S i).card : ℝ) := Nat.cast_pos.mpr (e.nonempty i).card_pos
  have hp : (0 : ℝ) ≤ Fintype.card (e.K i) := Nat.cast_nonneg _
  rw [div_pow, Real.sq_sqrt hp]
  field_simp

/-- **`LowBounds.cross` from the exterior trace limits** (`|T₀ - c H₆| ≤ H / c`): the slot
`m 11 - c m 9` is the limit of the cut cross pairing `AE'` with the bias product, which obeys
`abs_cross_bias_le` at every finite field. -/
theorem cross_le (hc : 0 < (a.q.c : ℝ)) :
    |m 11 - (a.q.c : ℝ) * m 9| ≤ m 1 / (a.q.c : ℝ) := by
  have hb := (e.hH.div e.hr hc.ne').add ((centering_tendsto e hc).sqrt)
  rw [Real.sqrt_zero, add_zero] at hb
  exact le_of_tendsto_of_tendsto' e.hae.abs hb fun i =>
    abs_cross_bias_le (e.hq i) (e.nonempty i) (e.hcl i) (e.δ i)

/-- **The Hilbert–Schmidt Gram of the two concrete matrices** converges to
`!![M₂, M₁; M₁, (H / c)²]`: the left side of Lemma `lem:twomatrix`, with the diagonal deletion
costing `o(1)`. -/
theorem gramHS_clique_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => gramHS (cliqueBMat (e.S i)) (cliqueDMat (e.S i))) e.l
      (𝓝 !![m 8, m 7; m 7, (m 1 / (a.q.c : ℝ)) ^ 2]) := by
  have hfun : (fun i => gramHS (cliqueBMat (e.S i)) (cliqueDMat (e.S i))) = fun i =>
      !![BB (e.S i) - moment (e.S i) 2 / ((e.S i).card : ℝ),
        BD (e.S i) - moment (e.S i) 3 / ((e.S i).card : ℝ);
        BD (e.S i) - moment (e.S i) 3 / ((e.S i).card : ℝ),
        (moment (e.S i) 2 / (((e.S i).card : ℝ) / Real.sqrt (Fintype.card (e.K i)))) ^ 2 -
          moment (e.S i) 4 / ((e.S i).card : ℝ)] :=
    funext fun i => gramHS_clique (e.hq i) (e.nonempty i)
  have h00 : Tendsto (fun i => BB (e.S i) - moment (e.S i) 2 / ((e.S i).card : ℝ)) e.l
      (𝓝 (m 8)) := by
    have h := e.h₂.sub (e.hH.mul e.hx)
    rw [mul_zero, sub_zero] at h
    exact h.congr fun i => by rw [div_eq_mul_inv]
  have h01 : Tendsto (fun i => BD (e.S i) - moment (e.S i) 3 / ((e.S i).card : ℝ)) e.l
      (𝓝 (m 7)) := by
    have h := e.h₁.sub (e.h₆.mul e.hx)
    rw [mul_zero, sub_zero] at h
    exact h.congr fun i => by rw [div_eq_mul_inv]
  have h11 : Tendsto (fun i =>
      (moment (e.S i) 2 / (((e.S i).card : ℝ) / Real.sqrt (Fintype.card (e.K i)))) ^ 2 -
        moment (e.S i) 4 / ((e.S i).card : ℝ)) e.l (𝓝 ((m 1 / (a.q.c : ℝ)) ^ 2)) := by
    have h := ((e.hH.div e.hr hc.ne').pow 2).sub (e.h₈.mul e.hx)
    rw [mul_zero, sub_zero] at h
    exact h.congr fun i => by rw [Pi.div_apply, div_eq_mul_inv (moment (e.S i) 4)]
  rw [hfun]
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · simpa using h00
  · simpa using h01
  · simpa using h01
  · simpa using h11

end Limits

/-! ## The Gram trace limits: normalization and the fourth weighted moment -/

section GramLimits

open FinalCliqueChartBridge FinalSlotIdentification FinalAssembly

variable {a : Replay} {m : Fin 64 → ℝ} {e : ExteriorTraceLimits a m}

/-- **The normalization `m 0 = 1`** from the unweighted exterior Gram limit: the `(0, 0)`
entry of `gramCStar` is `‖W‖² = 1 - c_p²` at every finite field, and its limit is
`(1 - c²) m 0`. -/
theorem one_of_gramC (hc1 : 1 - (a.q.c : ℝ) ^ 2 ≠ 0) (f u v : ∀ i, ↥((e.S i)ᶜ) → ℝ)
    (hC : Tendsto (fun i => gramCStar univ (f i) (extProjW (e.S i)) (u i) (v i)) e.l
      (𝓝 (gramC a.q.c (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13)))) :
    m 0 = 1 := by
  have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hC 0) 0
  have hfin (i : e.ι) : gramCStar univ (f i) (extProjW (e.S i)) (u i) (v i) 0 0 =
      1 - cliqueCp (e.S i) ^ 2 := by
    rw [← extProjW_norm (e.hq i) (e.hcl i) (e.nonempty i)]
    simp [gramCStar, Matrix.sum_apply, exteriorGramRow, dotProduct]
  have h2 : Tendsto (fun i => gramCStar univ (f i) (extProjW (e.S i)) (u i) (v i) 0 0)
      e.l (𝓝 (1 - (a.q.c : ℝ) ^ 2)) :=
    ((e.cliqueCp_tendsto.pow 2).const_sub 1).congr fun i => (hfin i).symm
  have hu := tendsto_nhds_unique h h2
  simp only [gramC, of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one] at hu
  exact mul_left_cancel₀ hc1 (by rw [hu, mul_one])

/-- `m 0 = 1` from `GramTraceLimits`. -/
theorem gram_one (g : GramTraceLimits a m e) (hc1 : 1 - (a.q.c : ℝ) ^ 2 ≠ 0) : m 0 = 1 :=
  one_of_gramC hc1 g.f g.u g.v g.hC

/-- The `(1, 1)` entry of the two-matrix projection bound in the limit:
`(XX₄)₀₀ = m 48 ≤ b₀`. -/
theorem gram_m48_le (g : GramTraceLimits a m e) (hc1 : (a.q.c : ℝ) ^ 2 < 1) : m 48 ≤ g.b₀ := by
  have hc1' : 1 - (a.q.c : ℝ) ^ 2 ≠ 0 := (sub_pos.mpr hc1).ne'
  have hk := (e.cliqueCp_tendsto.pow 2).div ((e.cliqueCp_tendsto.pow 2).const_sub 1) hc1'
  have hX := g.hHS.sub (g.hL.add (hk.smul g.hM))
  have h11 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hX 1) 1
  have hpos := ge_of_tendsto' h11 fun i =>
    (projU_two_matrix_projection_bound (e.hq i) (e.hcl i) (e.nonempty i) (g.B i)
      (g.D i)).diag_nonneg (i := 1)
  simp at hpos
  have hk0 : 0 ≤ (a.q.c : ℝ) ^ 2 / (1 - (a.q.c : ℝ) ^ 2) :=
    div_nonneg (sq_nonneg _) (sub_pos.mpr hc1).le
  nlinarith [mul_nonneg hk0 g.square]

/-- **`LowBounds.fourth` (Lemma `lem:comm`)** from the Gram trace limits, once the last
Hilbert–Schmidt diagonal `b₀` is at most `(H / c)²`. -/
theorem gram_fourth (g : GramTraceLimits a m e) (hc : 0 < (a.q.c : ℝ)) (hc1 : (a.q.c : ℝ) ^ 2 < 1)
    (hb : g.b₀ ≤ (m 1 / (a.q.c : ℝ)) ^ 2) : (a.q.c : ℝ) ^ 2 * m 48 ≤ m 1 ^ 2 := by
  have h := (gram_m48_le g hc1).trans hb
  calc (a.q.c : ℝ) ^ 2 * m 48 ≤ (a.q.c : ℝ) ^ 2 * (m 1 / (a.q.c : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = m 1 ^ 2 := by field_simp

end GramLimits

/-! ## Gram trace limits with the concrete clique matrices -/

section Concrete

open FinalCliqueChartBridge FinalSlotIdentification FinalAssembly

/-- `GramTraceLimits` with the two matrices of Lemma `lem:twomatrix` fixed to the concrete
clique matrices `𝓑 = U ∘ B` and `𝓓 = U ∘ D`.
The Hilbert–Schmidt limit `hHS` and the last diagonal `b₀ = (H / c)²` are then derived
(`gramHS_clique_tendsto`), and the slots `34, 46, 48, 28, 30, 38` are the limits of the
two-matrix images of the actual samples `√(n / p) s_j`. -/
structure CliqueGramLimits (a : Replay) (m : Fin 64 → ℝ) (e : ExteriorTraceLimits a m) where
  f : ∀ i, ↥((e.S i)ᶜ) → ℝ
  u : ∀ i, ↥((e.S i)ᶜ) → ℝ
  v : ∀ i, ↥((e.S i)ᶜ) → ℝ
  hf : ∀ i z, f i z ^ 2 ≤ 1
  hC : Tendsto (fun i => gramCStar univ (f i) (extProjW (e.S i)) (u i) (v i)) e.l
    (𝓝 (gramC a.q.c (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13)))
  hD : Tendsto (fun i => gramDStar univ (f i) (extProjW (e.S i)) (u i) (v i)) e.l
    (𝓝 (gramD a.q.c (m 1) (m 9) (m 55) (m 10) (m 11) (m 25) (m 26) (m 27) (m 36) (m 37)))
  hL : Tendsto (fun i => sampleMean (fun j =>
    let L := twoImages (cliqueBMat (e.S i)) (cliqueDMat (e.S i)) (extSample (e.S i) j)
    Lᵀ * L)) e.l (𝓝 !![m 34, m 46; m 46, m 48])
  hM : Tendsto (fun i =>
    let M := sampleMean (fun j =>
      twoImages (cliqueBMat (e.S i)) (cliqueDMat (e.S i)) (extSample (e.S i) j))
    Mᵀ * M) e.l (𝓝 !![m 28, m 30; m 30, m 38])

namespace CliqueGramLimits

variable {a : Replay} {m : Fin 64 → ℝ} {e : ExteriorTraceLimits a m}

/-- The `GramTraceLimits` of `FinalSlotIdentification`, with `B`, `D` concrete, `b₀ = (H / c)²`
and `hHS` derived. -/
def toGramTraceLimits (g : CliqueGramLimits a m e) (hc : 0 < (a.q.c : ℝ))
    (hb : (m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b m) : GramTraceLimits a m e where
  f := g.f
  u := g.u
  v := g.v
  hf := g.hf
  B i := cliqueBMat (e.S i)
  D i := cliqueDMat (e.S i)
  b₀ := (m 1 / (a.q.c : ℝ)) ^ 2
  hb := hb
  hC := g.hC
  hD := g.hD
  hHS := gramHS_clique_tendsto e hc
  hL := g.hL
  hM := g.hM

/-- `m 0 = 1`. -/
theorem one (g : CliqueGramLimits a m e) (hc1 : 1 - (a.q.c : ℝ) ^ 2 ≠ 0) : m 0 = 1 :=
  one_of_gramC hc1 g.f g.u g.v g.hC

/-- `LowBounds.fourth` (Lemma `lem:comm`): `c² (XX₄)₀₀ ≤ H²`. -/
theorem fourth (g : CliqueGramLimits a m e) (hc : 0 < (a.q.c : ℝ)) (hc1 : (a.q.c : ℝ) ^ 2 < 1)
    (hb : (m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b m) : (a.q.c : ℝ) ^ 2 * m 48 ≤ m 1 ^ 2 :=
  gram_fourth (g.toGramTraceLimits hc hb) hc hc1 le_rfl

end CliqueGramLimits

/-- The side condition `(H / c)² ≤ b` of `GramTraceLimits` on a bounded interval, from the
secant bound and `m 0 = 1`. -/
theorem sq_div_le_b_of_interval (a : Replay) (m : Fin 64 → ℝ) (hhi : (a.hi : ℝ) ≠ 0)
    (hone : m 0 = 1) (hc : 0 < (a.q.c : ℝ)) (hl : (a.lo : ℝ) ≤ m 1) (hu : m 1 ≤ a.hi) :
    (m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b m := by
  rw [Replay.b, hone, div_pow]
  exact intervalBound_secant hc hhi hl hu _

/-- The side condition on the last, unbounded interval: `b = M₁`, and `(H / c)² ≤ M₁` by the
ANOVA levels. -/
theorem sq_div_le_b_of_hi_zero (a : Replay) (m : Fin 64 → ℝ) (hhi : (a.hi : ℝ) = 0)
    (hJ : (m 1 / (a.q.c : ℝ)) ^ 2 ≤ m 7) : (m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b m := by
  rw [Replay.b, intervalBound, ite_eq_left_of_eq_true _ _ (eq_true hhi)]
  exact hJ

end Concrete

/-! ## The leaner reduction to `Paley.main` -/

section Reduction

open FinalCliqueChartBridge FinalSlotIdentification FinalAssembly SignedChainBridge

/-- What remains of `SlotResidual` once `m 0 = 1` comes from the Gram trace limits: the
`7 × 7` exterior Gram block and the two box bounds. -/
structure ExteriorResidual (a : Replay) (m : Fin 64 → ℝ) (l : Fin 25 → ℝ) : Prop where
  gram : (readGram a.exterior m).PosSemidef
  small : ∀ i : Fin 64, 7 ≤ i.val → i.val < 56 → |m i| ≤ 4
  long : ∀ i, |l i| ≤ 4

/-- What remains of `LowSlotResidual` once `cross` comes from the exterior trace limits and
`fourth` from the concrete Gram trace limits: the identification of slots 25 and 22 as the
limits of the conditional Jensen traces `Y₁[1,1]` and `t₃`. -/
structure LowJensenTraces (a : Replay) (m : Fin 64 → ℝ) (e : ExteriorTraceLimits a m) :
    Prop where
  hY : Tendsto (fun i => Exterior.Y₁₁ (e.S i)) e.l (𝓝 (m 25))
  hT : Tendsto (fun i => t₃ (e.S i)) e.l (𝓝 (m 22))

/-- A chart core together with one family of cliques whose exterior traces converge to the
slots of `m`, the cubic-overlap trace limit `BT → m 2`, the concrete Gram trace limits, the
exterior residual, and the interval-specific residual `B`.
Compared with `FinalSlotIdentification.SlotChartState`, the matrices `B, D`, the diagonal
`b₀`, the Hilbert–Schmidt limit, `m 0 = 1`, `LowResidual.cross` and `LowResidual.fourth` are
not asked for. -/
structure ResidualChartState (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (B : (m : Fin 64 → ℝ) → ExteriorTraceLimits a m → Prop) extends ChartCore a p H where
  ext : ExteriorTraceLimits a m
  hBT : Tendsto (fun i => cubeTrace (ext.S i)) ext.l (𝓝 (m 2))
  grams : CliqueGramLimits a m ext
  residual : ExteriorResidual a m l
  extra : B m ext

namespace ResidualChartState

variable {a : Replay} {p : Mega9OuterParams} {H : ℝ}
  {B : (m : Fin 64 → ℝ) → ExteriorTraceLimits a m → Prop}

/-- The `SlotChartState` of `FinalSlotIdentification`, given the side condition
`(H / c)² ≤ b`. -/
def toSlotChartState {B' : (m : Fin 64 → ℝ) → ExteriorTraceLimits a m → Prop}
    (u : ResidualChartState a p H B) (hc : 0 < (a.q.c : ℝ)) (hc1 : 1 - (a.q.c : ℝ) ^ 2 ≠ 0)
    (hb : (u.m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b u.m) (hB : B' u.m u.ext) : SlotChartState a p H B' :=
  { u.toChartCore with
    ext := u.ext
    hBT := u.hBT
    grams := u.grams.toGramTraceLimits hc hb
    residual := ⟨u.grams.one hc1, u.residual.gram, u.residual.small, u.residual.long⟩
    extra := hB }

end ResidualChartState

variable {H : ℝ}

theorem low_c_pos : (0 : ℝ) < (low.q.c : ℝ) := by rw [low_c]; norm_num

theorem low_c_ne : 1 - (low.q.c : ℝ) ^ 2 ≠ 0 := by rw [low_c]; norm_num

theorem mid_c_pos : (0 : ℝ) < (mid.q.c : ℝ) := by rw [mid_c]; norm_num

theorem mid_c_ne : 1 - (mid.q.c : ℝ) ^ 2 ≠ 0 := by rw [mid_c]; norm_num

theorem high_c_pos : (0 : ℝ) < (high.q.c : ℝ) := by rw [high_c]; norm_num

theorem high_c_ne : 1 - (high.q.c : ℝ) ^ 2 ≠ 0 := by rw [high_c]; norm_num

/-- `LowSlotResidual` on the first interval: `cross` from the exterior trace limits, `fourth`
from the concrete Gram trace limits, and the two Jensen traces. -/
theorem lowSlotResidual {m : Fin 64 → ℝ} (e : ExteriorTraceLimits low m)
    (g : CliqueGramLimits low m e) (hb : (m 1 / (low.q.c : ℝ)) ^ 2 ≤ low.b m)
    (j : LowJensenTraces low m e) : LowSlotResidual low m e where
  cross := by
    have h := cross_le e low_c_pos
    rwa [low_c] at h
  fourth := by
    have h := g.fourth low_c_pos (by rw [low_c]; norm_num) hb
    rwa [low_c] at h
  hY := j.hY
  hT := j.hT

/-- The first-interval slot state. -/
def ResidualChartState.toLowSlot (u : ResidualChartState low finalLow H (LowJensenTraces low))
    (hH : H ∈ Set.Icc 0 (161 / 100000)) :
    SlotChartState low finalLow H (LowSlotResidual low) :=
  have hb : (u.m 1 / (low.q.c : ℝ)) ^ 2 ≤ low.b u.m :=
    sq_div_le_b_of_interval low u.m (by rw [low_hi]; norm_num) (u.grams.one low_c_ne) low_c_pos
      (by rw [low_lo, u.atH]; exact hH.1) (by rw [low_hi, u.atH]; exact hH.2)
  u.toSlotChartState low_c_pos low_c_ne hb (lowSlotResidual u.ext u.grams hb u.extra)

/-- The middle-interval slot state. -/
def ResidualChartState.toMidSlot (u : ResidualChartState mid finalMid H (NoResidual mid))
    (hH : H ∈ Set.Icc (161 / 100000) (6 / 1000)) :
    SlotChartState mid finalMid H (NoResidual mid) :=
  u.toSlotChartState mid_c_pos mid_c_ne
    (sq_div_le_b_of_interval mid u.m (by rw [mid_hi]; norm_num) (u.grams.one mid_c_ne) mid_c_pos
      (by rw [mid_lo, u.atH]; exact hH.1) (by rw [mid_hi, u.atH]; exact hH.2)) trivial

/-- The high-interval slot state; the side condition comes from the ANOVA levels. -/
def ResidualChartState.toHighSlot (u : ResidualChartState high finalHigh H (NoResidual high)) :
    SlotChartState high finalHigh H (NoResidual high) :=
  u.toSlotChartState high_c_pos high_c_ne
    (sq_div_le_b_of_hi_zero high u.m (by rw [high_hi]; norm_num)
      (anovaLevels_of_cubeTrace u.ext high_c_pos u.hBT).jensen) trivial

/-- The leaner input for the `0.59395` bound.
On each interval it asks for a `ResidualChartState`: the chart core of `FinalAssembly.State`,
one family of finite-field cliques whose exterior traces (including `BT → m 2`) converge to
the slots of `m`, the Gram trace limits with the concrete clique matrices `𝓑, 𝓓`, the
`7 × 7` exterior Gram block, the box bounds, and on the first interval the two Jensen traces.
Compared with `FinalSlotInput`, the normalization `m 0 = 1`, `LowResidual.cross`,
`LowResidual.fourth`, the two matrices `B, D`, the diagonal `b₀`, its side condition and the
Hilbert–Schmidt limit are not asked for. -/
structure FinalResidualInput : Prop where
  low : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (ResidualChartState FinalAssembly.low finalLow H
      (LowJensenTraces FinalAssembly.low))
  mid : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty (ResidualChartState FinalAssembly.mid finalMid H (NoResidual FinalAssembly.mid))
  high : ∀ {Hr : ℝ}, LimitingCliqueLaw (2969 / 5000) Hr →
    6 / 1000 ≤ Hr →
    Nonempty (ResidualChartState FinalAssembly.high finalHigh Hr
      (NoResidual FinalAssembly.high))

/-- The leaner input implies the streamlined input of `FinalSlotIdentification`. -/
theorem FinalResidualInput.toSlotInput (h : FinalResidualInput) : FinalSlotInput where
  low hlim hH := (h.low hlim hH).map fun u => u.toLowSlot hH
  mid hlim hH := (h.mid hlim hH).map fun u => u.toMidSlot hH
  high hlim hH := (h.high hlim hH).map fun u => u.toHighSlot

/-- `paleyCliqueConst < 0.59395` from the leaner input. -/
theorem cliqueBound_c59395_of_residualInput (h : FinalResidualInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_slotInput h.toSlotInput

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from the leaner input. -/
theorem main_of_residualInput (h : FinalResidualInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_chartCore_and_exteriorLimits h.toSlotInput

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from the leaner input. -/
theorem table1_cascade_of_residualInput (h : FinalResidualInput) :
    paleyCliqueConst < ((59455 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59525 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59650 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59760 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59795 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5989 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5996 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6055 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6100 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6148 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) ∧
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  table1_cascade_of_slotInput h.toSlotInput

/-- Row 12 (`5 / 8`) from the leaner input. -/
theorem row12_of_residualInput (h : FinalResidualInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_slotInput h.toSlotInput

end Reduction

end Paley.Higher.FinalResidualBridge

end
