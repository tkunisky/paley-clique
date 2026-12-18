/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12SpectralTailAndAnchorBridge

import Mathlib.Tactic

/-!
# Row 12 (`5 / 8`): independent marks against the anchor chart

Compares the finite independent-mark energies of `TwoCopiesRowLimitBridge` with the chart
energies of `Row12SpectralTailAndAnchorBridge`, at the vertex shift `D(t) = t - 5/8`
(`chartShift`), along prime clique sequences at ratio `|S| / √p → 5 / 8`.

* `EnergyBounds`, `Averages`, `Isometry`: joint continuity of `(t, v) ↦ E(clamp₂ t, v)`, a uniform
 bound `m` on the entries of `G(t) - H₀`, the bound
 `|E(t, x) - E(t, y)| ≤ m ‖x - y‖₁ (‖x‖₁ + ‖y‖₁)`, the bound
 `|E_B f - E_A f| ≤ 2 (|B| - |A|) / |B| · sup |f|` for `A ⊆ B`, and the isometry
 `∑_z (∑_{u ∈ S} C_{z u} φ(u))² = q ∑_{u ∈ S} φ(u)²`.
* `ChartCoordinates`: for an ordered anchor triple `T` with chart `g`, switching gives
 `V_{g t₀, g t₁, g t₂, g a} = C_{t₀ a} V_{t₀ t₁ t₂ a}` for every `a ≠ t₀` (`quartetV_chart`).
 The support of `v_T` is in bijection with `S \ T` (`sum_chartSupp_eq`), and the chart points
 off the support with the rows `z ∉ S` whose three anchor signs agree (`sum_chartExterior_eq`).
 Hence the exact clique-coordinate forms `chartInteriorRowEnergy_eq` and
 `chartExteriorRowEnergy_eq`.
* `FiniteRows`: on a distinct triple, the face is `-(n - 2) / √q` at an anchor and
 `V_{T a} - (n - 4) / √q` elsewhere, the conditional mean is explicit (`mean_eq`), the mask is
 the indicator of agreeing signs, and `outside = C_{z t₀} V_{T z}` on those rows.
* `ExteriorTriple`, `WeightBounds`, `ExteriorAverage`: on a distinct triple both exterior rows are
 `U` applied to clique weights, and Cauchy–Schwarz with the isometry gives
 `(finite row - chart row)² ≤ 144 m² (135 / n² + 2 (5/8 - c_S)² + 6 / n)`, `c_S = (n - 4) / √q`
 (`sq_finiteExteriorRow_sub_le`). The level mismatch is `(n - 3)(n^(-1/2) - ℓ)² ≤ 9 / n²`
 (`chartLevel_gap`). The finite exterior energy splits exactly as
 `|ord| / n³ · finiteExteriorDistinct + finiteExteriorRepeated` (`finiteExteriorEnergy_eq_split`).
* `Interior`: uniform continuity on `[-3, 3] × [-8, 8]⁴`, the pointwise comparison of
 `(clamp₂ vertex, (1, clamp₂ vertex - c, c, c m))` with `(V, (1, D(V), c_S, w₄))` on distinct
 quadruples (the vertex differs by `3 / √q`, and `|c m - w₄| ≤ 2 |5/8 - n/√q| + 6 / √q`,
 `abs_fourth_sub_le`), and the averaging over repeated marks at cost `12 · 75 m / n`.
* `Sequences`: `eventually_finiteInteriorEnergy_le` proves `hcomp_int` unconditionally, and
 `eventually_finiteExteriorEnergy_le` proves
 `finiteExteriorEnergy ≤ chartExteriorEnergy + finiteExteriorRepeated + o(1)` unconditionally.
 `paleyCliqueConst_lt_fiveEighths_of_chartShiftedMoments_and_repeated` assembles Row 12 from
 `ChartShiftedMoments chartShift b` and `finiteExteriorRepeated → 0`.

## What remains open

The term `finiteExteriorRepeated` is the only remaining comparison hypothesis, and it is not
expected to vanish. On a repeated triple such as `(i, i, k)` the quadruple `(i, i, k, k)` is
paired, so its face is `(q + 1 - n) / √q`, of order `√q`. The second exterior column is then
`w' ≈ C_{z k} / √n` on the roughly `q / 2` rows whose signs agree, which contributes about
`(G - H₀)₃₃ · q / (2 n)` to that triple. The `3 n (n - 1)` repeated triples have weight `n⁻³`,
so heuristically `finiteExteriorRepeated → (3 / 2)(64 / 25) (G - H₀)₃₃`. A floating-point
evaluation of the certified `R`, `Q(t)` and `H₀` gives `(G(t) - H₀)₃₃ ≈ 2 · 10⁻⁴ > 0` on
`[-2, 2]`, so the limit is about `+7.6 · 10⁻⁴`, not `0`. This is a heuristic with numerical
input, not a proof. If it is right, `hcomp_ext` as stated in
`paleyCliqueConst_lt_fiveEighths_of_shifted_moments_split` fails along any ratio-`5 / 8`
sequence, and Row 12 from `ChartShiftedMoments` alone needs the finite exterior energy of
`TwoCopiesRowLimitBridge` to average over distinct anchor triples (`finiteExteriorDistinct`),
whose comparison with the chart is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12IndependentMarkBridge

open Finset Filter Matrix Topology
open Paley.Tree Paley.FreeProb.FiveFaceCliqueBridge Paley.FreeProb.TwoCopiesRowLimitBridge
open Paley.FreeProb.Row12TwoCopyOperatorBridge Paley.FreeProb.Row12SpectralTailAndAnchorBridge
open scoped BigOperators

/-! ## Continuity and bounds for the row energy -/

section EnergyBounds

theorem continuous_chebHalf (k : ℕ) : Continuous (chebHalf k) := by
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

theorem continuous_fiveCertQ : Continuous fiveCertQ := by
  unfold fiveCertQ chebMatrix
  exact continuous_finsetSum _ fun k _ => (continuous_chebHalf k).smul continuous_const

/-- The coefficient matrix `G(t) - H₀` of the row energy, at the clamped vertex. -/
def energyCoeff (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  twoCopiesG fiveCertR (fiveCertQ (clamp2 t))⁻¹ - fiveCertH

theorem continuous_energyCoeff : Continuous energyCoeff := by
  have hi : Continuous fun t => (fiveCertQ (clamp2 t))⁻¹ := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hm := clamp2_mem_Icc t
    exact (continuousAt_matrix_inv (fiveCertQ (clamp2 t)) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (fiveCertQ_posDef hm.1 hm.2).det_pos.ne')).comp
        (f := fun s => fiveCertQ (clamp2 s)) (x := t)
        ((continuous_fiveCertQ.comp clamp2_continuous).continuousAt)
  unfold energyCoeff twoCopiesG
  exact (continuous_const.sub
    ((continuous_const.matrix_mul hi).matrix_mul continuous_const)).sub continuous_const

theorem fiveCertEnergy_clamp2_eq (t : ℝ) (v : Fin 4 → ℝ) :
    fiveCertEnergy (clamp2 t) v = v ⬝ᵥ energyCoeff t *ᵥ v := rfl

/-- The clamped row energy `(t, v) ↦ E(clamp₂ t, v)` is jointly continuous. -/
theorem continuous_clampedEnergy :
    Continuous fun x : ℝ × (Fin 4 → ℝ) => fiveCertEnergy (clamp2 x.1) x.2 := by
  simp only [fiveCertEnergy_clamp2_eq]
  exact continuous_snd.dotProduct ((continuous_energyCoeff.comp continuous_fst).matrix_mulVec
    continuous_snd)

/-- A uniform bound on the entries of `G(t) - H₀` over all clamped vertices. -/
theorem exists_energyCoeff_bound : ∃ m : ℝ, 0 ≤ m ∧ ∀ t : ℝ, ∀ i j, |energyCoeff t i j| ≤ m := by
  have hK : IsCompact (Set.Icc (-2 : ℝ) 2) := isCompact_Icc
  choose b hb using fun i j : Fin 4 => hK.exists_bound_of_continuousOn
    ((continuous_energyCoeff.matrix_elem i j).continuousOn)
  refine ⟨∑ i, ∑ j, |b i j|, by positivity, fun t i j => ?_⟩
  have hc : energyCoeff t = energyCoeff (clamp2 t) := by
    simp only [energyCoeff, clamp2_eq_self (clamp2_mem_Icc t)]
  rw [hc]
  have h1 := hb i j (clamp2 t) (clamp2_mem_Icc t)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ((le_abs_self _).trans ?_)
  exact (Finset.single_le_sum (f := fun j => |b i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |b i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

theorem abs_dotProduct_mulVec_le {m : ℝ} {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, |M i j| ≤ m) (u w : Fin 4 → ℝ) :
    |u ⬝ᵥ M *ᵥ w| ≤ m * ((∑ i, |u i|) * ∑ j, |w j|) := by
  have h : |u ⬝ᵥ M *ᵥ w| ≤ ∑ i, ∑ j, |u i| * (m * |w j|) := by
    simp only [dotProduct, mulVec]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM i j) (abs_nonneg _)
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The row energy is locally Lipschitz in the row: with `m` bounding the coefficients,
`|E(t, x) - E(t, y)| ≤ m ‖x - y‖₁ (‖x‖₁ + ‖y‖₁)`. -/
theorem abs_fiveCertEnergy_clamp2_sub_le {m : ℝ} (hm : ∀ t : ℝ, ∀ i j, |energyCoeff t i j| ≤ m)
    (t : ℝ) (x y : Fin 4 → ℝ) :
    |fiveCertEnergy (clamp2 t) x - fiveCertEnergy (clamp2 t) y| ≤
      m * ((∑ i, |x i - y i|) * ((∑ i, |x i|) + ∑ i, |y i|)) := by
  rw [fiveCertEnergy_clamp2_eq, fiveCertEnergy_clamp2_eq]
  have he : x ⬝ᵥ energyCoeff t *ᵥ x - y ⬝ᵥ energyCoeff t *ᵥ y =
      (x - y) ⬝ᵥ energyCoeff t *ᵥ x + y ⬝ᵥ energyCoeff t *ᵥ (x - y) := by
    simp only [sub_dotProduct, mulVec_sub, dotProduct_sub]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_dotProduct_mulVec_le (hm t) (x - y) x
  have h2 := abs_dotProduct_mulVec_le (hm t) y (x - y)
  simp only [Pi.sub_apply] at h1 h2
  nlinarith [h1, h2]

theorem abs_fiveCertEnergy_clamp2_le {m : ℝ} (hm : ∀ t : ℝ, ∀ i j, |energyCoeff t i j| ≤ m)
    (t : ℝ) (x : Fin 4 → ℝ) :
    |fiveCertEnergy (clamp2 t) x| ≤ m * (∑ i, |x i|) ^ 2 := by
  rw [fiveCertEnergy_clamp2_eq, sq]
  exact abs_dotProduct_mulVec_le (hm t) x x

theorem sum_abs_exteriorVec (a b : ℝ) : ∑ i, |(![0, 0, a, b] : Fin 4 → ℝ) i| = |a| + |b| := by
  simp [Fin.sum_univ_four]

end EnergyBounds

/-! ## Averages, the conference isometry and the clamp -/

section Averages

/-- Removing a small part of a finite average: for `A ⊆ B` and `|f| ≤ M` on `B`,
`|E_B f - E_A f| ≤ 2 (|B| - |A|) / |B| · M`. -/
theorem abs_expect_sub_expect_le {ι : Type*} {A B : Finset ι} (hAB : A ⊆ B)
    (hA : A.Nonempty) {f : ι → ℝ} {M : ℝ} (hf : ∀ x ∈ B, |f x| ≤ M) :
    |𝔼 x ∈ B, f x - 𝔼 x ∈ A, f x| ≤ 2 * (((B.card : ℝ) - A.card) / B.card) * M := by
  classical
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hcard : ((B \ A).card : ℝ) + A.card = B.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hAB
  have hb : (0 : ℝ) < B.card := by linarith [(B \ A).card.cast_nonneg (α := ℝ)]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf _ (hAB hA.choose_spec))
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    ← Finset.sum_sdiff hAB]
  set sA := ∑ x ∈ A, f x
  set sR := ∑ x ∈ B \ A, f x
  have hsA : |sA| ≤ A.card * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_card_nsmul A (fun x => |f x|) M fun x hx => hf x (hAB hx)
    simpa using this
  have hsR : |sR| ≤ (B \ A).card * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_card_nsmul (B \ A) (fun x => |f x|) M fun x hx =>
      hf x (Finset.mem_sdiff.mp hx).1
    simpa using this
  have key : (sR + sA) / B.card - sA / A.card =
      (sR - ((B.card - A.card) / A.card) * sA) / B.card := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos hb, div_le_iff₀ hb]
  have hd : 0 ≤ ((B.card : ℝ) - A.card) / A.card := div_nonneg (by linarith) ha.le
  have h1 : |sR - ((B.card - A.card) / A.card) * sA| ≤
      |sR| + ((B.card - A.card) / A.card) * |sA| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hd]
  have h2 : ((B.card : ℝ) - A.card) / A.card * |sA| ≤ ((B.card : ℝ) - A.card) * M := by
    calc ((B.card : ℝ) - A.card) / A.card * |sA| ≤ ((B.card : ℝ) - A.card) / A.card *
          (A.card * M) := mul_le_mul_of_nonneg_left hsA hd
      _ = ((B.card : ℝ) - A.card) * M := by field_simp
  have h3 : 2 * (((B.card : ℝ) - A.card) / B.card) * M * B.card =
      2 * (((B.card : ℝ) - A.card) * M) := by field_simp
  rw [h3]
  have h4 : ((B \ A).card : ℝ) = B.card - A.card := by linarith
  rw [h4] at hsR
  linarith

/-- The expectation of an absolute value bounded pointwise. -/
theorem abs_expect_le {ι : Type*} {A : Finset ι} {f : ι → ℝ} {M : ℝ}
    (hf : ∀ x ∈ A, |f x| ≤ M) (hM : 0 ≤ M) : |𝔼 x ∈ A, f x| ≤ M := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa using hM
  rw [Finset.expect_eq_sum_div_card, abs_div, Nat.abs_cast,
    div_le_iff₀ (by exact_mod_cast hA.card_pos)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have := Finset.sum_le_card_nsmul A (fun x => |f x|) M hf
  simpa [mul_comm] using this

theorem abs_clamp2_sub_clamp2_le (x y : ℝ) : |clamp2 x - clamp2 y| ≤ |x - y| := by
  unfold clamp2
  rw [max_comm (-2 : ℝ), max_comm (-2 : ℝ)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

end Averages

section Isometry

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- `U = C / √q` is an isometry on the clique coordinates:
`∑_z (∑_{u ∈ S} C_{z u} φ(u))² = q ∑_{u ∈ S} φ(u)²`. -/
theorem sum_sq_sum_projConfR_mul (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (φ : Option K → ℝ) :
    ∑ z : Option K, (∑ u ∈ S, Spectral.projConfR K z u * φ u) ^ 2 =
      (Fintype.card K : ℝ) * ∑ u ∈ S, φ u ^ 2 := by
  have horth : ∀ u v : Option K, ∑ z : Option K,
      Spectral.projConfR K z u * Spectral.projConfR K z v =
        if u = v then (Fintype.card K : ℝ) else 0 := fun u v => by
    have h := congrFun (congrFun (Spectral.projConfR_mul_self (K := K) hq) u) v
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun z _ => by rw [Spectral.projConfR_symm hq z u]
  calc ∑ z : Option K, (∑ u ∈ S, Spectral.projConfR K z u * φ u) ^ 2
      = ∑ z : Option K, ∑ u ∈ S, ∑ v ∈ S, (Spectral.projConfR K z u * φ u) *
          (Spectral.projConfR K z v * φ v) := by
        simp only [sq, Finset.sum_mul_sum]
    _ = ∑ u ∈ S, ∑ v ∈ S, φ u * φ v * ∑ z : Option K,
          Spectral.projConfR K z u * Spectral.projConfR K z v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ = (Fintype.card K : ℝ) * ∑ u ∈ S, φ u ^ 2 := by
        simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [ite_eq_left hu]
        ring

end Isometry

/-! ## Anchors and the remaining clique -/

section Anchors

variable {K : Type*} [DecidableEq K] {S : Finset K} {T : K × K × K}

/-- The clique points other than the three anchors of `T`. -/
def rest (S : Finset K) (T : K × K × K) : Finset K :=
  S \ {T.1, T.2.1, T.2.2}

theorem anchors_mem (hT : T ∈ Spectral.orderedTriples S) :
    (T.1 ∈ S ∧ T.2.1 ∈ S ∧ T.2.2 ∈ S) ∧ T.1 ≠ T.2.1 ∧ T.1 ≠ T.2.2 ∧ T.2.1 ≠ T.2.2 := by
  have h := Finset.mem_filter.mp hT
  exact ⟨by simpa only [Finset.mem_product] using h.1, h.2⟩

theorem mem_rest {a : K} :
    a ∈ rest S T ↔ a ∈ S ∧ a ≠ T.1 ∧ a ≠ T.2.1 ∧ a ≠ T.2.2 := by
  simp [rest, Finset.mem_sdiff, not_or]

theorem rest_subset : rest S T ⊆ S := Finset.sdiff_subset

theorem card_rest (hT : T ∈ Spectral.orderedTriples S) : (rest S T).card = S.card - 3 := by
  obtain ⟨⟨h0, h1, h2⟩, h01, h02, h12⟩ := anchors_mem hT
  have hsub : ({T.1, T.2.1, T.2.2} : Finset K) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have h3 : ({T.1, T.2.1, T.2.2} : Finset K).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  rw [rest, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h3]

theorem three_le_card (hT : T ∈ Spectral.orderedTriples S) : 3 ≤ S.card := by
  have hc : 0 < (Spectral.orderedTriples S).card := Finset.card_pos.mpr ⟨T, hT⟩
  rw [Spectral.card_orderedTriples] at hc
  exact Nat.descFactorial_pos.mp hc

theorem card_sdiff_rest (hT : T ∈ Spectral.orderedTriples S) :
    ((S \ rest S T).card : ℝ) = 3 := by
  have h := Finset.card_sdiff_add_card_eq_card (rest_subset (S := S) (T := T))
  have hr := card_rest hT
  have h3 := three_le_card hT
  exact_mod_cast (by omega : (S \ rest S T).card = 3)

omit [DecidableEq K] in
theorem chartLevel_ne_zero {S : Finset (Option K)} (hn : 4 ≤ S.card) : chartLevel S ≠ 0 := by
  have hpos : (0 : ℝ) < ((S.card - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S.card - 3)
  exact inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'

end Anchors

/-! ## The anchor chart in clique coordinates -/

section ChartCoordinates

open scoped MatrixGroups

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

local notation "C" => Spectral.projConfR K

/-- The quartet value `V_{T a}` of an anchor triple `T` and a fourth point `a`. -/
def anchorV (T : Option K × Option K × Option K) (a : Option K) : ℝ :=
  Quartet.quartetV K T.1 T.2.1 T.2.2 a

/-- The chart of an ordered anchor triple, as used in `cliqueChartVec`. -/
def chartMap {S : Finset (Option K)} {T : Option K × Option K × Option K}
    (hT : T ∈ Spectral.orderedTriples S) : PGL(Fin 2, K) :=
  Spectral.tripleChart (Finset.mem_filter.mp hT).2.1 (Finset.mem_filter.mp hT).2.2.1
    (Finset.mem_filter.mp hT).2.2.2

/-- The point of `ℙ¹(K)` above a chart point. -/
def chartInv {S : Finset (Option K)} {T : Option K × Option K × Option K}
    (hT : T ∈ Spectral.orderedTriples S) (x : Spectral.localSet K) : Option K :=
  Spectral.pgl2Act (chartMap hT)⁻¹ (some x.val)

variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

omit [Fintype K] in
theorem chartMap_spec (hT : T ∈ Spectral.orderedTriples S) :
    Spectral.pgl2Act (chartMap hT) T.1 = none ∧ Spectral.pgl2Act (chartMap hT) T.2.1 = some 0 ∧
      Spectral.pgl2Act (chartMap hT) T.2.2 = some 1 :=
  Spectral.tripleChart_spec _ _ _

theorem chartMap_chartInv (hT : T ∈ Spectral.orderedTriples S) (x : Spectral.localSet K) :
    Spectral.pgl2Act (chartMap hT) (chartInv hT x) = some x.val := by
  rw [chartInv, ← Spectral.pgl2Act_mul, mul_inv_cancel, Spectral.pgl2Act_one]

theorem cliqueChartVec_eq_ite (hT : T ∈ Spectral.orderedTriples S) (x : Spectral.localSet K) :
    Spectral.cliqueChartVec S T x = if chartInv hT x ∈ rest S T then chartLevel S else 0 := by
  simp only [Spectral.cliqueChartVec, hT, ↓reduceDIte]
  rfl

theorem chartSupp_eq (hT : T ∈ Spectral.orderedTriples S) (hn : 4 ≤ S.card) :
    chartSupp S T = univ.filter fun x => chartInv hT x ∈ rest S T := by
  ext x
  simp only [chartSupp, Finset.mem_filter, Finset.mem_univ, true_and,
    cliqueChartVec_eq_ite hT, ne_eq, ite_eq_right_iff, not_forall]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, chartLevel_ne_zero (K := K) hn⟩⟩

omit [DecidableEq K] in
theorem ne_zero_one_of_mem_localSet [DecidableEq K] {x : K} (hx : x ∈ Spectral.localSet K) :
    x ≠ 0 ∧ x ≠ 1 := by
  have h := (Finset.mem_filter.mp hx).2
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · rw [h0, quadraticChar_zero] at h
    exact zero_ne_one h.1
  · rw [h1, sub_self, quadraticChar_zero] at h
    exact zero_ne_one h.2

theorem projConfR_sq_of_ne (hq : Fintype.card K % 4 = 1) {u v : Option K} (h : u ≠ v) :
    C u v * C u v = 1 := by
  rw [← sq]
  exact Spectral.projConfR_sq_eq_one_of_ne hq h

/-- The quartet value in a chart of a triangle `(t₀, t₁, t₂)`: switching gives
`V_{g t₀, g t₁, g t₂, g a} = C_{t₀ a} V_{t₀ t₁ t₂ a}` for every `a ≠ t₀`. -/
theorem quartetV_chart (hq : Fintype.card K % 4 = 1) {g : PGL(Fin 2, K)}
    {t₀ t₁ t₂ a : Option K}
    (hg₀ : Spectral.pgl2Act g t₀ = none) (hg₁ : Spectral.pgl2Act g t₁ = some 0)
    (hg₂ : Spectral.pgl2Act g t₂ = some 1)
    (h01 : C t₀ t₁ = 1) (h02 : C t₀ t₂ = 1) (h12 : C t₁ t₂ = 1) (ha : a ≠ t₀) :
    Quartet.quartetV K (Spectral.pgl2Act g t₀) (Spectral.pgl2Act g t₁)
        (Spectral.pgl2Act g t₂) (Spectral.pgl2Act g a) =
      C t₀ a * Quartet.quartetV K t₀ t₁ t₂ a := by
  have hne1 : t₁ ≠ t₀ := by
    rintro rfl
    rw [Spectral.projConfR_diag hq] at h01
    exact zero_ne_one h01
  have hne2 : t₂ ≠ t₀ := by
    rintro rfl
    rw [Spectral.projConfR_diag hq] at h02
    exact zero_ne_one h02
  unfold Quartet.quartetV
  let e := Equiv.ofBijective (Spectral.pgl2Act g) (Spectral.pgl2Act_bijective g)
  rw [← Equiv.sum_comp e, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  change 1 / Real.sqrt (Fintype.card K : ℝ) * (C (Spectral.pgl2Act g t₀) (Spectral.pgl2Act g w) *
      C (Spectral.pgl2Act g t₁) (Spectral.pgl2Act g w) *
      C (Spectral.pgl2Act g t₂) (Spectral.pgl2Act g w) *
      C (Spectral.pgl2Act g a) (Spectral.pgl2Act g w)) = _
  by_cases hw : w = t₀
  · subst hw
    simp [Spectral.projConfR_diag hq]
  have hgw : Spectral.pgl2Act g w ≠ none := fun h =>
    hw ((Spectral.pgl2Act_bijective g).1 (h.trans hg₀.symm))
  have h0w : C (Spectral.pgl2Act g t₀) (Spectral.pgl2Act g w) = 1 := by
    rw [hg₀]
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hgw
    rw [hy, Spectral.projConfR_none_some hq]
  have sw := fun u (hu : u ≠ t₀) =>
    Spectral.projConfR_chart_switching hq hg₀ hg₁ hg₂ h01 h02 h12 hu hw
  rw [h0w, sw t₁ hne1, sw t₂ hne2, sw a ha, h01, h02]
  have hsq := projConfR_sq_of_ne hq (Ne.symm hw)
  linear_combination (1 / Real.sqrt (Fintype.card K : ℝ)) * C t₀ a * C t₀ w * C t₁ w * C t₂ w *
    C a w * hsq

/-- Chart points never lie over an anchor. -/
theorem chartInv_ne_anchors (hT : T ∈ Spectral.orderedTriples S) (x : Spectral.localSet K) :
    chartInv hT x ≠ T.1 ∧ chartInv hT x ≠ T.2.1 ∧ chartInv hT x ≠ T.2.2 := by
  have hspec := chartMap_spec hT
  have hx := chartMap_chartInv hT x
  obtain ⟨hx0, hx1⟩ := ne_zero_one_of_mem_localSet x.property
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at hx
  · rw [hspec.1] at hx
    exact absurd hx.symm (Option.some_ne_none _)
  · rw [hspec.2.1] at hx
    exact hx0 (Option.some.inj hx).symm
  · rw [hspec.2.2] at hx
    exact hx1 (Option.some.inj hx).symm

theorem chartInv_injective (hT : T ∈ Spectral.orderedTriples S) :
    Function.Injective (chartInv hT) := fun x₁ x₂ heq => by
  have h := congrArg (Spectral.pgl2Act (chartMap hT)) heq
  rw [chartMap_chartInv, chartMap_chartInv] at h
  exact Subtype.ext (Option.some.inj h)

/-- Reindexing the support of `v_T` by the remaining clique points. -/
theorem sum_chartSupp_eq (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hT : T ∈ Spectral.orderedTriples S)
    (hn : 4 ≤ S.card) (f : Spectral.localSet K → ℝ) (f' : Option K → ℝ)
    (h : ∀ x, chartInv hT x ∈ rest S T → f x = f' (chartInv hT x)) :
    ∑ x ∈ chartSupp S T, f x = ∑ a ∈ rest S T, f' a := by
  rw [chartSupp_eq hT hn]
  obtain ⟨⟨h0, h1, h2⟩, h01, h02, h12⟩ := anchors_mem hT
  have hspec := chartMap_spec hT
  refine Finset.sum_bij (fun x _ => chartInv hT x) (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x₁ _ x₂ _ heq => chartInv_injective hT heq) ?_
    (fun x hx => h x (Finset.mem_filter.mp hx).2)
  intro a ha
  obtain ⟨haS, ha0, ha1, ha2⟩ := mem_rest.mp ha
  obtain ⟨x, hxD, hgx⟩ := Spectral.projConfR_maps_to_localSet hq hspec.1 hspec.2.1 hspec.2.2
    (hS _ h0 _ h1 h01) (hS _ h0 _ h2 h02) (hS _ h1 _ h2 h12)
    (hS _ h0 _ haS (Ne.symm ha0)) (hS _ h1 _ haS (Ne.symm ha1)) (hS _ h2 _ haS (Ne.symm ha2))
  have hback : chartInv hT ⟨x, hxD⟩ = a := by
    rw [chartInv, ← hgx, ← Spectral.pgl2Act_mul, inv_mul_cancel, Spectral.pgl2Act_one]
  exact ⟨⟨x, hxD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hback ▸ ha⟩, hback⟩

/-- A point `z ≠ t₀` lies over a chart point iff its signs at the three anchors agree. -/
theorem chart_signs (hq : Fintype.card K % 4 = 1) (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1)
    (hT : T ∈ Spectral.orderedTriples S) {z : Option K} (hz : z ≠ T.1) :
    ((∃ x : Spectral.localSet K, chartInv hT x = z) ↔
      C z T.2.1 = C z T.1 ∧ C z T.2.2 = C z T.1) := by
  obtain ⟨⟨h0, h1, h2⟩, h01, h02, h12⟩ := anchors_mem hT
  have hspec := chartMap_spec hT
  have c01 := hS _ h0 _ h1 h01
  have c02 := hS _ h0 _ h2 h02
  have c12 := hS _ h1 _ h2 h12
  have sw1 := Spectral.projConfR_chart_switching hq hspec.1 hspec.2.1 hspec.2.2 c01 c02 c12
    (Ne.symm h01) hz
  have sw2 := Spectral.projConfR_chart_switching hq hspec.1 hspec.2.1 hspec.2.2 c01 c02 c12
    (Ne.symm h02) hz
  rw [hspec.2.1, c01, one_mul] at sw1
  rw [hspec.2.2, c02, one_mul] at sw2
  have hsq := projConfR_sq_of_ne hq (Ne.symm hz)
  rw [Spectral.projConfR_symm hq T.1 z] at sw1 sw2 hsq
  rw [Spectral.projConfR_symm hq T.2.1 z] at sw1
  rw [Spectral.projConfR_symm hq T.2.2 z] at sw2
  constructor
  · rintro ⟨x, rfl⟩
    have hxD := (Finset.mem_filter.mp x.property).2
    rw [chartMap_chartInv, Spectral.projConfR_some_some hq, Paley.Basic.quadraticChar_sub_comm hq,
      sub_zero, hxD.1] at sw1
    rw [chartMap_chartInv, Spectral.projConfR_some_some hq, Paley.Basic.quadraticChar_sub_comm hq,
      hxD.2] at sw2
    push_cast at sw1 sw2
    constructor
    · linear_combination -C (chartInv hT x) T.1 * sw1 - C (chartInv hT x) T.2.1 * hsq
    · linear_combination -C (chartInv hT x) T.1 * sw2 - C (chartInv hT x) T.2.2 * hsq
  · rintro ⟨e1, e2⟩
    rw [e1, hsq] at sw1
    rw [e2, hsq] at sw2
    have hgz : Spectral.pgl2Act (chartMap hT) z ≠ none := fun h =>
      hz ((Spectral.pgl2Act_bijective _).1 (h.trans hspec.1.symm))
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hgz
    rw [hy, Spectral.projConfR_some_some hq, Paley.Basic.quadraticChar_sub_comm hq,
      sub_zero] at sw1
    rw [hy, Spectral.projConfR_some_some hq, Paley.Basic.quadraticChar_sub_comm hq] at sw2
    have hyD : y ∈ Spectral.localSet K :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact_mod_cast sw1, by exact_mod_cast sw2⟩
    refine ⟨⟨y, hyD⟩, ?_⟩
    rw [chartInv, ← hy, ← Spectral.pgl2Act_mul, inv_mul_cancel, Spectral.pgl2Act_one]

/-- The sign pattern of an exterior row whose three anchor signs agree. -/
def SignsAgree (T : Option K × Option K × Option K) (z : Option K) : Prop :=
  C z T.2.1 = C z T.1 ∧ C z T.2.2 = C z T.1

instance instDecidablePredSignsAgree (T : Option K × Option K × Option K) :
    DecidablePred (SignsAgree T) := fun _ => by
  unfold SignsAgree
  infer_instance

/-- Reindexing the chart points off the support of `v_T` by the exterior points whose three
anchor signs agree. -/
theorem sum_chartExterior_eq (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hT : T ∈ Spectral.orderedTriples S)
    (hn : 4 ≤ S.card) (f : Spectral.localSet K → ℝ) (f' : Option K → ℝ)
    (h : ∀ x, chartInv hT x ∉ S → f x = f' (chartInv hT x)) :
    ∑ x ∈ univ.filter (fun x => Spectral.cliqueChartVec S T x = 0), f x =
      ∑ z ∈ Sᶜ.filter (SignsAgree T), f' z := by
  have hiff : ∀ x, Spectral.cliqueChartVec S T x = 0 ↔ chartInv hT x ∉ S := fun x => by
    obtain ⟨n0, n1, n2⟩ := chartInv_ne_anchors hT x
    rw [cliqueChartVec_eq_ite hT, ite_eq_right_iff, mem_rest]
    constructor
    · intro hv hS'
      exact chartLevel_ne_zero (K := K) hn (hv ⟨hS', n0, n1, n2⟩)
    · intro hn' hm
      exact absurd hm.1 hn'
  have hT1 : T.1 ∈ S := (anchors_mem hT).1.1
  refine Finset.sum_bij (fun x _ => chartInv hT x) ?_
    (fun x₁ _ x₂ _ heq => chartInv_injective hT heq) ?_ ?_
  · intro x hx
    have hx' := (hiff x).mp (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hx', ?_⟩
    exact (chart_signs hq hS hT (chartInv_ne_anchors hT x).1).mp ⟨x, rfl⟩
  · intro z hz
    obtain ⟨hzS, hsg⟩ := Finset.mem_filter.mp hz
    have hz0 : z ≠ T.1 := fun h => Finset.mem_compl.mp hzS (h ▸ hT1)
    obtain ⟨x, rfl⟩ := (chart_signs hq hS hT hz0).mpr hsg
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hiff x).mpr (Finset.mem_compl.mp hzS)⟩, rfl⟩
  · intro x hx
    exact h x ((hiff x).mp (Finset.mem_filter.mp hx).2)

/-- The chart vertex over a point `z ≠ t₀` is `V(x) = C_{t₀ z} V_{T z}`. -/
theorem vertexV_chart (hq : Fintype.card K % 4 = 1) (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1)
    (hT : T ∈ Spectral.orderedTriples S) (x : Spectral.localSet K) :
    Quartet.vertexV K x = C T.1 (chartInv hT x) * anchorV T (chartInv hT x) := by
  obtain ⟨⟨h0, h1, h2⟩, h01, h02, h12⟩ := anchors_mem hT
  have hspec := chartMap_spec hT
  have h := quartetV_chart hq hspec.1 hspec.2.1 hspec.2.2 (hS _ h0 _ h1 h01) (hS _ h0 _ h2 h02)
    (hS _ h1 _ h2 h12) (chartInv_ne_anchors hT x).1
  rw [hspec.1, hspec.2.1, hspec.2.2, chartMap_chartInv] at h
  exact h

theorem sum_mul_cliqueChartVec (F : Spectral.localSet K → ℝ) :
    ∑ y, F y * Spectral.cliqueChartVec S T y = chartLevel S * ∑ y ∈ chartSupp S T, F y := by
  rw [chartSupp, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · rw [cliqueChartVec_eq_chartLevel h]
    ring
  · simp [not_not.mp h]

/-- The chart interior energy of one anchor triple in clique coordinates: an average over the
remaining clique points `a` of `E(V_{T a}, (1, D(V_{T a}), c_S, w₄))` with
`c_S = (|S| - 4) / √q` and `w₄ = q^(-1/2) ∑_{b ≠ a} D(V_{T b})`. -/
theorem chartInteriorRowEnergy_eq (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hT : T ∈ Spectral.orderedTriples S)
    (hn : 4 ≤ S.card) (d : ℝ → ℝ) :
    chartInteriorRowEnergy d S T = chartLevel S ^ 2 * ∑ a ∈ rest S T,
      fiveCertEnergy (clamp2 (anchorV T a)) ![1, d (anchorV T a),
        ((S.card - 4 : ℕ) : ℝ) / Real.sqrt (Fintype.card K : ℝ),
        (∑ b ∈ rest S T, d (anchorV T b) - d (anchorV T a)) /
          Real.sqrt (Fintype.card K : ℝ)] := by
  have hV : ∀ x, chartInv hT x ∈ rest S T →
      Quartet.vertexV K x = anchorV T (chartInv hT x) := fun x hx => by
    obtain ⟨haS, ha0, -, -⟩ := mem_rest.mp hx
    rw [vertexV_chart hq hS hT, hS _ (anchors_mem hT).1.1 _ haS (Ne.symm ha0), one_mul]
  have hsum : ∑ y ∈ chartSupp S T, d (Quartet.vertexV K y) =
      ∑ b ∈ rest S T, d (anchorV T b) :=
    sum_chartSupp_eq hq hS hT hn _ _ fun y hy => by rw [hV y hy]
  unfold chartInteriorRowEnergy
  congr 1
  refine sum_chartSupp_eq hq hS hT hn _ _ fun x hx => ?_
  have hxs : x ∈ chartSupp S T := by
    rw [chartSupp_eq hT hn]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  have hx0 : Spectral.cliqueChartVec S T x ≠ 0 := (Finset.mem_filter.mp hxs).2
  have h2 := chartInteriorRow_two hq hS d hx0
  rw [hV x hx]
  congr 1
  ext i
  fin_cases i
  · simp [chartInteriorRow]
  · simp [chartInteriorRow, hV x hx]
  · simpa using h2
  · simp only [chartInteriorRow, Fin.reduceFinMk, Matrix.cons_val]
    rw [Finset.sum_erase_eq_sub hxs, hsum, hV x hx]

/-- The chart exterior energy of one anchor triple in clique coordinates: a sum over the
exterior points `z` whose three anchor signs agree, with rows `(0, 0, w, w')` where
`w = ℓ q^(-1/2) ∑_{b} C_{z b}` and `w' = ℓ q^(-1/2) ∑_{b} C_{z b} D(V_{T b})`. -/
theorem chartExteriorRowEnergy_eq (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hT : T ∈ Spectral.orderedTriples S)
    (hn : 4 ≤ S.card) (d : ℝ → ℝ) :
    chartExteriorRowEnergy d S T = ∑ z ∈ Sᶜ.filter (SignsAgree T),
      fiveCertEnergy (clamp2 (C z T.1 * anchorV T z)) ![0, 0,
        chartLevel S * ((∑ b ∈ rest S T, C z b) / Real.sqrt (Fintype.card K : ℝ)),
        chartLevel S * ((∑ b ∈ rest S T, C z b * d (anchorV T b)) /
          Real.sqrt (Fintype.card K : ℝ))] := by
  have hV : ∀ x, chartInv hT x ∈ rest S T →
      Quartet.vertexV K x = anchorV T (chartInv hT x) := fun x hx => by
    obtain ⟨haS, ha0, -, -⟩ := mem_rest.mp hx
    rw [vertexV_chart hq hS hT, hS _ (anchors_mem hT).1.1 _ haS (Ne.symm ha0), one_mul]
  unfold chartExteriorRowEnergy
  refine sum_chartExterior_eq hq hS hT hn _ _ fun x hxS => ?_
  set z := chartInv hT x with hz
  have hz0 : z ≠ T.1 := (chartInv_ne_anchors hT x).1
  have hsq := projConfR_sq_of_ne hq (Ne.symm hz0)
  have hX : ∀ y, chartInv hT y ∈ rest S T → Spectral.localX K x y =
      C T.1 z * (C z (chartInv hT y) / Real.sqrt (Fintype.card K : ℝ)) := fun y hy => by
    obtain ⟨hbS, hb0, -, -⟩ := mem_rest.mp hy
    have hsw := Spectral.projConfR_chart_switching hq (chartMap_spec hT).1
      (chartMap_spec hT).2.1 (chartMap_spec hT).2.2
      (hS _ (anchors_mem hT).1.1 _ (anchors_mem hT).1.2.1 (anchors_mem hT).2.1)
      (hS _ (anchors_mem hT).1.1 _ (anchors_mem hT).1.2.2 (anchors_mem hT).2.2.1)
      (hS _ (anchors_mem hT).1.2.1 _ (anchors_mem hT).1.2.2 (anchors_mem hT).2.2.2) hz0 hb0
    rw [chartMap_chartInv, chartMap_chartInv, hS _ (anchors_mem hT).1.1 _ hbS (Ne.symm hb0),
      mul_one] at hsw
    simp only [Spectral.localX, Spectral.projU, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      hsw]
    ring
  have h3 : (Spectral.localX K *ᵥ Spectral.cliqueChartVec S T) x = C T.1 z *
      (chartLevel S * ((∑ b ∈ rest S T, C z b) / Real.sqrt (Fintype.card K : ℝ))) := by
    rw [mulVec, dotProduct, sum_mul_cliqueChartVec,
      sum_chartSupp_eq hq hS hT hn _ (fun b => C T.1 z * (C z b /
        Real.sqrt (Fintype.card K : ℝ))) hX, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  have h4 : (Spectral.localX K *ᵥ (diagF K d *ᵥ Spectral.cliqueChartVec S T)) x = C T.1 z *
      (chartLevel S * ((∑ b ∈ rest S T, C z b * d (anchorV T b)) /
        Real.sqrt (Fintype.card K : ℝ))) := by
    rw [mulVec, dotProduct]
    simp only [diagF_mulVec_apply, ← mul_assoc]
    rw [sum_mul_cliqueChartVec,
      sum_chartSupp_eq hq hS hT hn _ (fun b => C T.1 z * (C z b /
        Real.sqrt (Fintype.card K : ℝ)) * d (anchorV T b)) fun y hy => by
          rw [hX y hy, hV y hy]]
    simp only [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hrow : chartExteriorRow d S T x = C T.1 z • ![0, 0,
      chartLevel S * ((∑ b ∈ rest S T, C z b) / Real.sqrt (Fintype.card K : ℝ)),
      chartLevel S * ((∑ b ∈ rest S T, C z b * d (anchorV T b)) /
        Real.sqrt (Fintype.card K : ℝ))] := by
    ext i
    fin_cases i <;> simp [chartExteriorRow, h3, h4]
  have hsq' : C z T.1 ^ 2 = 1 := by
    rw [sq, ← Spectral.projConfR_symm hq T.1 z]
    exact hsq
  rw [hrow, fiveCertEnergy_smul, vertexV_chart hq hS hT x, ← hz,
    Spectral.projConfR_symm hq T.1 z, hsq', one_mul]

end ChartCoordinates

/-! ## The independent-mark rows on a distinct anchor triple -/

section FiniteRows

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

local notation "C" => Spectral.projConfR K

/-- The normalized clique sum `q^(-1/2) ∑_{u ∈ S} C_{z u} φ(u)` of a weight `φ` on `S`. -/
def cliqueSum (S : Finset (Option K)) (φ : Option K → ℝ) (z : Option K) : ℝ :=
  (∑ u ∈ S, C z u * φ u) / Real.sqrt (Fintype.card K : ℝ)

theorem cliqueSum_sub (φ ψ : Option K → ℝ) (z : Option K) :
    cliqueSum S φ z - cliqueSum S ψ z = cliqueSum S (φ - ψ) z := by
  simp only [cliqueSum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- `U` is an isometry on clique weights: `∑_z (cliqueSum φ z)² = ∑_{u ∈ S} φ(u)²`. -/
theorem sum_sq_cliqueSum (hq : Fintype.card K % 4 = 1) (φ : Option K → ℝ) :
    ∑ z : Option K, cliqueSum S φ z ^ 2 = ∑ u ∈ S, φ u ^ 2 := by
  have hq0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  simp only [cliqueSum, div_pow, Real.sq_sqrt hq0.le, ← Finset.sum_div,
    sum_sq_sum_projConfR_mul hq S φ]
  field_simp

theorem sum_sq_cliqueSum_le (hq : Fintype.card K % 4 = 1) (s : Finset (Option K))
    (φ : Option K → ℝ) : ∑ z ∈ s, cliqueSum S φ z ^ 2 ≤ ∑ u ∈ S, φ u ^ 2 := by
  rw [← sum_sq_cliqueSum hq φ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    fun _ _ _ => sq_nonneg _

omit [Field K] [Fintype K] in
theorem sum_ite_rest (f : Option K → ℝ) (g : Option K → ℝ) :
    ∑ u ∈ S, g u * (if u ∈ rest S T then f u else 0) = ∑ b ∈ rest S T, g b * f b := by
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => rest_subset h

theorem sum_compl_projConfR_mul (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) {x y : Option K} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) :
    ∑ z ∈ Sᶜ, C z x * C z y = -((S.card : ℝ) - 2) := by
  have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hcard2 : 2 ≤ S.card := by
    have hpos : 0 < (S.erase x).card := Finset.card_pos.mpr ⟨y, hy'⟩
    rw [Finset.card_erase_of_mem hx] at hpos
    omega
  have hin : ∑ z ∈ S, C z x * C z y = (S.card : ℝ) - 2 := by
    rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hy']
    simp only [Spectral.projConfR_diag hq, zero_mul, mul_zero, zero_add]
    have h1 : ∀ z ∈ (S.erase x).erase y, C z x * C z y = 1 := by
      intro z hz
      obtain ⟨hzy, hz'⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzx, hzS⟩ := Finset.mem_erase.mp hz'
      rw [hS z hzS x hx hzx, hS z hzS y hy hzy, one_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx,
      Nat.cast_sub (by omega : 1 ≤ S.card - 1), Nat.cast_sub (by omega : 1 ≤ S.card),
      Nat.cast_one]
    ring
  have horth : ∑ z : Option K, C z x * C z y = 0 := by
    have h := congrFun (congrFun (Spectral.projConfR_mul_self (K := K) hq) x) y
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hxy,
      ite_false, mul_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun z _ => by rw [Spectral.projConfR_symm hq z x]
  rw [← Finset.sum_add_sum_compl S, hin] at horth
  linarith

/-- On a distinct anchor triple, the face at an anchor is `-(|S| - 2) / √q`. -/
theorem face_anchor (hq : Fintype.card K % 4 = 1) (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1)
    (hT : T ∈ Spectral.orderedTriples S) {u : Option K} (hu : u ∈ S) (hur : u ∉ rest S T) :
    TwoCopies.face S T.1 T.2.1 T.2.2 u =
      -((S.card : ℝ) - 2) / Real.sqrt (Fintype.card K : ℝ) := by
  obtain ⟨⟨h0, h1, h2⟩, h01, h02, h12⟩ := anchors_mem hT
  have hsq : ∀ v ∈ S, ∀ z ∈ Sᶜ, C z v * C z v = 1 := fun v hv z hz =>
    projConfR_sq_of_ne hq (ne_of_mem_of_not_mem hv (Finset.mem_compl.mp hz)).symm
  have hu' : u = T.1 ∨ u = T.2.1 ∨ u = T.2.2 := by
    by_contra hc
    push Not at hc
    exact hur (mem_rest.mpr ⟨hu, hc⟩)
  unfold TwoCopies.face
  congr 1
  rcases hu' with rfl | rfl | rfl
  · rw [← sum_compl_projConfR_mul hq hS h1 h2 h12]
    exact Finset.sum_congr rfl fun z hz => by
      linear_combination C z T.2.1 * C z T.2.2 * hsq _ h0 z hz
  · rw [← sum_compl_projConfR_mul hq hS h0 h2 h02]
    exact Finset.sum_congr rfl fun z hz => by
      linear_combination C z T.1 * C z T.2.2 * hsq _ h1 z hz
  · rw [← sum_compl_projConfR_mul hq hS h0 h1 h01]
    exact Finset.sum_congr rfl fun z hz => by
      linear_combination C z T.1 * C z T.2.1 * hsq _ h2 z hz

/-- On a distinct anchor triple, the vertex at a remaining clique point is `V_{T a} + 3 / √q`. -/
theorem vertex_rest (hq : Fintype.card K % 4 = 1) (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1)
    (hT : T ∈ Spectral.orderedTriples S) {a : Option K} (ha : a ∈ rest S T) :
    TwoCopies.vertex S T.1 T.2.1 T.2.2 a =
      anchorV T a + 3 / Real.sqrt (Fintype.card K : ℝ) := by
  obtain ⟨⟨h0, h1, h2⟩, h01, h02, h12⟩ := anchors_mem hT
  obtain ⟨haS, ha0, ha1, ha2⟩ := mem_rest.mp ha
  exact TwoCopies.vertex_eq hq hS h0 (Finset.mem_erase.mpr ⟨Ne.symm h01, h1⟩)
    (Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_erase.mpr ⟨Ne.symm h02, h2⟩⟩)
    (Finset.mem_erase.mpr ⟨ha2, Finset.mem_erase.mpr ⟨ha1, Finset.mem_erase.mpr ⟨ha0, haS⟩⟩⟩)

/-- On a distinct anchor triple, the face at a remaining clique point is `V_{T a} - c_S`. -/
theorem face_rest (hq : Fintype.card K % 4 = 1) (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1)
    (hT : T ∈ Spectral.orderedTriples S) {a : Option K} (ha : a ∈ rest S T) :
    TwoCopies.face S T.1 T.2.1 T.2.2 a =
      anchorV T a - ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ) := by
  have h := vertex_rest hq hS hT ha
  rw [TwoCopies.vertex, Higher.cliqueCp] at h
  linear_combination h

/-- The conditional mean on a distinct anchor triple:
`n m_T = ∑_{b ∈ rest} V_{T b} - (n - 3)(n - 4) / √q - 3 (n - 2) / √q`. -/
theorem mean_eq (hq : Fintype.card K % 4 = 1) (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1)
    (hT : T ∈ Spectral.orderedTriples S) :
    TwoCopies.mean S T.1 T.2.1 T.2.2 = (∑ b ∈ rest S T, anchorV T b -
      ((S.card : ℝ) - 3) * (((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ)) -
      3 * (((S.card : ℝ) - 2) / Real.sqrt (Fintype.card K : ℝ))) / S.card := by
  rw [TwoCopies.mean, Finset.expect_eq_sum_div_card,
    ← Finset.sum_sdiff (rest_subset (S := S) (T := T))]
  refine congrArg (· / (S.card : ℝ)) ?_
  rw [Finset.sum_congr rfl fun u hu => face_anchor hq hS hT (Finset.mem_sdiff.mp hu).1
      (Finset.mem_sdiff.mp hu).2, Finset.sum_const, nsmul_eq_mul, card_sdiff_rest hT,
    Finset.sum_congr rfl fun a ha => face_rest hq hS hT ha, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, card_rest hT, Nat.cast_sub (three_le_card hT)]
  push_cast
  ring

theorem projU_mulVec_apply (φ : Option K → ℝ) (z : Option K) :
    (Spectral.projU K *ᵥ fun u => if u ∈ S then φ u else 0) z = cliqueSum S φ z := by
  rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ S) fun u _ hu => by
    simp [hu], cliqueSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [hu, ite_true, Spectral.projU, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The exterior weight `w = mask · (U b)(z)` at a row `z ∉ S`, with `b` the clique indicator. -/
theorem extW_of_notMem {z : Option K} (hz : z ∉ S) :
    Higher.extW S z = cliqueSum S (fun _ => 1 / Real.sqrt S.card) z := by
  have hb : Higher.cliqueVec S = fun u => if u ∈ S then 1 / Real.sqrt S.card else 0 := rfl
  rw [Higher.extW, Pi.sub_apply, hb, projU_mulVec_apply, Pi.smul_apply]
  simp [hz]

theorem projU_mulVec_input (i j k z : Option K) :
    (Spectral.projU K *ᵥ TwoCopies.input S i j k) z =
      cliqueSum S (fun u => TwoCopies.face S i j k u / Real.sqrt S.card) z := by
  have hb : TwoCopies.input S i j k =
      fun u => if u ∈ S then TwoCopies.face S i j k u / Real.sqrt S.card else 0 := by
    ext u
    simp only [TwoCopies.input, Pi.mul_apply, Higher.cliqueVec]
    split_ifs <;> ring
  rw [hb, projU_mulVec_apply]

theorem mask_of_signsAgree (hq : Fintype.card K % 4 = 1) {z : Option K} (hz : z ∉ S)
    (hT : T ∈ Spectral.orderedTriples S) (h : SignsAgree T z) :
    TwoCopies.mask T.1 T.2.1 T.2.2 z = 1 := by
  have hsq := projConfR_sq_of_ne hq (ne_of_mem_of_not_mem (anchors_mem hT).1.1 hz).symm
  unfold TwoCopies.mask
  rw [h.1, h.2, hsq]
  norm_num

theorem mask_of_not_signsAgree (hq : Fintype.card K % 4 = 1) {z : Option K} (hz : z ∉ S)
    (hT : T ∈ Spectral.orderedTriples S) (h : ¬ SignsAgree T z) :
    TwoCopies.mask T.1 T.2.1 T.2.2 z = 0 := by
  obtain ⟨⟨h0, h1, h2⟩, -, -, -⟩ := anchors_mem hT
  have s0 := projConfR_sq_of_ne hq (ne_of_mem_of_not_mem h0 hz).symm
  have s1 := projConfR_sq_of_ne hq (ne_of_mem_of_not_mem h1 hz).symm
  have s2 := projConfR_sq_of_ne hq (ne_of_mem_of_not_mem h2 hz).symm
  have pm : ∀ v ∈ S, C z v = 1 ∨ C z v = -1 := fun v hv => by
    have := projConfR_sq_of_ne hq (ne_of_mem_of_not_mem hv hz).symm
    rcases mul_self_eq_one_iff.mp this with h | h <;> simp [h]
  unfold TwoCopies.mask
  unfold SignsAgree at h
  rcases pm _ h0 with a | a <;> rcases pm _ h1 with b | b <;> rcases pm _ h2 with c | c <;>
    simp_all

/-- On a row whose anchor signs agree, `outside = C_{z t₀} V_{T z}`. -/
theorem outside_of_signsAgree (hq : Fintype.card K % 4 = 1) {z : Option K} (hz : z ∉ S)
    (hT : T ∈ Spectral.orderedTriples S) (h : SignsAgree T z) :
    TwoCopies.outside T.1 T.2.1 T.2.2 z = C z T.1 * anchorV T z := by
  have hsq := projConfR_sq_of_ne hq (ne_of_mem_of_not_mem (anchors_mem hT).1.1 hz).symm
  rw [TwoCopies.outside_eq hq, h.1, h.2, anchorV]
  linear_combination C z T.1 * Quartet.quartetV K T.1 T.2.1 T.2.2 z * hsq

end FiniteRows

/-! ## The exterior comparison on one distinct anchor triple -/

section ExteriorTriple

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

local notation "C" => Spectral.projConfR K

/-- The vertex shift `D(t) = t - c` of the paper at `c = 5 / 8`. -/
def chartShift (t : ℝ) : ℝ := t - 5 / 8

/-- The finite exterior energy of one triple of independent marks,
`∑_{z ∉ S} E(outside, (0, 0, w, w'))`. -/
def finiteExteriorRow (S : Finset (Option K)) (T : Option K × Option K × Option K) : ℝ :=
  ∑ z ∈ Sᶜ, fiveCertEnergy (TwoCopies.outside T.1 T.2.1 T.2.2 z)
    ![0, 0, TwoCopies.weight S T.1 T.2.1 T.2.2 z, TwoCopies.weight' S T.1 T.2.1 T.2.2 z]

/-- Clique weight of the first finite exterior column. -/
def weightA (S : Finset (Option K)) : Option K → ℝ := fun _ => 1 / Real.sqrt S.card

/-- Clique weight of the second finite exterior column. -/
def weightB (S : Finset (Option K)) (T : Option K × Option K × Option K) : Option K → ℝ :=
  fun u => TwoCopies.face S T.1 T.2.1 T.2.2 u / Real.sqrt S.card

/-- Clique weight of the first chart exterior column. -/
def weightA' (S : Finset (Option K)) (T : Option K × Option K × Option K) : Option K → ℝ :=
  fun u => if u ∈ rest S T then chartLevel S else 0

/-- Clique weight of the second chart exterior column. -/
def weightB' (S : Finset (Option K)) (T : Option K × Option K × Option K) : Option K → ℝ :=
  fun u => if u ∈ rest S T then chartLevel S * chartShift (anchorV T u) else 0

theorem fiveCertEnergy_zero (t : ℝ) : fiveCertEnergy t ![0, 0, 0, 0] = 0 := by
  have h : (![0, 0, 0, 0] : Fin 4 → ℝ) = 0 := by
    ext i
    fin_cases i <;> rfl
  simp [fiveCertEnergy, h]

/-- The finite exterior row of a distinct triple lives on the rows whose anchor signs agree. -/
theorem finiteExteriorRow_eq (hq : Fintype.card K % 4 = 1) (hT : T ∈ Spectral.orderedTriples S)
    (hout : ∀ z ∈ Sᶜ, |TwoCopies.outside T.1 T.2.1 T.2.2 z| ≤ 2) :
    finiteExteriorRow S T = ∑ z ∈ Sᶜ.filter (SignsAgree T),
      fiveCertEnergy (clamp2 (C z T.1 * anchorV T z))
        ![0, 0, cliqueSum S (weightA S) z, cliqueSum S (weightB S T) z] := by
  rw [finiteExteriorRow, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' := Finset.mem_compl.mp hz
  split_ifs with h
  · rw [TwoCopies.weight, TwoCopies.weight', mask_of_signsAgree hq hz' hT h, one_mul, one_mul,
      extW_of_notMem hz', projU_mulVec_input, ← outside_of_signsAgree hq hz' hT h,
      clamp2_eq_self (abs_le.mp (hout z hz))]
    rfl
  · rw [TwoCopies.weight, TwoCopies.weight', mask_of_not_signsAgree hq hz' hT h, zero_mul,
      zero_mul, fiveCertEnergy_zero]

/-- The chart exterior row in the same clique weights. -/
theorem chartExteriorRowEnergy_eq_cliqueSum (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hT : T ∈ Spectral.orderedTriples S)
    (hn : 4 ≤ S.card) :
    chartExteriorRowEnergy chartShift S T = ∑ z ∈ Sᶜ.filter (SignsAgree T),
      fiveCertEnergy (clamp2 (C z T.1 * anchorV T z))
        ![0, 0, cliqueSum S (weightA' S T) z, cliqueSum S (weightB' S T) z] := by
  rw [chartExteriorRowEnergy_eq hq hS hT hn]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : cliqueSum S (weightA' S T) z =
      chartLevel S * ((∑ b ∈ rest S T, C z b) / Real.sqrt (Fintype.card K : ℝ)) := by
    unfold cliqueSum weightA'
    rw [sum_ite_rest, ← Finset.sum_mul]
    ring
  have h2 : cliqueSum S (weightB' S T) z = chartLevel S *
      ((∑ b ∈ rest S T, C z b * chartShift (anchorV T b)) / Real.sqrt (Fintype.card K : ℝ)) := by
    unfold cliqueSum weightB'
    rw [sum_ite_rest, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2]

theorem sq_add_abs_le (a b : ℝ) : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

theorem sq_add_abs_four_le (a b c d : ℝ) :
    (|a| + |b| + |c| + |d|) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (|a| - |b|), sq_nonneg (|a| - |c|), sq_nonneg (|a| - |d|),
    sq_nonneg (|b| - |c|), sq_nonneg (|b| - |d|), sq_nonneg (|c| - |d|), sq_abs a, sq_abs b,
    sq_abs c, sq_abs d]

/-- Cauchy–Schwarz for two families of exterior rows with the same vertices. -/
theorem sq_sum_exterior_sub_le {ι : Type*} {m : ℝ}
    (hm : ∀ t : ℝ, ∀ i j, |energyCoeff t i j| ≤ m) (s : Finset ι) (t a b a' b' : ι → ℝ) :
    (∑ z ∈ s, (fiveCertEnergy (clamp2 (t z)) ![0, 0, a z, b z] -
        fiveCertEnergy (clamp2 (t z)) ![0, 0, a' z, b' z])) ^ 2 ≤
      m ^ 2 * ((2 * ∑ z ∈ s, ((a z - a' z) ^ 2 + (b z - b' z) ^ 2)) *
        (4 * ∑ z ∈ s, (a z ^ 2 + b z ^ 2 + a' z ^ 2 + b' z ^ 2))) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0 0)
  set f := fun z => |a z - a' z| + |b z - b' z|
  set g := fun z => |a z| + |b z| + (|a' z| + |b' z|)
  have hpt : ∀ z ∈ s, |fiveCertEnergy (clamp2 (t z)) ![0, 0, a z, b z] -
      fiveCertEnergy (clamp2 (t z)) ![0, 0, a' z, b' z]| ≤ m * (f z * g z) := fun z _ => by
    have h := abs_fiveCertEnergy_clamp2_sub_le hm (t z) ![0, 0, a z, b z] ![0, 0, a' z, b' z]
    simpa [Fin.sum_univ_four, f, g] using h
  have h1 : |∑ z ∈ s, (fiveCertEnergy (clamp2 (t z)) ![0, 0, a z, b z] -
      fiveCertEnergy (clamp2 (t z)) ![0, 0, a' z, b' z])| ≤ m * ∑ z ∈ s, f z * g z := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hf : ∑ z ∈ s, f z ^ 2 ≤ 2 * ∑ z ∈ s, ((a z - a' z) ^ 2 + (b z - b' z) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => sq_add_abs_le _ _
  have hg : ∑ z ∈ s, g z ^ 2 ≤ 4 * ∑ z ∈ s, (a z ^ 2 + b z ^ 2 + a' z ^ 2 + b' z ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have := sq_add_abs_four_le (a z) (b z) (a' z) (b' z)
    simpa [g, add_assoc] using this
  have hfg0 : 0 ≤ ∑ z ∈ s, f z * g z := Finset.sum_nonneg fun z _ => by positivity
  rw [← sq_abs]
  calc |_| ^ 2 ≤ (m * ∑ z ∈ s, f z * g z) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = m ^ 2 * (∑ z ∈ s, f z * g z) ^ 2 := by ring
    _ ≤ m ^ 2 * ((∑ z ∈ s, f z ^ 2) * ∑ z ∈ s, g z ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hf hg (Finset.sum_nonneg fun _ _ =>
        sq_nonneg _) (by positivity)) (sq_nonneg _)

/-- The chart exterior energy of one triple is bounded by its clique weights. -/
theorem abs_sum_exterior_le {ι : Type*} {m : ℝ}
    (hm : ∀ t : ℝ, ∀ i j, |energyCoeff t i j| ≤ m) (s : Finset ι) (t a b : ι → ℝ) :
    |∑ z ∈ s, fiveCertEnergy (clamp2 (t z)) ![0, 0, a z, b z]| ≤
      2 * m * ∑ z ∈ s, (a z ^ 2 + b z ^ 2) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0 0)
  rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  refine (abs_fiveCertEnergy_clamp2_le hm _ _).trans ?_
  rw [sum_abs_exteriorVec]
  have := sq_add_abs_le (a z) (b z)
  nlinarith

end ExteriorTriple

/-! ## Bounds on the clique weights of a distinct anchor triple -/

section WeightBounds

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

local notation "C" => Spectral.projConfR K

omit [Field K] [Fintype K] [DecidableEq K] in
/-- The level mismatch `(n - 3) (n^(-1/2) - ℓ)² ≤ 9 / n²`. -/
theorem chartLevel_gap (hn : 4 ≤ S.card) :
    ((S.card - 3 : ℕ) : ℝ) * (1 / Real.sqrt S.card - chartLevel S) ^ 2 ≤
      9 / (S.card : ℝ) ^ 2 := by
  set N : ℝ := (S.card : ℝ) with hNdef
  set M : ℝ := ((S.card - 3 : ℕ) : ℝ) with hMdef
  have hMN : M = N - 3 := by rw [hMdef, hNdef, Nat.cast_sub (by omega)]; norm_num
  have hM : 0 < M := by rw [hMdef]; exact_mod_cast (by omega : 0 < S.card - 3)
  have hN : 0 < N := by linarith
  have hsM := Real.sq_sqrt hM.le
  have hsN := Real.sq_sqrt hN.le
  have hsMp := Real.sqrt_pos.mpr hM
  have hsNp := Real.sqrt_pos.mpr hN
  set r := Real.sqrt M / Real.sqrt N with hr
  have heq : M * (1 / Real.sqrt N - chartLevel S) ^ 2 = (r - 1) ^ 2 := by
    rw [chartLevel, ← hMdef, hr]
    calc M * (1 / Real.sqrt N - (Real.sqrt M)⁻¹) ^ 2 =
        (Real.sqrt M * (1 / Real.sqrt N - (Real.sqrt M)⁻¹)) ^ 2 := by rw [mul_pow, hsM]
      _ = (Real.sqrt M / Real.sqrt N - 1) ^ 2 := by
        congr 1
        field_simp
  have hr' : r = Real.sqrt (M / N) := by rw [hr, Real.sqrt_div' _ hN.le]
  have hx0 : 0 ≤ M / N := div_nonneg hM.le hN.le
  have hx1 : M / N ≤ 1 := by rw [div_le_one hN]; linarith
  have hr1 : r ≤ 1 := by rw [hr']; exact Real.sqrt_le_one.mpr hx1
  have hrx : M / N ≤ r := by
    rw [hr']
    calc M / N = Real.sqrt ((M / N) ^ 2) := (Real.sqrt_sq hx0).symm
      _ ≤ Real.sqrt (M / N) := Real.sqrt_le_sqrt (by nlinarith)
  have hgap : 1 - M / N = 3 / N := by rw [hMN]; field_simp; ring
  rw [heq]
  have h0 : 0 ≤ 1 - r := by linarith
  have h1 : 1 - r ≤ 3 / N := by linarith
  calc (r - 1) ^ 2 = (1 - r) ^ 2 := by ring
    _ ≤ (3 / N) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 9 / N ^ 2 := by ring

omit [Field K] [Fintype K] in
theorem sum_split_rest (hT : T ∈ Spectral.orderedTriples S) (f : Option K → ℝ) {B : ℝ}
    (hB : ∀ u ∈ S \ rest S T, f u ≤ B) :
    ∑ u ∈ S, f u ≤ ∑ u ∈ rest S T, f u + 3 * B := by
  rw [← Finset.sum_sdiff (rest_subset (S := S) (T := T))]
  have := Finset.sum_le_card_nsmul _ f B hB
  rw [nsmul_eq_mul, card_sdiff_rest hT] at this
  linarith

omit [Field K] [Fintype K] [DecidableEq K] in
theorem sum_sq_weightA (hn : 1 ≤ S.card) : ∑ u ∈ S, weightA S u ^ 2 = 1 := by
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hn
  simp only [weightA, div_pow, one_pow, Real.sq_sqrt hN.le, Finset.sum_const, nsmul_eq_mul]
  field_simp

omit [Field K] [Fintype K] in
theorem sum_sq_weightA' (hT : T ∈ Spectral.orderedTriples S) (hn : 4 ≤ S.card) :
    ∑ u ∈ S, weightA' S T u ^ 2 = 1 := by
  have h : ∀ u, weightA' S T u ^ 2 = 1 * (if u ∈ rest S T then chartLevel S ^ 2 else 0) :=
    fun u => by simp only [weightA']; split_ifs <;> ring
  simp only [h]
  rw [sum_ite_rest, Finset.sum_const, nsmul_eq_mul, card_rest hT, chartLevel_sq, one_mul]
  have : ((S.card - 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : S.card - 3 ≠ 0)
  field_simp

/-- Hasse on the remaining clique points, as an explicit hypothesis. -/
def HasseRest (S : Finset (Option K)) (T : Option K × Option K × Option K) : Prop :=
  ∀ a ∈ rest S T, |anchorV T a| ≤ 2

theorem sum_sq_weightB' (hT : T ∈ Spectral.orderedTriples S) (hn : 4 ≤ S.card)
    (hV : HasseRest S T) : ∑ u ∈ S, weightB' S T u ^ 2 ≤ 7 := by
  have h : ∀ u, weightB' S T u ^ 2 = 1 * (if u ∈ rest S T then
      chartLevel S ^ 2 * chartShift (anchorV T u) ^ 2 else 0) :=
    fun u => by simp only [weightB']; split_ifs <;> ring
  simp only [h]
  rw [sum_ite_rest]
  have hb : ∀ b ∈ rest S T, 1 * (chartLevel S ^ 2 * chartShift (anchorV T b) ^ 2) ≤
      chartLevel S ^ 2 * 7 := fun b hb => by
    have hv := abs_le.mp (hV b hb)
    have : chartShift (anchorV T b) ^ 2 ≤ 7 := by unfold chartShift; nlinarith
    nlinarith [sq_nonneg (chartLevel S)]
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, card_rest hT, chartLevel_sq]
  have : ((S.card - 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : S.card - 3 ≠ 0)
  field_simp

theorem abs_face_le (hq : Fintype.card K % 4 = 1) (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1)
    (hT : T ∈ Spectral.orderedTriples S) (hn : 4 ≤ S.card)
    (hr : (S.card : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ)) (hV : HasseRest S T) {u : Option K}
    (hu : u ∈ S) : |TwoCopies.face S T.1 T.2.1 T.2.2 u| ≤ 3 := by
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hN4 : (4 : ℝ) ≤ S.card := by exact_mod_cast hn
  have hc1 : ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ) ≤ 1 := by
    rw [div_le_one hs]; linarith
  have hc0 : 0 ≤ ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ) :=
    div_nonneg (by linarith) hs.le
  by_cases hur : u ∈ rest S T
  · rw [face_rest hq hS hT hur]
    have := abs_le.mp (hV u hur)
    rw [abs_le]; constructor <;> linarith
  · rw [face_anchor hq hS hT hu hur, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    rw [abs_le]; constructor <;> nlinarith

theorem sum_sq_weightB (hq : Fintype.card K % 4 = 1) (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1)
    (hT : T ∈ Spectral.orderedTriples S) (hn : 4 ≤ S.card)
    (hr : (S.card : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ)) (hV : HasseRest S T) :
    ∑ u ∈ S, weightB S T u ^ 2 ≤ 9 := by
  have hN : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hb : ∀ u ∈ S, weightB S T u ^ 2 ≤ 9 / S.card := fun u hu => by
    have h := abs_face_le hq hS hT hn hr hV hu
    simp only [weightB, div_pow, Real.sq_sqrt hN.le]
    refine div_le_div_of_nonneg_right ?_ hN.le
    nlinarith [abs_le.mp h, sq_abs (TwoCopies.face S T.1 T.2.1 T.2.2 u)]
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]
  field_simp

omit [Field K] [Fintype K] in
/-- The first exterior columns differ by `∑ (wA - wA')² ≤ 9 / n² + 3 / n`. -/
theorem sum_sq_weightA_sub (hT : T ∈ Spectral.orderedTriples S) (hn : 4 ≤ S.card) :
    ∑ u ∈ S, (weightA S - weightA' S T) u ^ 2 ≤ 9 / (S.card : ℝ) ^ 2 + 3 / S.card := by
  have hN : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  refine (sum_split_rest hT _ (B := 1 / S.card) fun u hu => ?_).trans ?_
  · have hu' := (Finset.mem_sdiff.mp hu).2
    simp only [Pi.sub_apply, weightA, weightA', hu', ite_false, sub_zero, div_pow, one_pow,
      Real.sq_sqrt hN.le, le_refl]
  · have hrest : ∑ u ∈ rest S T, (weightA S - weightA' S T) u ^ 2 =
        ((S.card - 3 : ℕ) : ℝ) * (1 / Real.sqrt S.card - chartLevel S) ^ 2 := by
      rw [← card_rest hT, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [Pi.sub_apply, weightA, weightA', hu, ite_true]
    rw [hrest]
    have := chartLevel_gap (S := S) hn
    have h3 : 3 * (1 / (S.card : ℝ)) = 3 / S.card := by ring
    linarith

/-- The second exterior columns differ by
`∑ (wB - wB')² ≤ 14 · 9 / n² + 2 (5/8 - c_S)² + 3 / n`. -/
theorem sum_sq_weightB_sub (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hT : T ∈ Spectral.orderedTriples S)
    (hn : 4 ≤ S.card) (hr : (S.card : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ))
    (hV : HasseRest S T) :
    ∑ u ∈ S, (weightB S T - weightB' S T) u ^ 2 ≤ 14 * (9 / (S.card : ℝ) ^ 2) +
      2 * (5 / 8 - ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ)) ^ 2 + 3 / S.card := by
  have hN : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  set e := 5 / 8 - ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ)
  set g := 1 / Real.sqrt S.card - chartLevel S
  refine (sum_split_rest hT _ (B := 1 / S.card) fun u hu => ?_).trans ?_
  · obtain ⟨huS, hu'⟩ := Finset.mem_sdiff.mp hu
    simp only [Pi.sub_apply, weightB, weightB', hu', ite_false, sub_zero, div_pow,
      Real.sq_sqrt hN.le]
    rw [face_anchor hq hS hT huS hu', div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hN4 : (4 : ℝ) ≤ S.card := by exact_mod_cast hn
    have hq2 : (S.card : ℝ) ^ 2 ≤ Fintype.card K := by
      have := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card K) : (0 : ℝ) ≤ Fintype.card K)
      nlinarith
    have hq0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
    have hf : (-((S.card : ℝ) - 2)) ^ 2 / Fintype.card K ≤ 1 := by
      rw [div_le_one hq0]
      nlinarith
    exact div_le_div_of_nonneg_right hf hN.le
  · have hb : ∀ u ∈ rest S T, (weightB S T - weightB' S T) u ^ 2 ≤
        2 * 7 * g ^ 2 + 2 * e ^ 2 / S.card := fun u hu => by
      have hv := abs_le.mp (hV u hu)
      have hsN := Real.sq_sqrt hN.le
      have hsNp := Real.sqrt_pos.mpr hN
      have hval : (weightB S T - weightB' S T) u =
          chartShift (anchorV T u) * g + e / Real.sqrt S.card := by
        simp only [Pi.sub_apply, weightB, weightB', hu, ite_true, face_rest hq hS hT hu,
          chartShift, g, e]
        field_simp
        ring
      rw [hval]
      have hc : chartShift (anchorV T u) ^ 2 ≤ 7 := by unfold chartShift; nlinarith
      have h2 : (e / Real.sqrt S.card) ^ 2 = e ^ 2 / S.card := by rw [div_pow, hsN]
      have h3 : (chartShift (anchorV T u) * g) ^ 2 ≤ 7 * g ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hc (sq_nonneg g)
      have h4 : (chartShift (anchorV T u) * g + e / Real.sqrt S.card) ^ 2 ≤
          2 * (chartShift (anchorV T u) * g) ^ 2 + 2 * (e / Real.sqrt S.card) ^ 2 := by
        nlinarith [sq_nonneg (chartShift (anchorV T u) * g - e / Real.sqrt S.card)]
      rw [h2] at h4
      have h5 : 2 * e ^ 2 / (S.card : ℝ) = 2 * (e ^ 2 / S.card) := by ring
      linarith
    have hsum := Finset.sum_le_card_nsmul _ _ _ hb
    rw [nsmul_eq_mul, card_rest hT] at hsum
    have hgap : ((S.card - 3 : ℕ) : ℝ) * g ^ 2 ≤ 9 / (S.card : ℝ) ^ 2 := chartLevel_gap hn
    have hM : ((S.card - 3 : ℕ) : ℝ) ≤ S.card := by exact_mod_cast Nat.sub_le _ _
    have hM0 : (0 : ℝ) ≤ ((S.card - 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((S.card - 3 : ℕ) : ℝ) * (2 * e ^ 2 / S.card) ≤ 2 * e ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hN]
      nlinarith [sq_nonneg e]
    have hexp : ((S.card - 3 : ℕ) : ℝ) * (2 * 7 * g ^ 2 + 2 * e ^ 2 / S.card) =
        14 * (((S.card - 3 : ℕ) : ℝ) * g ^ 2) +
          ((S.card - 3 : ℕ) : ℝ) * (2 * e ^ 2 / S.card) := by ring
    have h3 : 3 * (1 / (S.card : ℝ)) = 3 / S.card := by ring
    linarith

end WeightBounds

/-! ## The exterior comparison averaged over anchor triples -/

section ExteriorAverage

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

local notation "C" => Spectral.projConfR K

/-- The error of the exterior comparison on one distinct triple:
`15 · 9 / n² + 2 (5/8 - c_S)² + 6 / n` with `c_S = (n - 4) / √q`. -/
def exteriorErr (S : Finset (Option K)) : ℝ :=
  15 * (9 / (S.card : ℝ) ^ 2) +
    2 * (5 / 8 - ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ)) ^ 2 + 6 / S.card

/-- The exterior comparison on one distinct anchor triple:
`(finite row - chart row)² ≤ 144 m² · exteriorErr`. -/
theorem sq_finiteExteriorRow_sub_le (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hT : T ∈ Spectral.orderedTriples S)
    (hn : 4 ≤ S.card) (hr : (S.card : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ))
    (hV : HasseRest S T) (hout : ∀ z ∈ Sᶜ, |TwoCopies.outside T.1 T.2.1 T.2.2 z| ≤ 2)
    {m : ℝ} (hm : ∀ t : ℝ, ∀ i j, |energyCoeff t i j| ≤ m) :
    (finiteExteriorRow S T - chartExteriorRowEnergy chartShift S T) ^ 2 ≤
      144 * m ^ 2 * exteriorErr S := by
  rw [finiteExteriorRow_eq hq hT hout, chartExteriorRowEnergy_eq_cliqueSum hq hS hT hn,
    ← Finset.sum_sub_distrib]
  set s := Sᶜ.filter (SignsAgree T)
  refine (sq_sum_exterior_sub_le hm s (fun z => C z T.1 * anchorV T z)
    (cliqueSum S (weightA S)) (cliqueSum S (weightB S T)) (cliqueSum S (weightA' S T))
    (cliqueSum S (weightB' S T))).trans ?_
  have hX : ∑ z ∈ s, ((cliqueSum S (weightA S) z - cliqueSum S (weightA' S T) z) ^ 2 +
      (cliqueSum S (weightB S T) z - cliqueSum S (weightB' S T) z) ^ 2) ≤
      15 * (9 / (S.card : ℝ) ^ 2) +
        2 * (5 / 8 - ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ)) ^ 2 + 6 / S.card := by
    have h1 : ∑ z ∈ s, (cliqueSum S (weightA S) z - cliqueSum S (weightA' S T) z) ^ 2 ≤
        9 / (S.card : ℝ) ^ 2 + 3 / S.card := by
      simp only [cliqueSum_sub]
      exact (sum_sq_cliqueSum_le hq s _).trans (sum_sq_weightA_sub hT hn)
    have h2 : ∑ z ∈ s, (cliqueSum S (weightB S T) z - cliqueSum S (weightB' S T) z) ^ 2 ≤
        14 * (9 / (S.card : ℝ) ^ 2) +
          2 * (5 / 8 - ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ)) ^ 2 +
            3 / S.card := by
      simp only [cliqueSum_sub]
      exact (sum_sq_cliqueSum_le hq s _).trans (sum_sq_weightB_sub hq hS hT hn hr hV)
    rw [Finset.sum_add_distrib]
    exact (add_le_add h1 h2).trans (le_of_eq (by ring))
  have hY : ∑ z ∈ s, (cliqueSum S (weightA S) z ^ 2 + cliqueSum S (weightB S T) z ^ 2 +
      cliqueSum S (weightA' S T) z ^ 2 + cliqueSum S (weightB' S T) z ^ 2) ≤ 18 := by
    simp only [Finset.sum_add_distrib]
    have h1 := (sum_sq_cliqueSum_le hq s (weightA S)).trans
      (sum_sq_weightA (S := S) (by omega)).le
    have h2 := (sum_sq_cliqueSum_le hq s (weightB S T)).trans (sum_sq_weightB hq hS hT hn hr hV)
    have h3 := (sum_sq_cliqueSum_le hq s (weightA' S T)).trans (sum_sq_weightA' hT hn).le
    have h4 := (sum_sq_cliqueSum_le hq s (weightB' S T)).trans (sum_sq_weightB' hT hn hV)
    linarith
  have hX0 : 0 ≤ ∑ z ∈ s, ((cliqueSum S (weightA S) z - cliqueSum S (weightA' S T) z) ^ 2 +
      (cliqueSum S (weightB S T) z - cliqueSum S (weightB' S T) z) ^ 2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hY0 : 0 ≤ ∑ z ∈ s, (cliqueSum S (weightA S) z ^ 2 + cliqueSum S (weightB S T) z ^ 2 +
      cliqueSum S (weightA' S T) z ^ 2 + cliqueSum S (weightB' S T) z ^ 2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [exteriorErr]
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  calc m ^ 2 * ((2 * _) * (4 * _)) ≤ m ^ 2 * ((2 * (15 * (9 / (S.card : ℝ) ^ 2) +
        2 * (5 / 8 - ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ)) ^ 2 +
          6 / S.card)) * (4 * 18)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) (by linarith)
          (by linarith)) hm2
    _ = _ := by ring

/-- The chart exterior energy of one distinct triple is at most `16 m` in absolute value. -/
theorem abs_chartExteriorRowEnergy_le (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hT : T ∈ Spectral.orderedTriples S)
    (hn : 4 ≤ S.card) (hV : HasseRest S T) {m : ℝ}
    (hm : ∀ t : ℝ, ∀ i j, |energyCoeff t i j| ≤ m) :
    |chartExteriorRowEnergy chartShift S T| ≤ 16 * m := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0 0)
  rw [chartExteriorRowEnergy_eq_cliqueSum hq hS hT hn]
  refine (abs_sum_exterior_le hm _ _ _ _).trans ?_
  simp only [Finset.sum_add_distrib]
  have h3 := (sum_sq_cliqueSum_le hq (Sᶜ.filter (SignsAgree T)) (weightA' S T)).trans
    (sum_sq_weightA' hT hn).le
  have h4 := (sum_sq_cliqueSum_le hq (Sᶜ.filter (SignsAgree T)) (weightB' S T)).trans
    (sum_sq_weightB' hT hn hV)
  nlinarith

/-- The finite exterior energy averaged over distinct anchor triples only. -/
def finiteExteriorDistinct (S : Finset (Option K)) : ℝ :=
  𝔼 T ∈ Spectral.orderedTriples S, finiteExteriorRow S T

/-- The part of the finite exterior energy carried by repeated anchors `(i, j, k) ∈ S³` with
a coincidence. On such a triple the paired face `(q + 1 - n) / √q` enters the second column. -/
def finiteExteriorRepeated (S : Finset (Option K)) : ℝ :=
  (∑ T ∈ (S ×ˢ S ×ˢ S) \ Spectral.orderedTriples S, finiteExteriorRow S T) /
    (S.card : ℝ) ^ 3

omit [Field K] [Fintype K] [DecidableEq K] in
theorem marks_eq_expect {α : Type*} (S : Finset α) (g : α → α → α → ℝ) :
    𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 k ∈ S, g i j k = 𝔼 T ∈ S ×ˢ S ×ˢ S, g T.1 T.2.1 T.2.2 := by
  simp only [Finset.expect_product]

omit [Field K] [Fintype K] in
theorem orderedTriples_subset : Spectral.orderedTriples S ⊆ S ×ˢ S ×ˢ S :=
  Finset.filter_subset _ _

omit [Field K] [Fintype K] in
theorem card_orderedTriples_real (hn : 3 ≤ S.card) :
    ((Spectral.orderedTriples S).card : ℝ) =
      (S.card : ℝ) * ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) := by
  rw [Spectral.card_orderedTriples]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
  push_cast [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_sub (by omega : 2 ≤ S.card)]
  ring

omit [Field K] [Fintype K] [DecidableEq K] in
theorem card_cube_real : ((S ×ˢ S ×ˢ S).card : ℝ) = (S.card : ℝ) ^ 3 := by
  simp only [Finset.card_product]
  push_cast
  ring

omit [Field K] [Fintype K] in
/-- At most a fraction `3 / n` of `S³` has a repeated anchor. -/
theorem one_sub_card_orderedTriples_le (hn : 3 ≤ S.card) :
    1 - ((Spectral.orderedTriples S).card : ℝ) / (S.card : ℝ) ^ 3 ≤ 3 / S.card ∧
      0 ≤ 1 - ((Spectral.orderedTriples S).card : ℝ) / (S.card : ℝ) ^ 3 := by
  have hN : (3 : ℝ) ≤ S.card := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < S.card := by linarith
  rw [card_orderedTriples_real hn]
  constructor
  · rw [sub_le_iff_le_add, div_add_div _ _ hN0.ne' (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  · rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith

omit [Field K] [Fintype K] in
theorem expect_cube_eq (hn : 3 ≤ S.card) (F : Option K × Option K × Option K → ℝ) :
    𝔼 T ∈ S ×ˢ S ×ˢ S, F T = ((Spectral.orderedTriples S).card : ℝ) / (S.card : ℝ) ^ 3 *
      𝔼 T ∈ Spectral.orderedTriples S, F T +
        (∑ T ∈ (S ×ˢ S ×ˢ S) \ Spectral.orderedTriples S, F T) / (S.card : ℝ) ^ 3 := by
  have hord : (0 : ℝ) < (Spectral.orderedTriples S).card := by
    rw [card_orderedTriples_real hn]
    have hN : (3 : ℝ) ≤ S.card := by exact_mod_cast hn
    have h2 : (0 : ℝ) < (S.card : ℝ) - 2 := by linarith
    have h1 : (0 : ℝ) < (S.card : ℝ) - 1 := by linarith
    have h0 : (0 : ℝ) < (S.card : ℝ) := by linarith
    exact mul_pos (mul_pos h0 h1) h2
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, card_cube_real,
    ← Finset.sum_sdiff (orderedTriples_subset (S := S))]
  field_simp
  ring

theorem finiteExteriorEnergy_eq_split (hn : 3 ≤ S.card) :
    finiteExteriorEnergy S = ((Spectral.orderedTriples S).card : ℝ) / (S.card : ℝ) ^ 3 *
      finiteExteriorDistinct S + finiteExteriorRepeated S := by
  rw [finiteExteriorEnergy, TwoCopies.outerRows, TwoCopies.marks, marks_eq_expect]
  exact expect_cube_eq hn (finiteExteriorRow S)

/-- The exterior comparison for a clique: if `144 m² · exteriorErr ≤ ε²`, then
`finiteExteriorEnergy ≤ chartExteriorEnergy + finiteExteriorRepeated + ε + 48 m / n`. -/
theorem finiteExteriorEnergy_le (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hn : 4 ≤ S.card)
    (hr : (S.card : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ))
    (hV : ∀ T ∈ Spectral.orderedTriples S, HasseRest S T)
    (hout : ∀ T ∈ Spectral.orderedTriples S, ∀ z ∈ Sᶜ,
      |TwoCopies.outside T.1 T.2.1 T.2.2 z| ≤ 2)
    {m : ℝ} (hm : ∀ t : ℝ, ∀ i j, |energyCoeff t i j| ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : 144 * m ^ 2 * exteriorErr S ≤ ε ^ 2) :
    finiteExteriorEnergy S ≤ chartExteriorEnergy chartShift S + finiteExteriorRepeated S + ε +
      48 * m / S.card := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0 0)
  have hN : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hdist : |finiteExteriorDistinct S - chartExteriorEnergy chartShift S| ≤ ε := by
    rw [finiteExteriorDistinct, chartExteriorEnergy, ← Finset.expect_sub_distrib]
    refine abs_expect_le (fun T hT => abs_le_of_sq_le_sq ?_ hε) hε
    exact (sq_finiteExteriorRow_sub_le hq hS hT hn hr (hV T hT) (hout T hT) hm).trans herr
  have hchart : |chartExteriorEnergy chartShift S| ≤ 16 * m :=
    abs_expect_le (fun T hT => abs_chartExteriorRowEnergy_le hq hS hT hn (hV T hT) hm)
      (by positivity)
  obtain ⟨h1, h0⟩ := one_sub_card_orderedTriples_le (S := S) (by omega)
  set ρ := ((Spectral.orderedTriples S).card : ℝ) / (S.card : ℝ) ^ 3
  rw [finiteExteriorEnergy_eq_split (by omega)]
  have hρ1 : ρ ≤ 1 := by linarith
  have hρ0 : 0 ≤ ρ := by positivity
  have hsplit : ρ * finiteExteriorDistinct S = ρ * (finiteExteriorDistinct S -
      chartExteriorEnergy chartShift S) - (1 - ρ) * chartExteriorEnergy chartShift S +
        chartExteriorEnergy chartShift S := by ring
  have e1 : ρ * (finiteExteriorDistinct S - chartExteriorEnergy chartShift S) ≤ ε := by
    have := abs_le.mp hdist
    nlinarith
  have e2 : -((1 - ρ) * chartExteriorEnergy chartShift S) ≤ 48 * m / S.card := by
    have hc := abs_le.mp hchart
    have : (1 - ρ) * (16 * m) ≤ 3 / S.card * (16 * m) := mul_le_mul_of_nonneg_right h1
      (by positivity)
    have h48 : 3 / (S.card : ℝ) * (16 * m) = 48 * m / S.card := by ring
    nlinarith
  linarith

end ExteriorAverage

/-! ## The interior comparison -/

section Interior

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

local notation "C" => Spectral.projConfR K

/-- Uniform continuity of the clamped row energy on `[-3, 3] × [-8, 8]⁴`. -/
theorem exists_delta_energy {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t t' : ℝ, ∀ v v' : Fin 4 → ℝ, |t| ≤ 3 → |t'| ≤ 3 → (∀ i, |v i| ≤ 8) →
      (∀ i, |v' i| ≤ 8) → |t - t'| < δ → (∀ i, |v i - v' i| < δ) →
        |fiveCertEnergy (clamp2 t) v - fiveCertEnergy (clamp2 t') v'| < η := by
  set Kb : Set (ℝ × (Fin 4 → ℝ)) := Set.Icc (-3 : ℝ) 3 ×ˢ Metric.closedBall 0 8
  have hK : IsCompact Kb := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hu := hK.uniformContinuousOn_of_continuous continuous_clampedEnergy.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  refine ⟨δ, hδ, fun t t' v v' ht ht' hv hv' htt hvv => ?_⟩
  have mem : ∀ (t : ℝ) (v : Fin 4 → ℝ), |t| ≤ 3 → (∀ i, |v i| ≤ 8) → (t, v) ∈ Kb :=
    fun t v ht hv => ⟨abs_le.mp ht, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
        rw [Real.norm_eq_abs]
        exact hv i⟩
  have hd : dist (t, v) (t', v') < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq]
      exact htt
    · exact (dist_pi_lt_iff hδ).mpr fun i => by
        rw [Real.dist_eq]
        exact hvv i
  have := h _ (mem t v ht hv) _ (mem t' v' ht' hv') hd
  rwa [Real.dist_eq] at this

/-- The finite interior row energy at independent marks `(T, a)`. -/
def finiteInnerRow (S : Finset (Option K)) (T : Option K × Option K × Option K)
    (a : Option K) : ℝ :=
  fiveCertEnergy (clamp2 (TwoCopies.vertex S T.1 T.2.1 T.2.2 a))
    ![1, clamp2 (TwoCopies.vertex S T.1 T.2.1 T.2.2 a) - 5 / 8, 5 / 8,
      5 / 8 * TwoCopies.mean S T.1 T.2.1 T.2.2]

/-- The chart interior row energy at a distinct anchor triple `T` and a remaining point `a`. -/
def chartInnerRow (S : Finset (Option K)) (T : Option K × Option K × Option K)
    (a : Option K) : ℝ :=
  fiveCertEnergy (clamp2 (anchorV T a)) ![1, chartShift (anchorV T a),
    ((S.card - 4 : ℕ) : ℝ) / Real.sqrt (Fintype.card K : ℝ),
    (∑ b ∈ rest S T, chartShift (anchorV T b) - chartShift (anchorV T a)) /
      Real.sqrt (Fintype.card K : ℝ)]

theorem finiteInteriorEnergy_eq_expect (S : Finset (Option K)) :
    finiteInteriorEnergy S = 𝔼 T ∈ S ×ˢ S ×ˢ S, 𝔼 a ∈ S, finiteInnerRow S T a := by
  rw [finiteInteriorEnergy, TwoCopies.innerRows, TwoCopies.marks, marks_eq_expect]
  rfl

theorem chartInteriorEnergy_eq_expect (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hn : 4 ≤ S.card) :
    chartInteriorEnergy chartShift S =
      𝔼 T ∈ Spectral.orderedTriples S, 𝔼 a ∈ rest S T, chartInnerRow S T a := by
  rw [chartInteriorEnergy]
  refine Finset.expect_congr rfl fun T hT => ?_
  rw [chartInteriorRowEnergy_eq hq hS hT hn, Finset.expect_eq_sum_div_card, chartLevel_sq,
    card_rest hT, inv_mul_eq_div]
  rfl

theorem abs_finiteInnerRow_le {m : ℝ} (hm : ∀ t : ℝ, ∀ i j, |energyCoeff t i j| ≤ m)
    {a : Option K} (hmean : |TwoCopies.mean S T.1 T.2.1 T.2.2| ≤ 7) :
    |finiteInnerRow S T a| ≤ 75 * m := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0 0)
  refine (abs_fiveCertEnergy_clamp2_le hm _ _).trans ?_
  have hc := abs_le.mp (abs_le.mpr (clamp2_mem_Icc (TwoCopies.vertex S T.1 T.2.1 T.2.2 a)))
  have hs : ∑ i, |(![1, clamp2 (TwoCopies.vertex S T.1 T.2.1 T.2.2 a) - 5 / 8, 5 / 8,
      5 / 8 * TwoCopies.mean S T.1 T.2.1 T.2.2] : Fin 4 → ℝ) i| ≤ 69 / 8 := by
    simp only [Fin.sum_univ_four, Matrix.cons_val, abs_one]
    have h1 : |clamp2 (TwoCopies.vertex S T.1 T.2.1 T.2.2 a) - 5 / 8| ≤ 21 / 8 := by
      rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
    have h2 : |(5 / 8 : ℝ) * TwoCopies.mean S T.1 T.2.1 T.2.2| ≤ 35 / 8 := by
      rw [abs_mul]; norm_num; linarith
    norm_num at h1 h2 ⊢
    linarith
  have h0 : 0 ≤ ∑ i, |(![1, clamp2 (TwoCopies.vertex S T.1 T.2.1 T.2.2 a) - 5 / 8, 5 / 8,
      5 / 8 * TwoCopies.mean S T.1 T.2.1 T.2.2] : Fin 4 → ℝ) i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have := pow_le_pow_left₀ h0 hs 2
  nlinarith

/-- The fourth interior coordinates: `|c m_T - w₄| ≤ 2 |5/8 - n/√q| + 6/√q`. -/
theorem abs_fourth_sub_le (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hT : T ∈ Spectral.orderedTriples S)
    (hn : 4 ≤ S.card) (hV : HasseRest S T) {a : Option K} (ha : a ∈ rest S T) :
    |5 / 8 * TwoCopies.mean S T.1 T.2.1 T.2.2 -
        (∑ b ∈ rest S T, chartShift (anchorV T b) - chartShift (anchorV T a)) /
          Real.sqrt (Fintype.card K : ℝ)| ≤
      2 * |5 / 8 - (S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ)| +
        6 / Real.sqrt (Fintype.card K : ℝ) := by
  have hN : (4 : ℝ) ≤ S.card := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < S.card := by linarith
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  set n : ℝ := (S.card : ℝ) with hn_def
  set sq := Real.sqrt (Fintype.card K : ℝ)
  set sV := ∑ b ∈ rest S T, anchorV T b
  have hsum : ∑ b ∈ rest S T, chartShift (anchorV T b) = sV - (n - 3) * (5 / 8) := by
    simp only [chartShift, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_rest hT,
      Nat.cast_sub (three_le_card hT), sV, n]
    norm_num
  have key : 5 / 8 * TwoCopies.mean S T.1 T.2.1 T.2.2 -
      (∑ b ∈ rest S T, chartShift (anchorV T b) - chartShift (anchorV T a)) / sq =
      (5 / 8 - n / sq) * (sV / n) - 15 / (4 * n * sq) + anchorV T a / sq := by
    rw [mean_eq hq hS hT, hsum]
    simp only [chartShift]
    field_simp
    ring
  rw [key]
  have hsV : |sV| ≤ 2 * n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_card_nsmul (rest S T) (fun b => |anchorV T b|) 2 hV
    rw [nsmul_eq_mul, card_rest hT, Nat.cast_sub (three_le_card hT)] at this
    push_cast at this
    linarith
  have hsVn : |sV / n| ≤ 2 := by
    rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    linarith
  have ha2 := hV a ha
  have h15 : 15 / (4 * n * sq) ≤ 4 / sq := by
    rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith
  have h1 : |(5 / 8 - n / sq) * (sV / n)| ≤ 2 * |5 / 8 - n / sq| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hsVn (abs_nonneg _)
  have h3 : |anchorV T a / sq| ≤ 2 / sq := by
    rw [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right ha2 hs.le
  have h15' : |15 / (4 * n * sq)| ≤ 4 / sq := by
    rw [abs_of_pos (by positivity)]
    exact h15
  calc |(5 / 8 - n / sq) * (sV / n) - 15 / (4 * n * sq) + anchorV T a / sq|
      ≤ |(5 / 8 - n / sq) * (sV / n)| + |15 / (4 * n * sq)| + |anchorV T a / sq| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2 * |5 / 8 - n / sq| + 4 / sq + 2 / sq := by linarith
    _ = 2 * |5 / 8 - n / sq| + 6 / sq := by ring

/-- The pointwise interior comparison at a distinct anchor triple `T` and `a ∈ rest`. -/
theorem abs_finiteInnerRow_sub_chartInnerRow_lt (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hT : T ∈ Spectral.orderedTriples S)
    (hn : 4 ≤ S.card) (hr : (S.card : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ))
    (hV : HasseRest S T) (hmean : |TwoCopies.mean S T.1 T.2.1 T.2.2| ≤ 7)
    {a : Option K} (ha : a ∈ rest S T) {δ η : ℝ}
    (hδ : ∀ t t' : ℝ, ∀ v v' : Fin 4 → ℝ, |t| ≤ 3 → |t'| ≤ 3 → (∀ i, |v i| ≤ 8) →
      (∀ i, |v' i| ≤ 8) → |t - t'| < δ → (∀ i, |v i - v' i| < δ) →
        |fiveCertEnergy (clamp2 t) v - fiveCertEnergy (clamp2 t') v'| < η)
    (hδpos : 0 < δ)
    (h1 : 3 / Real.sqrt (Fintype.card K : ℝ) < δ) (h1' : 3 / Real.sqrt (Fintype.card K : ℝ) ≤ 1)
    (h2 : |5 / 8 - ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ)| < δ)
    (h3 : 2 * |5 / 8 - (S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ)| +
      6 / Real.sqrt (Fintype.card K : ℝ) < δ) :
    |finiteInnerRow S T a - chartInnerRow S T a| < η := by
  have hN : (4 : ℝ) ≤ S.card := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hva := abs_le.mp (hV a ha)
  have h3s : 0 < 3 / Real.sqrt (Fintype.card K : ℝ) := by positivity
  have hvert := vertex_rest hq hS hT ha
  have hcast : ((S.card - 4 : ℕ) : ℝ) = (S.card : ℝ) - 4 := by
    rw [Nat.cast_sub hn]; norm_num
  have hcS0 : 0 ≤ ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ) :=
    div_nonneg (by linarith) hs.le
  have hcS1 : ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ) ≤ 1 := by
    rw [div_le_one hs]; linarith
  have hclamp : |clamp2 (TwoCopies.vertex S T.1 T.2.1 T.2.2 a) - anchorV T a| ≤
      3 / Real.sqrt (Fintype.card K : ℝ) := by
    have := abs_clamp2_sub_clamp2_le (anchorV T a + 3 / Real.sqrt (Fintype.card K : ℝ))
      (anchorV T a)
    rw [clamp2_eq_self (abs_le.mp (hV a ha)), add_sub_cancel_left, abs_of_pos h3s] at this
    rw [hvert]
    exact this
  have hc := clamp2_mem_Icc (TwoCopies.vertex S T.1 T.2.1 T.2.2 a)
  have h4 := abs_fourth_sub_le hq hS hT hn hV ha
  have hw4 : |(∑ b ∈ rest S T, chartShift (anchorV T b) - chartShift (anchorV T a)) /
      Real.sqrt (Fintype.card K : ℝ)| ≤ 8 := by
    have hb : |∑ b ∈ rest S T, chartShift (anchorV T b) - chartShift (anchorV T a)| ≤
        3 * S.card := by
      refine (abs_sub _ _).trans ?_
      have hsum : |∑ b ∈ rest S T, chartShift (anchorV T b)| ≤ 3 * ((S.card : ℝ) - 3) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have := Finset.sum_le_card_nsmul (rest S T) (fun b => |chartShift (anchorV T b)|) 3
          fun b hb => by
            have := abs_le.mp (hV b hb)
            simp only [chartShift]; rw [abs_le]; constructor <;> linarith
        rw [nsmul_eq_mul, card_rest hT, Nat.cast_sub (three_le_card hT)] at this
        push_cast at this
        linarith
      have : |chartShift (anchorV T a)| ≤ 3 := by
        simp only [chartShift]; rw [abs_le]; constructor <;> linarith
      linarith
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    nlinarith
  unfold finiteInnerRow chartInnerRow
  apply hδ
  · rw [hvert]
    rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · intro i
    fin_cases i
    · simp
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
    · simp only [Fin.reduceFinMk, Matrix.cons_val]; norm_num
    · simp only [Fin.reduceFinMk, Matrix.cons_val, abs_mul]; norm_num; linarith
  · intro i
    fin_cases i
    · simp
    · simp only [Fin.reduceFinMk, Matrix.cons_val, chartShift]
      rw [abs_le]; constructor <;> linarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val, hcast]
      rw [abs_le]; constructor <;> linarith
    · simpa using hw4
  · rw [hvert, add_sub_cancel_left, abs_of_pos h3s]
    exact h1
  · intro i
    fin_cases i
    · simpa using hδpos
    · simp only [Fin.reduceFinMk, Matrix.cons_val, chartShift]
      rw [show clamp2 (TwoCopies.vertex S T.1 T.2.1 T.2.2 a) - 5 / 8 - (anchorV T a - 5 / 8) =
        clamp2 (TwoCopies.vertex S T.1 T.2.1 T.2.2 a) - anchorV T a by ring]
      linarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val, hcast]
      exact h2
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      linarith

/-- The interior comparison for a clique. -/
theorem abs_finiteInteriorEnergy_sub_le (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hn : 4 ≤ S.card)
    (hr : (S.card : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ))
    (hV : ∀ T ∈ Spectral.orderedTriples S, HasseRest S T)
    (hmean : ∀ T ∈ S ×ˢ S ×ˢ S, |TwoCopies.mean S T.1 T.2.1 T.2.2| ≤ 7)
    {m : ℝ} (hm : ∀ t : ℝ, ∀ i j, |energyCoeff t i j| ≤ m) {δ η : ℝ}
    (hδ : ∀ t t' : ℝ, ∀ v v' : Fin 4 → ℝ, |t| ≤ 3 → |t'| ≤ 3 → (∀ i, |v i| ≤ 8) →
      (∀ i, |v' i| ≤ 8) → |t - t'| < δ → (∀ i, |v i - v' i| < δ) →
        |fiveCertEnergy (clamp2 t) v - fiveCertEnergy (clamp2 t') v'| < η)
    (hδpos : 0 < δ) (hη : 0 ≤ η)
    (h1 : 3 / Real.sqrt (Fintype.card K : ℝ) < δ) (h1' : 3 / Real.sqrt (Fintype.card K : ℝ) ≤ 1)
    (h2 : |5 / 8 - ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ)| < δ)
    (h3 : 2 * |5 / 8 - (S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ)| +
      6 / Real.sqrt (Fintype.card K : ℝ) < δ) :
    |finiteInteriorEnergy S - chartInteriorEnergy chartShift S| ≤ η + 12 * (75 * m) / S.card := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0 0)
  have hN : (4 : ℝ) ≤ S.card := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < S.card := by linarith
  set B := 75 * m
  have hB : 0 ≤ B := by positivity
  rw [finiteInteriorEnergy_eq_expect, chartInteriorEnergy_eq_expect hq hS hn]
  set hF := fun T => 𝔼 a ∈ S, finiteInnerRow S T a
  set hC := fun T => 𝔼 a ∈ rest S T, chartInnerRow S T a
  have hFB : ∀ T ∈ S ×ˢ S ×ˢ S, |hF T| ≤ B := fun T hT =>
    abs_expect_le (fun a _ => abs_finiteInnerRow_le hm (hmean T hT)) hB
  have hord_ne : (Spectral.orderedTriples S).Nonempty := by
    rw [← Finset.card_pos, Spectral.card_orderedTriples]
    exact Nat.descFactorial_pos.mpr (by omega)
  have hA := abs_expect_sub_expect_le (orderedTriples_subset (S := S)) hord_ne hFB
  obtain ⟨hρ, -⟩ := one_sub_card_orderedTriples_le (S := S) (by omega)
  have hratio : (((S ×ˢ S ×ˢ S).card : ℝ) - (Spectral.orderedTriples S).card) /
      (S ×ˢ S ×ˢ S).card ≤ 3 / S.card := by
    rw [card_cube_real, sub_div, div_self (by positivity)]
    exact hρ
  have hT' : ∀ T ∈ Spectral.orderedTriples S, |hF T - hC T| ≤ 6 * B / S.card + η := by
    intro T hT
    have hrest_ne : (rest S T).Nonempty := by
      rw [← Finset.card_pos, card_rest hT]
      omega
    have hgF : ∀ a ∈ S, |finiteInnerRow S T a| ≤ B := fun a _ =>
      abs_finiteInnerRow_le hm (hmean T (orderedTriples_subset hT))
    have hA' := abs_expect_sub_expect_le rest_subset hrest_ne hgF
    have hr3 : ((S.card : ℝ) - (rest S T).card) / S.card = 3 / S.card := by
      rw [card_rest hT, Nat.cast_sub (three_le_card hT)]
      push_cast
      ring_nf
    rw [hr3] at hA'
    have hpt : |𝔼 a ∈ rest S T, (finiteInnerRow S T a - chartInnerRow S T a)| ≤ η :=
      abs_expect_le (fun a ha => (abs_finiteInnerRow_sub_chartInnerRow_lt hq hS hT hn hr
        (hV T hT) (hmean T (orderedTriples_subset hT)) ha hδ hδpos h1 h1' h2 h3).le) hη
    rw [Finset.expect_sub_distrib] at hpt
    have e : hF T - hC T = (𝔼 a ∈ S, finiteInnerRow S T a -
        𝔼 a ∈ rest S T, finiteInnerRow S T a) +
          (𝔼 a ∈ rest S T, finiteInnerRow S T a - 𝔼 a ∈ rest S T, chartInnerRow S T a) := by
      simp only [hF, hC]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : 2 * (3 / (S.card : ℝ)) * B = 6 * B / S.card := by ring
    linarith
  have hmid : |𝔼 T ∈ Spectral.orderedTriples S, (hF T - hC T)| ≤ 6 * B / S.card + η :=
    abs_expect_le hT' (by positivity)
  rw [Finset.expect_sub_distrib] at hmid
  have e : 𝔼 T ∈ S ×ˢ S ×ˢ S, hF T - 𝔼 T ∈ Spectral.orderedTriples S, hC T =
      (𝔼 T ∈ S ×ˢ S ×ˢ S, hF T - 𝔼 T ∈ Spectral.orderedTriples S, hF T) +
        (𝔼 T ∈ Spectral.orderedTriples S, hF T - 𝔼 T ∈ Spectral.orderedTriples S, hC T) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hA2 : 2 * ((((S ×ˢ S ×ˢ S).card : ℝ) - (Spectral.orderedTriples S).card) /
      (S ×ˢ S ×ˢ S).card) * B ≤ 2 * (3 / S.card) * B :=
    mul_le_mul_of_nonneg_right (by linarith) hB
  have : 2 * (3 / (S.card : ℝ)) * B + (6 * B / S.card + η) = η + 12 * B / S.card := by ring
  linarith

end Interior

/-! ## Prime fields and clique sequences at ratio `5 / 8` -/

section Sequences

/-- Hasse bounds every quartet value at a distinct anchor triple and a remaining point. -/
theorem hasseRest_of_prime {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} {T : Option (ZMod p) × Option (ZMod p) × Option (ZMod p)}
    (hT : T ∈ Spectral.orderedTriples S) : HasseRest S T := fun a ha => by
  obtain ⟨-, h01, h02, h12⟩ := anchors_mem hT
  obtain ⟨-, ha0, ha1, ha2⟩ := mem_rest.mp ha
  exact abs_quartetV_le_two_of_distinct hp4 h01 h02 h12 (Ne.symm ha0) (Ne.symm ha1)
    (Ne.symm ha2)

/-- The limits used along a prime clique sequence at ratio `5 / 8`: `1 / n → 0`, `1 / √p → 0`,
`n / √p → 5 / 8` and `(n - 4) / √p → 5 / 8`. -/
theorem seq_limits (seq : PrimeCliqueSeq) (hp_top : Tendsto seq.p atTop atTop)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (5 / 8))) :
    Tendsto (fun k => 1 / ((seq.S k).card : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun k => 1 / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun k => (((seq.S k).card : ℝ) - 4) / Real.sqrt (seq.p k : ℝ)) atTop
        (𝓝 (5 / 8)) := by
  have hn : Tendsto (fun k => ((seq.S k).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp seq.card_tendsto
  have hs : Tendsto (fun k => Real.sqrt (seq.p k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hp_top)
  have hn0 : Tendsto (fun k => 1 / ((seq.S k).card : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hn).congr fun k => by simp [one_div]
  have hs0 : Tendsto (fun k => 1 / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hs).congr fun k => by simp [one_div]
  refine ⟨hn0, hs0, ?_⟩
  have h := hratio.sub (hs0.const_mul 4)
  simp only [mul_zero, sub_zero] at h
  refine h.congr fun k => ?_
  ring

theorem eventually_lt_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ k in atTop, f k < δ :=
  hf.eventually (gt_mem_nhds hδ)

/-- `hcomp_int`, unconditionally: along every prime clique sequence at ratio `5 / 8`, the finite
independent-mark interior energy exceeds the chart interior energy with `D(t) = t - 5/8` by at
most `o(1)`. -/
theorem eventually_finiteInteriorEnergy_le (seq : PrimeCliqueSeq)
    (hp_top : Tendsto seq.p atTop atTop)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (5 / 8))) :
    ∀ ε > 0, ∀ᶠ k in atTop,
      have : Fact (seq.p k).Prime := seq.prime k
      finiteInteriorEnergy (seq.S k) ≤ chartInteriorEnergy chartShift (seq.S k) + ε := by
  intro ε hε
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  obtain ⟨m, hm0, hm⟩ := exists_energyCoeff_bound
  obtain ⟨δ, hδ, hunif⟩ := exists_delta_energy (η := ε / 2) (by positivity)
  obtain ⟨hn0, hs0, hc⟩ := seq_limits seq hp_top hratio
  have ev8 : ∀ᶠ k in atTop, 8 ≤ (seq.S k).card :=
    seq.card_tendsto.eventually (eventually_ge_atTop 8)
  have evlo : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ) :=
    hratio.eventually (le_mem_nhds (by norm_num))
  have evhi : ∀ᶠ k in atTop, ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ) ≤ 1 :=
    hratio.eventually (ge_mem_nhds (by norm_num))
  have ev1 : ∀ᶠ k in atTop, 3 / Real.sqrt (seq.p k : ℝ) < min δ 1 := by
    have := (hs0.const_mul 3).congr fun k => (by ring : 3 * (1 / Real.sqrt (seq.p k : ℝ)) =
      3 / Real.sqrt (seq.p k : ℝ))
    rw [mul_zero] at this
    exact eventually_lt_of_tendsto_zero this (lt_min hδ one_pos)
  have ev2 : ∀ᶠ k in atTop,
      |5 / 8 - (((seq.S k).card : ℝ) - 4) / Real.sqrt (seq.p k : ℝ)| < δ := by
    have := ((tendsto_const_nhds (x := (5 / 8 : ℝ))).sub hc).abs
    rw [sub_self, abs_zero] at this
    exact eventually_lt_of_tendsto_zero this hδ
  have ev3 : ∀ᶠ k in atTop, 2 * |5 / 8 - ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)| +
      6 / Real.sqrt (seq.p k : ℝ) < δ := by
    have h1 := ((tendsto_const_nhds (x := (5 / 8 : ℝ))).sub hratio).abs.const_mul 2
    have h2 := (hs0.const_mul 6).congr fun k => (by ring : 6 * (1 / Real.sqrt (seq.p k : ℝ)) =
      6 / Real.sqrt (seq.p k : ℝ))
    have := h1.add h2
    rw [sub_self, abs_zero, mul_zero, mul_zero, add_zero] at this
    exact eventually_lt_of_tendsto_zero this hδ
  have evB : ∀ᶠ k in atTop, 12 * (75 * m) * (1 / ((seq.S k).card : ℝ)) < ε / 2 := by
    have := hn0.const_mul (12 * (75 * m))
    rw [mul_zero] at this
    exact eventually_lt_of_tendsto_zero this (by positivity)
  filter_upwards [ev8, evlo, evhi, ev1, ev2, ev3, evB] with k h8 hlo hhi h1 h2 h3 hB
  simp only
  have hp4 := seq.mod_four k
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by rw [ZMod.card]; exact hp4
  have hs : 0 < Real.sqrt (seq.p k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (seq.prime k).out.pos)
  have hr : ((seq.S k).card : ℝ) ≤ Real.sqrt (Fintype.card (ZMod (seq.p k)) : ℝ) := by
    rw [ZMod.card]
    rwa [div_le_one hs] at hhi
  have hmean : ∀ T ∈ seq.S k ×ˢ seq.S k ×ˢ seq.S k,
      |TwoCopies.mean (seq.S k) T.1 T.2.1 T.2.2| ≤ 7 := fun T hT => by
    simp only [Finset.mem_product] at hT
    refine abs_mean_le_seven hp4 (by omega) (seq.clique k) ?_ ?_ hT.1 hT.2.1 hT.2.2 <;>
      simp only [TwoCopies.scale, ZMod.card] <;> assumption
  have key := abs_finiteInteriorEnergy_sub_le hq (seq.clique k) (by omega) hr
    (fun T hT => hasseRest_of_prime hp4 hT) hmean hm hunif hδ (by positivity)
    (by rw [ZMod.card]; linarith [min_le_left δ 1])
    (by rw [ZMod.card]; linarith [min_le_right δ 1])
    (by rw [ZMod.card]; exact h2) (by rw [ZMod.card]; exact h3)
  have hB' : 12 * (75 * m) / ((seq.S k).card : ℝ) < ε / 2 := by
    rw [div_eq_mul_one_div]; exact hB
  linarith [(abs_le.mp key).1, (abs_le.mp key).2]

/-- `hcomp_ext` up to the repeated-anchor term, unconditionally: along every prime clique
sequence at ratio `5 / 8`, `finiteExteriorEnergy ≤ chartExteriorEnergy + finiteExteriorRepeated
+ o(1)` with `D(t) = t - 5/8`. -/
theorem eventually_finiteExteriorEnergy_le (seq : PrimeCliqueSeq)
    (hp_top : Tendsto seq.p atTop atTop)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (5 / 8))) :
    ∀ ε > 0, ∀ᶠ k in atTop,
      have : Fact (seq.p k).Prime := seq.prime k
      finiteExteriorEnergy (seq.S k) ≤ chartExteriorEnergy chartShift (seq.S k) +
        finiteExteriorRepeated (seq.S k) + ε := by
  intro ε hε
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  obtain ⟨m, hm0, hm⟩ := exists_energyCoeff_bound
  obtain ⟨hn0, hs0, hc⟩ := seq_limits seq hp_top hratio
  have ev8 : ∀ᶠ k in atTop, 8 ≤ (seq.S k).card :=
    seq.card_tendsto.eventually (eventually_ge_atTop 8)
  have evhi : ∀ᶠ k in atTop, ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ) ≤ 1 :=
    hratio.eventually (ge_mem_nhds (by norm_num))
  have evErr : ∀ᶠ k in atTop, 144 * m ^ 2 * (15 * (9 * (1 / ((seq.S k).card : ℝ)) ^ 2) +
      2 * (5 / 8 - (((seq.S k).card : ℝ) - 4) / Real.sqrt (seq.p k : ℝ)) ^ 2 +
        6 * (1 / ((seq.S k).card : ℝ))) < (ε / 2) ^ 2 := by
    have hcs := (tendsto_const_nhds (x := (5 / 8 : ℝ))).sub hc
    rw [sub_self] at hcs
    have := (((hn0.pow 2).const_mul 9).const_mul 15).add ((hcs.pow 2).const_mul 2) |>.add
      (hn0.const_mul 6) |>.const_mul (144 * m ^ 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at this
    exact eventually_lt_of_tendsto_zero this (by positivity)
  have evB : ∀ᶠ k in atTop, 48 * m * (1 / ((seq.S k).card : ℝ)) < ε / 2 := by
    have := hn0.const_mul (48 * m)
    rw [mul_zero] at this
    exact eventually_lt_of_tendsto_zero this (by positivity)
  filter_upwards [ev8, evhi, evErr, evB] with k h8 hhi hE hB
  simp only
  have hp4 := seq.mod_four k
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by rw [ZMod.card]; exact hp4
  have hs : 0 < Real.sqrt (seq.p k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (seq.prime k).out.pos)
  have hr : ((seq.S k).card : ℝ) ≤ Real.sqrt (Fintype.card (ZMod (seq.p k)) : ℝ) := by
    rw [ZMod.card]
    rwa [div_le_one hs] at hhi
  have herr : 144 * m ^ 2 * exteriorErr (seq.S k) ≤ (ε / 2) ^ 2 := by
    rw [exteriorErr, ZMod.card]
    have e1 : 9 / ((seq.S k).card : ℝ) ^ 2 = 9 * (1 / ((seq.S k).card : ℝ)) ^ 2 := by ring
    have e2 : 6 / ((seq.S k).card : ℝ) = 6 * (1 / ((seq.S k).card : ℝ)) := by ring
    rw [e1, e2]
    exact hE.le
  have key := finiteExteriorEnergy_le hq (seq.clique k) (by omega) hr
    (fun T hT => hasseRest_of_prime hp4 hT)
    (fun T hT z hz => by
      obtain ⟨⟨h0, h1, h2⟩, -⟩ := anchors_mem hT
      exact abs_outside_le_two hp4 h0 h1 h2 hz) hm (by positivity) herr
  have hB' : 48 * m / ((seq.S k).card : ℝ) < ε / 2 := by
    rw [div_eq_mul_one_div]; exact hB
  linarith

/-- Row 12 (`5 / 8`) from the shifted chart moments at `D(t) = t - 5/8` and the vanishing of the
repeated-anchor exterior term. Both comparison hypotheses of
`paleyCliqueConst_lt_fiveEighths_of_shifted_moments_split` are discharged except for
`finiteExteriorRepeated`: the interior comparison is `eventually_finiteInteriorEnergy_le`, and
the exterior comparison on distinct anchor triples is `eventually_finiteExteriorEnergy_le`. -/
theorem paleyCliqueConst_lt_fiveEighths_of_chartShiftedMoments_and_repeated (b : ℝ)
    (h : ∀ seq : PrimeCliqueSeq,
      StrictMono seq.p →
      Tendsto seq.p atTop atTop →
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 (5 / 8)) →
      (∀ ε > 0, ∀ᶠ k in atTop,
        have : Fact (seq.p k).Prime := seq.prime k
        finiteExteriorRepeated (seq.S k) ≤ ε) ∧
      ChartShiftedMoments chartShift b seq) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  refine paleyCliqueConst_lt_fiveEighths_of_shifted_moments_split chartShift b
    fun seq hmono hp_top hratio => ?_
  obtain ⟨hrep, hmom⟩ := h seq hmono hp_top hratio
  refine ⟨eventually_finiteInteriorEnergy_le seq hp_top hratio, fun ε hε => ?_, hmom⟩
  filter_upwards [eventually_finiteExteriorEnergy_le seq hp_top hratio (ε / 2) (by positivity),
    hrep (ε / 2) (by positivity)] with k h1 h2
  simp only at h1 h2 ⊢
  linarith

end Sequences

end Paley.FreeProb.Row12IndependentMarkBridge

end
