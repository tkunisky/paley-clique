/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12IndependentMarkBridge

import all Paley.FreeProb.TwoCopiesRowLimitBridge
import Mathlib.Tactic

/-!
# Row 12 (`5 / 8`): the exterior column repaired on repeated anchor triples

code review #33 confirmed that the repeated-anchor part of the independent-mark
exterior energy does not vanish: on a repeated triple such as `(i, i, k)` the second column
`w'` reads the paired face `(q + 1 - n) / √q`, and `finiteExteriorRepeated → (96/25) A(0)₃₃ > 0`.
This module carries out the remediation of that review. It keeps the independent marks
`(i, j, k) ∈ S³` and the first column `w`, and sets the second column to `0` on repeated triples
(`cleanWeight'`).

* `CleanRows`: the `w²` and `s w²` moments are unchanged (`cleanOuterRows_mass`,
 `cleanOuterRows_cubic`), the second column is dominated (`cleanOuterRows_secondCol_le`), and
 `∑_{z ∉ S} w_z² ≤ 1` for every triple of marks (`sum_sq_weight_le_one`).
* `Repeated`: Cauchy–Schwarz over the repeated triples gives
 `(Δ ww')² ≤ (3 / n) · outerRows (w')²`, so the cross moment moves by `O(n^(-1/2))`
 (`sq_outerRows_cross_sub_le`). The repeated part of the repaired energy is at most `3 m / n`
 (`abs_cleanFiniteExteriorRepeated_le`), and with the distinct-triple comparison of
 `Row12IndependentMarkBridge` this gives
 `cleanFiniteExteriorEnergy ≤ chartExteriorEnergy + ε + 51 m / n`
 (`cleanFiniteExteriorEnergy_le`).
* `CleanMeasure`: the energy-weighted exterior measure built from `(w, w'_clean)`, with exact
 integral identities for every observable of degree 2 in the columns.
* `CleanExtraction`: Prokhorov extraction of a `TwoCopies.RowLimit` from the interior measures
 and the repaired exterior measures (`exists_cleanRowLimit_subseq`). The `cross` field uses the
 `O(n^(-1/2))` shift and the `lower` field uses domination. Hence `cleanEnergy_contradiction`.
 The quartet hypothesis is discharged by Hasse.
* `Sequences`: the repaired exterior comparison along prime clique sequences
 (`eventually_cleanFiniteExteriorEnergy_le`), the moment-to-operator step for one sequence
 (`eventually_chartOperatorForm_ge`), and
 `paleyCliqueConst_lt_fiveEighths_of_chartShiftedMoments_only`: Row 12 from
 `ChartShiftedMoments chartShift b` alone.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12DistinctTripleRepair

open Finset Filter Matrix MeasureTheory Topology
open Paley.Tree Paley.FreeProb.FiveFaceCliqueBridge Paley.FreeProb.TwoCopiesRowLimitBridge
open Paley.FreeProb.Row12TwoCopyOperatorBridge Paley.FreeProb.Row12SpectralTailAndAnchorBridge
open Paley.FreeProb.Row12IndependentMarkBridge
open scoped BigOperators ENNReal

/-! ## The repaired second exterior column -/

section CleanRows

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)}

local notation "C" => Spectral.projConfR K

/-- The second exterior column `w'` on distinct anchor triples, and `0` on repeated ones. -/
def cleanWeight' (S : Finset (Option K)) (i j k z : Option K) : ℝ :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k then TwoCopies.weight' S i j k z else 0

/-- The exterior row statistic with the repaired second column. -/
def cleanOuterRows (S : Finset (Option K)) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  TwoCopies.marks S fun i j k => ∑ z ∈ Sᶜ,
    f (TwoCopies.outside i j k z) (TwoCopies.weight S i j k z) (cleanWeight' S i j k z)

/-- The finite exterior energy with the repaired second column. -/
def cleanFiniteExteriorEnergy (S : Finset (Option K)) : ℝ :=
  cleanOuterRows S fun s w w' => fiveCertEnergy s ![0, 0, w, w']

/-- The repaired exterior energy of one triple of independent marks. -/
def cleanExteriorRow (S : Finset (Option K)) (T : Option K × Option K × Option K) : ℝ :=
  ∑ z ∈ Sᶜ, fiveCertEnergy (TwoCopies.outside T.1 T.2.1 T.2.2 z)
    ![0, 0, TwoCopies.weight S T.1 T.2.1 T.2.2 z, cleanWeight' S T.1 T.2.1 T.2.2 z]

/-- The part of the repaired exterior energy carried by repeated anchor triples. -/
def cleanFiniteExteriorRepeated (S : Finset (Option K)) : ℝ :=
  (∑ T ∈ (S ×ˢ S ×ˢ S) \ Spectral.orderedTriples S, cleanExteriorRow S T) /
    (S.card : ℝ) ^ 3

theorem cleanWeight'_of_distinct {i j k : Option K} (h : i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (z : Option K) : cleanWeight' S i j k z = TwoCopies.weight' S i j k z :=
  ite_eq_left_iff.mpr fun h' => absurd h h'

theorem cleanWeight'_of_not_distinct {i j k : Option K} (h : ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k))
    (z : Option K) : cleanWeight' S i j k z = 0 :=
  ite_eq_right_iff.mpr fun h' => absurd h' h

theorem sq_cleanWeight'_le (i j k z : Option K) :
    cleanWeight' S i j k z ^ 2 ≤ TwoCopies.weight' S i j k z ^ 2 := by
  unfold cleanWeight'
  split_ifs
  · exact le_rfl
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _

/-- Observables that do not read the second column are unchanged by the repair. -/
theorem cleanOuterRows_eq_outerRows (f : ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ s y y' y'', f s y y' = f s y y'') :
    cleanOuterRows S f = TwoCopies.outerRows S f := by
  unfold cleanOuterRows TwoCopies.outerRows
  refine Finset.expect_congr rfl fun i _ => Finset.expect_congr rfl fun j _ =>
    Finset.expect_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => hf _ _ _ _

/-- The `w²` moment is unchanged by the repair. -/
theorem cleanOuterRows_mass :
    cleanOuterRows S (fun _ y _ => y ^ 2) = TwoCopies.outerRows S (fun _ y _ => y ^ 2) :=
  cleanOuterRows_eq_outerRows _ fun _ _ _ _ => rfl

/-- The `s w²` moment is unchanged by the repair. -/
theorem cleanOuterRows_cubic :
    cleanOuterRows S (fun x y _ => x * y ^ 2) =
      TwoCopies.outerRows S (fun x y _ => x * y ^ 2) :=
  cleanOuterRows_eq_outerRows _ fun _ _ _ _ => rfl

/-- The repaired second column is dominated by the original one. -/
theorem cleanOuterRows_secondCol_le :
    cleanOuterRows S (fun _ _ y' => y' ^ 2) ≤ TwoCopies.outerRows S (fun _ _ y' => y' ^ 2) := by
  unfold cleanOuterRows TwoCopies.outerRows TwoCopies.marks
  exact Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun j _ =>
    Finset.expect_le_expect fun k _ => Finset.sum_le_sum fun z _ => sq_cleanWeight'_le i j k z

theorem cleanOuterRows_secondCol_nonneg :
    0 ≤ cleanOuterRows S (fun _ _ y' => y' ^ 2) := by
  unfold cleanOuterRows TwoCopies.marks
  exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem outerRows_mass_nonneg :
    0 ≤ TwoCopies.outerRows S (fun _ y _ => y ^ 2) := by
  unfold TwoCopies.outerRows TwoCopies.marks
  exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem outerRows_secondCol_nonneg :
    0 ≤ TwoCopies.outerRows S (fun _ _ y' => y' ^ 2) := by
  unfold TwoCopies.outerRows TwoCopies.marks
  exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- On a row outside the clique, the sign mask is `0` or `1`, so its square is at most `1`. -/
theorem sq_mask_le_one (hq : Fintype.card K % 4 = 1) {i j k z : Option K} (hi : i ∈ S)
    (hj : j ∈ S) (hk : k ∈ S) (hz : z ∉ S) : TwoCopies.mask i j k z ^ 2 ≤ 1 := by
  have pm : ∀ v ∈ S, C z v = 1 ∨ C z v = -1 := fun v hv => by
    have := projConfR_sq_of_ne hq (ne_of_mem_of_not_mem hv hz).symm
    rcases mul_self_eq_one_iff.mp this with h | h <;> simp [h]
  unfold TwoCopies.mask
  rcases pm _ hi with a | a <;> rcases pm _ hj with b | b <;> rcases pm _ hk with c | c <;>
    rw [a, b, c] <;> norm_num

/-- The first exterior column of any triple of marks has squared norm at most `1`. -/
theorem sum_sq_weight_le_one (hq : Fintype.card K % 4 = 1) {i j k : Option K} (hi : i ∈ S)
    (hj : j ∈ S) (hk : k ∈ S) : ∑ z ∈ Sᶜ, TwoCopies.weight S i j k z ^ 2 ≤ 1 := by
  have hn : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hpt : ∀ z ∈ Sᶜ, TwoCopies.weight S i j k z ^ 2 ≤
      cliqueSum S (weightA S) z ^ 2 := fun z hz => by
    have hz' := Finset.mem_compl.mp hz
    rw [TwoCopies.weight, extW_of_notMem hz', mul_pow]
    have hm := sq_mask_le_one hq hi hj hk hz'
    have h0 := sq_nonneg (cliqueSum S (fun _ => 1 / Real.sqrt S.card) z)
    have : (fun _ : Option K => 1 / Real.sqrt S.card) = weightA S := rfl
    rw [this] at h0 ⊢
    nlinarith
  calc _ ≤ ∑ z ∈ Sᶜ, cliqueSum S (weightA S) z ^ 2 := Finset.sum_le_sum hpt
    _ ≤ ∑ u ∈ S, weightA S u ^ 2 := sum_sq_cliqueSum_le hq _ _
    _ = 1 := sum_sq_weightA hn

end CleanRows

/-! ## The cross moment and the repeated energy -/

section Repeated

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)}

/-- The anchor triples in `S³` with a coincidence. -/
def repeatedTriples (S : Finset (Option K)) : Finset (Option K × Option K × Option K) :=
  (S ×ˢ S ×ˢ S) \ Spectral.orderedTriples S

omit [Field K] [Fintype K] [DecidableEq K] in
/-- Cauchy–Schwarz for a double sum. -/
theorem sq_sum_sum_mul_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f g : ι → κ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, f i j * g i j) ^ 2 ≤
      (∑ i ∈ s, ∑ j ∈ t, f i j ^ 2) * ∑ i ∈ s, ∑ j ∈ t, g i j ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ t) (fun x => f x.1 x.2) (fun x => g x.1 x.2)
  simpa only [Finset.sum_product] using h

omit [Field K] [Fintype K] in
theorem mem_repeatedTriples {T : Option K × Option K × Option K} (hT : T ∈ repeatedTriples S) :
    (T.1 ∈ S ∧ T.2.1 ∈ S ∧ T.2.2 ∈ S) ∧ ¬ (T.1 ≠ T.2.1 ∧ T.1 ≠ T.2.2 ∧ T.2.1 ≠ T.2.2) := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hT
  have h1' := h1
  simp only [Finset.mem_product] at h1'
  refine ⟨h1', fun h => h2 ?_⟩
  exact Finset.mem_filter.mpr ⟨h1, h⟩

omit [Field K] [Fintype K] in
/-- The repeated triples are a fraction `1 - |ord| / n³ ≤ 3 / n` of `S³`. -/
theorem card_repeatedTriples_div (hn : 3 ≤ S.card) :
    ((repeatedTriples S).card : ℝ) / (S.card : ℝ) ^ 3 =
      1 - ((Spectral.orderedTriples S).card : ℝ) / (S.card : ℝ) ^ 3 := by
  have hne : (S ×ˢ S ×ˢ S).Nonempty := by
    have h : S.Nonempty := Finset.card_pos.mp (by omega)
    exact h.product (h.product h)
  have hord : (Spectral.orderedTriples S).Nonempty := by
    rw [← Finset.card_pos, Spectral.card_orderedTriples]
    exact Nat.descFactorial_pos.mpr (by omega)
  have h := expect_cube_eq hn (fun _ => (1 : ℝ))
  rw [Finset.expect_const hne, Finset.expect_const hord, Finset.sum_const, nsmul_eq_mul,
    mul_one, mul_one] at h
  rw [repeatedTriples]
  linarith

omit [Field K] [Fintype K] in
theorem card_repeatedTriples_div_le (hn : 3 ≤ S.card) :
    ((repeatedTriples S).card : ℝ) / (S.card : ℝ) ^ 3 ≤ 3 / S.card := by
  rw [card_repeatedTriples_div hn]
  exact (one_sub_card_orderedTriples_le hn).1

/-- The difference of the `w w'` moments lives on the repeated triples. -/
theorem outerRows_cross_sub_eq (hn : 3 ≤ S.card) :
    TwoCopies.outerRows S (fun _ y y' => y * y') - cleanOuterRows S (fun _ y y' => y * y') =
      (∑ T ∈ repeatedTriples S, ∑ z ∈ Sᶜ, TwoCopies.weight S T.1 T.2.1 T.2.2 z *
        TwoCopies.weight' S T.1 T.2.1 T.2.2 z) / (S.card : ℝ) ^ 3 := by
  set g : Option K × Option K × Option K → ℝ := fun T => ∑ z ∈ Sᶜ,
    TwoCopies.weight S T.1 T.2.1 T.2.2 z *
      (TwoCopies.weight' S T.1 T.2.1 T.2.2 z - cleanWeight' S T.1 T.2.1 T.2.2 z) with hg
  have h1 : TwoCopies.outerRows S (fun _ y y' => y * y') -
      cleanOuterRows S (fun _ y y' => y * y') = 𝔼 T ∈ S ×ˢ S ×ˢ S, g T := by
    rw [← marks_eq_expect S fun i j k => g (i, j, k)]
    simp only [TwoCopies.outerRows, cleanOuterRows, TwoCopies.marks,
      ← Finset.expect_sub_distrib, ← Finset.sum_sub_distrib, hg, mul_sub]
  have h0 : 𝔼 T ∈ Spectral.orderedTriples S, g T = 0 := by
    refine (Finset.expect_congr rfl fun T hT => ?_).trans (Finset.expect_const_zero _)
    rw [hg]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [cleanWeight'_of_distinct (anchors_mem hT).2, sub_self, mul_zero]
  have hR : ∑ T ∈ repeatedTriples S, g T = ∑ T ∈ repeatedTriples S, ∑ z ∈ Sᶜ,
      TwoCopies.weight S T.1 T.2.1 T.2.2 z * TwoCopies.weight' S T.1 T.2.1 T.2.2 z :=
    Finset.sum_congr rfl fun T hT => Finset.sum_congr rfl fun z _ => by
      rw [cleanWeight'_of_not_distinct (mem_repeatedTriples hT).2, sub_zero]
  rw [h1, expect_cube_eq hn g, h0, mul_zero, zero_add, ← repeatedTriples, hR]

/-- The `w w'` moment changes by `O(n^(-1/2))`:
`(Δ ww')² ≤ (3 / n) · outerRows (w')²`. -/
theorem sq_outerRows_cross_sub_le (hq : Fintype.card K % 4 = 1) (hn : 3 ≤ S.card) :
    (TwoCopies.outerRows S (fun _ y y' => y * y') -
        cleanOuterRows S (fun _ y y' => y * y')) ^ 2 ≤
      3 / S.card * TwoCopies.outerRows S (fun _ _ y' => y' ^ 2) := by
  have hN : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hN3 : (0 : ℝ) < (S.card : ℝ) ^ 3 := by positivity
  rw [outerRows_cross_sub_eq hn]
  set R := repeatedTriples S
  set A := ∑ T ∈ R, ∑ z ∈ Sᶜ, TwoCopies.weight S T.1 T.2.1 T.2.2 z ^ 2
  set B := ∑ T ∈ R, ∑ z ∈ Sᶜ, TwoCopies.weight' S T.1 T.2.1 T.2.2 z ^ 2
  have hcs := sq_sum_sum_mul_le R Sᶜ (fun T z => TwoCopies.weight S T.1 T.2.1 T.2.2 z)
    (fun T z => TwoCopies.weight' S T.1 T.2.1 T.2.2 z)
  have hA : A ≤ (R.card : ℝ) := by
    calc A ≤ ∑ _T ∈ R, (1 : ℝ) := Finset.sum_le_sum fun T hT => by
          obtain ⟨⟨hi, hj, hk⟩, -⟩ := mem_repeatedTriples hT
          exact sum_sq_weight_le_one hq hi hj hk
      _ = R.card := by simp
  have hB : B ≤ (S.card : ℝ) ^ 3 * TwoCopies.outerRows S (fun _ _ y' => y' ^ 2) := by
    have hsub : R ⊆ S ×ˢ S ×ˢ S := Finset.sdiff_subset
    have h2 : TwoCopies.outerRows S (fun _ _ y' => y' ^ 2) =
        (∑ T ∈ S ×ˢ S ×ˢ S, ∑ z ∈ Sᶜ, TwoCopies.weight' S T.1 T.2.1 T.2.2 z ^ 2) /
          (S.card : ℝ) ^ 3 := by
      rw [TwoCopies.outerRows, TwoCopies.marks, marks_eq_expect,
        Finset.expect_eq_sum_div_card, card_cube_real]
    rw [h2, mul_div_cancel₀ _ hN3.ne']
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR := card_repeatedTriples_div_le (S := S) hn
  have hcol := outerRows_secondCol_nonneg (S := S)
  rw [div_pow]
  calc _ ≤ A * B / ((S.card : ℝ) ^ 3) ^ 2 := div_le_div_of_nonneg_right hcs (by positivity)
    _ ≤ (R.card : ℝ) * ((S.card : ℝ) ^ 3 * TwoCopies.outerRows S (fun _ _ y' => y' ^ 2)) /
        ((S.card : ℝ) ^ 3) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul hA hB (by
          exact (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (by positivity)) (by positivity)
    _ = (R.card : ℝ) / (S.card : ℝ) ^ 3 * TwoCopies.outerRows S (fun _ _ y' => y' ^ 2) := by
        field_simp
    _ ≤ 3 / S.card * TwoCopies.outerRows S (fun _ _ y' => y' ^ 2) :=
        mul_le_mul_of_nonneg_right hR hcol

/-- On a repeated triple the repaired row is at most `m` in absolute value, since `w' = 0`
and `‖w‖₂² ≤ 1`. -/
theorem abs_cleanExteriorRow_le (hq : Fintype.card K % 4 = 1)
    {T : Option K × Option K × Option K} (hT : T ∈ repeatedTriples S)
    (hout : ∀ z ∈ Sᶜ, |TwoCopies.outside T.1 T.2.1 T.2.2 z| ≤ 2)
    {m : ℝ} (hm : ∀ t : ℝ, ∀ i j, |energyCoeff t i j| ≤ m) :
    |cleanExteriorRow S T| ≤ m := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0 0)
  obtain ⟨⟨hi, hj, hk⟩, hrep⟩ := mem_repeatedTriples hT
  rw [cleanExteriorRow]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ z ∈ Sᶜ, |fiveCertEnergy (TwoCopies.outside T.1 T.2.1 T.2.2 z)
      ![0, 0, TwoCopies.weight S T.1 T.2.1 T.2.2 z, cleanWeight' S T.1 T.2.1 T.2.2 z]| ≤
      m * TwoCopies.weight S T.1 T.2.1 T.2.2 z ^ 2 := fun z hz => by
    rw [← clamp2_eq_self (abs_le.mp (hout z hz)), cleanWeight'_of_not_distinct hrep]
    refine (abs_fiveCertEnergy_clamp2_le hm _ _).trans (le_of_eq ?_)
    rw [sum_abs_exteriorVec, abs_zero, add_zero, sq_abs]
  calc _ ≤ ∑ z ∈ Sᶜ, m * TwoCopies.weight S T.1 T.2.1 T.2.2 z ^ 2 := Finset.sum_le_sum hpt
    _ = m * ∑ z ∈ Sᶜ, TwoCopies.weight S T.1 T.2.1 T.2.2 z ^ 2 := by rw [Finset.mul_sum]
    _ ≤ m * 1 := mul_le_mul_of_nonneg_left (sum_sq_weight_le_one hq hi hj hk) hm0
    _ = m := mul_one m

/-- The remaining repeated exterior energy is `O(1 / n)`: `|E_rep| ≤ 3 m / n`. -/
theorem abs_cleanFiniteExteriorRepeated_le (hq : Fintype.card K % 4 = 1) (hn : 3 ≤ S.card)
    (hout : ∀ T ∈ S ×ˢ S ×ˢ S, ∀ z ∈ Sᶜ, |TwoCopies.outside T.1 T.2.1 T.2.2 z| ≤ 2)
    {m : ℝ} (hm : ∀ t : ℝ, ∀ i j, |energyCoeff t i j| ≤ m) :
    |cleanFiniteExteriorRepeated S| ≤ 3 * m / S.card := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0 0)
  have hN3 : (0 : ℝ) < (S.card : ℝ) ^ 3 := by
    have : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
    positivity
  rw [cleanFiniteExteriorRepeated, ← repeatedTriples, abs_div, abs_of_pos hN3]
  have hsum : |∑ T ∈ repeatedTriples S, cleanExteriorRow S T| ≤
      ((repeatedTriples S).card : ℝ) * m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _T ∈ repeatedTriples S, m := Finset.sum_le_sum fun T hT =>
          abs_cleanExteriorRow_le hq hT (hout T (Finset.sdiff_subset hT)) hm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hR := card_repeatedTriples_div_le (S := S) hn
  calc _ ≤ ((repeatedTriples S).card : ℝ) * m / (S.card : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right hsum hN3.le
    _ = ((repeatedTriples S).card : ℝ) / (S.card : ℝ) ^ 3 * m := by ring
    _ ≤ 3 / S.card * m := mul_le_mul_of_nonneg_right hR hm0
    _ = 3 * m / S.card := by ring

/-- The repaired exterior energy splits as the distinct-triple average plus the repeated part. -/
theorem cleanFiniteExteriorEnergy_eq_split (hn : 3 ≤ S.card) :
    cleanFiniteExteriorEnergy S = ((Spectral.orderedTriples S).card : ℝ) / (S.card : ℝ) ^ 3 *
      finiteExteriorDistinct S + cleanFiniteExteriorRepeated S := by
  have h : cleanFiniteExteriorEnergy S = TwoCopies.marks S fun i j k =>
      cleanExteriorRow S (i, j, k) := rfl
  rw [h, TwoCopies.marks, marks_eq_expect, expect_cube_eq hn (cleanExteriorRow S),
    cleanFiniteExteriorRepeated, finiteExteriorDistinct]
  congr 2
  refine Finset.expect_congr rfl fun T hT => Finset.sum_congr rfl fun z _ => ?_
  rw [cleanWeight'_of_distinct (anchors_mem hT).2]

/-- The repaired exterior comparison for a clique: if `144 m² · exteriorErr ≤ ε²`, then
`cleanFiniteExteriorEnergy ≤ chartExteriorEnergy + ε + 51 m / n`, with no repeated term. -/
theorem cleanFiniteExteriorEnergy_le (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (hn : 4 ≤ S.card)
    (hr : (S.card : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ))
    (hV : ∀ T ∈ Spectral.orderedTriples S, HasseRest S T)
    (hout : ∀ T ∈ S ×ˢ S ×ˢ S, ∀ z ∈ Sᶜ, |TwoCopies.outside T.1 T.2.1 T.2.2 z| ≤ 2)
    {m : ℝ} (hm : ∀ t : ℝ, ∀ i j, |energyCoeff t i j| ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : 144 * m ^ 2 * exteriorErr S ≤ ε ^ 2) :
    cleanFiniteExteriorEnergy S ≤ chartExteriorEnergy chartShift S + ε + 51 * m / S.card := by
  have h1 := finiteExteriorEnergy_le hq hS hn hr hV
    (fun T hT => hout T (orderedTriples_subset hT)) hm hε herr
  rw [finiteExteriorEnergy_eq_split (by omega)] at h1
  have h2 := abs_le.mp (abs_cleanFiniteExteriorRepeated_le hq (by omega) hout hm)
  rw [cleanFiniteExteriorEnergy_eq_split (by omega)]
  have e : 51 * m / (S.card : ℝ) = 48 * m / S.card + 3 * m / S.card := by ring
  linarith

end Repeated

/-! ## The repaired energy-weighted exterior measure -/

section CleanMeasure

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Squared repaired two-column weight `w² + (w'_clean)²` at an exterior row. -/
def cleanOuterWeightSq (S : Finset (Option K)) (i j k z : Option K) : ℝ :=
  TwoCopies.weight S i j k z ^ 2 + cleanWeight' S i j k z ^ 2

theorem cleanOuterWeightSq_nonneg (S : Finset (Option K)) (i j k z : Option K) :
    0 ≤ cleanOuterWeightSq S i j k z := by
  unfold cleanOuterWeightSq
  positivity

/-- Normalized repaired exterior row point `(s, w / r, w'_clean / r)`. -/
def cleanOuterPoint (S : Finset (Option K)) (i j k z : Option K) : ℝ × ℝ × ℝ :=
  let r := Real.sqrt (cleanOuterWeightSq S i j k z)
  (TwoCopies.outside i j k z, TwoCopies.weight S i j k z / r, cleanWeight' S i j k z / r)

/-- Total mass of the repaired exterior measure. -/
def cleanOuterTotalMass (S : Finset (Option K)) : ℝ :=
  cleanOuterRows S (fun _ y y' => y ^ 2 + y' ^ 2)

theorem cleanOuterTotalMass_eq_add (S : Finset (Option K)) :
    cleanOuterTotalMass S = TwoCopies.outerRows S (fun _ y _ => y ^ 2) +
      cleanOuterRows S (fun _ _ y' => y' ^ 2) := by
  rw [← cleanOuterRows_mass]
  simp only [cleanOuterTotalMass, cleanOuterRows, TwoCopies.marks,
    Finset.sum_add_distrib, Finset.expect_add_distrib]

/-- The repaired total mass is dominated by the original one. -/
theorem cleanOuterTotalMass_le (S : Finset (Option K)) :
    cleanOuterTotalMass S ≤ outerTotalMass S := by
  rw [cleanOuterTotalMass_eq_add, outerTotalMass_eq_add]
  linarith [cleanOuterRows_secondCol_le (S := S)]

/-- Energy-weighted repaired exterior measure on `ℝ × ℝ × ℝ`. -/
def cleanOuterEnergyMeasure (S : Finset (Option K)) : Measure (ℝ × ℝ × ℝ) :=
  ((S.card : ℝ≥0∞) ^ 3)⁻¹ •
    ∑ q ∈ (S ×ˢ S ×ˢ S) ×ˢ Sᶜ,
      ENNReal.ofReal (cleanOuterWeightSq S q.1.1 q.1.2.1 q.1.2.2 q.2) •
        Measure.dirac (cleanOuterPoint S q.1.1 q.1.2.1 q.1.2.2 q.2)

theorem cleanOuterEnergyMeasure_univ {S : Finset (Option K)} (hS : S.Nonempty) :
    cleanOuterEnergyMeasure S Set.univ = ENNReal.ofReal (cleanOuterTotalMass S) := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum :
      (∑ q ∈ (S ×ˢ S ×ˢ S) ×ˢ Sᶜ,
        ENNReal.ofReal (cleanOuterWeightSq S q.1.1 q.1.2.1 q.1.2.2 q.2) •
          Measure.dirac (cleanOuterPoint S q.1.1 q.1.2.1 q.1.2.2 q.2)) Set.univ =
      ∑ q ∈ (S ×ˢ S ×ˢ S) ×ˢ Sᶜ,
        ENNReal.ofReal (cleanOuterWeightSq S q.1.1 q.1.2.1 q.1.2.2 q.2) := by
    simp
  rw [cleanOuterEnergyMeasure, smul_apply, smul_eq_mul, hsum,
    ← ENNReal.ofReal_sum_of_nonneg (fun q _ => cleanOuterWeightSq_nonneg S _ _ _ _)]
  have hinv : ((S.card : ℝ≥0∞) ^ 3)⁻¹ = ENNReal.ofReal (((S.card : ℝ) ^ 3)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hn 3), ENNReal.ofReal_pow hn.le,
      ENNReal.ofReal_natCast]
  rw [hinv, ← ENNReal.ofReal_mul (by positivity),
    ← marks_sum_eq_div S Sᶜ (cleanOuterWeightSq S)]
  rfl

/-- Exact integral identity for `cleanOuterEnergyMeasure S`. -/
theorem integral_cleanOuterEnergyMeasure (S : Finset (Option K)) (g : ℝ × ℝ × ℝ → ℝ) :
    ∫ p, g p ∂cleanOuterEnergyMeasure S =
      TwoCopies.marks S fun i j k =>
        ∑ z ∈ Sᶜ, cleanOuterWeightSq S i j k z * g (cleanOuterPoint S i j k z) := by
  rw [cleanOuterEnergyMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (cleanOuterWeightSq_nonneg S _ _ _ _)]
  rw [TwoCopies.marks, marks_sum_eq_div]

/-- Degree-2 homogeneity: integrating `f(s, w, w')` homogeneous of degree 2 in `(w, w')`
against `cleanOuterEnergyMeasure S` reproduces `cleanOuterRows S f`. -/
theorem integral_cleanOuterEnergyMeasure_homog (S : Finset (Option K))
    (f : ℝ → ℝ → ℝ → ℝ) (hf : ∀ s t y y', f s (t * y) (t * y') = t ^ 2 * f s y y') :
    ∫ p, f p.1 p.2.1 p.2.2 ∂cleanOuterEnergyMeasure S = cleanOuterRows S f := by
  rw [integral_cleanOuterEnergyMeasure S (fun p => f p.1 p.2.1 p.2.2)]
  unfold cleanOuterRows TwoCopies.marks
  refine Finset.expect_congr rfl fun i _ => Finset.expect_congr rfl fun j _ =>
    Finset.expect_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => ?_
  dsimp only [cleanOuterPoint]
  by_cases h0 : cleanOuterWeightSq S i j k z = 0
  · rw [h0, zero_mul]
    have hw : TwoCopies.weight S i j k z = 0 ∧ cleanWeight' S i j k z = 0 := by
      unfold cleanOuterWeightSq at h0
      have h1 : TwoCopies.weight S i j k z ^ 2 = 0 := by
        nlinarith [sq_nonneg (TwoCopies.weight S i j k z), sq_nonneg (cleanWeight' S i j k z)]
      have h2 : cleanWeight' S i j k z ^ 2 = 0 := by
        nlinarith [sq_nonneg (TwoCopies.weight S i j k z), sq_nonneg (cleanWeight' S i j k z)]
      exact ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
    rw [hw.1, hw.2]
    have hf0 := hf (TwoCopies.outside i j k z) 0 0 0
    simpa using hf0.symm
  · have hpos : 0 < cleanOuterWeightSq S i j k z :=
      lt_of_le_of_ne (cleanOuterWeightSq_nonneg S i j k z) (Ne.symm h0)
    set r := Real.sqrt (cleanOuterWeightSq S i j k z)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hrsq : r ^ 2 = cleanOuterWeightSq S i j k z := Real.sq_sqrt hpos.le
    rw [div_eq_inv_mul, div_eq_inv_mul, hf, ← hrsq, inv_pow,
      mul_inv_cancel_left₀ (pow_ne_zero 2 hr.ne')]

theorem integral_cleanOuterEnergyMeasure_mass (S : Finset (Option K)) :
    ∫ p, p.2.1 ^ 2 ∂cleanOuterEnergyMeasure S = TwoCopies.outerRows S (fun _ y _ => y ^ 2) :=
  (integral_cleanOuterEnergyMeasure_homog S (fun _ y _ => y ^ 2) fun _ _ _ _ => by
    ring).trans cleanOuterRows_mass

theorem integral_cleanOuterEnergyMeasure_cross (S : Finset (Option K)) :
    ∫ p, p.2.1 * p.2.2 ∂cleanOuterEnergyMeasure S = cleanOuterRows S (fun _ y y' => y * y') :=
  integral_cleanOuterEnergyMeasure_homog S (fun _ y y' => y * y') fun _ _ _ _ => by ring

theorem integral_cleanOuterEnergyMeasure_cubic (S : Finset (Option K)) :
    ∫ p, p.1 * p.2.1 ^ 2 ∂cleanOuterEnergyMeasure S =
      TwoCopies.outerRows S (fun x y _ => x * y ^ 2) :=
  (integral_cleanOuterEnergyMeasure_homog S (fun x y _ => x * y ^ 2) fun _ _ _ _ => by
    ring).trans cleanOuterRows_cubic

theorem integral_cleanOuterEnergyMeasure_secondCol (S : Finset (Option K)) :
    ∫ p, p.2.2 ^ 2 ∂cleanOuterEnergyMeasure S = cleanOuterRows S (fun _ _ y' => y' ^ 2) :=
  integral_cleanOuterEnergyMeasure_homog S (fun _ _ y' => y' ^ 2) fun _ _ _ _ => by ring

theorem integral_cleanOuterEnergyMeasure_energy (S : Finset (Option K)) :
    ∫ p, fiveCertEnergy p.1 ![0, 0, p.2.1, p.2.2] ∂cleanOuterEnergyMeasure S =
      cleanFiniteExteriorEnergy S := by
  refine integral_cleanOuterEnergyMeasure_homog S
    (fun s y y' => fiveCertEnergy s ![0, 0, y, y']) ?_
  intro s t y y'
  have hv : ![0, 0, t * y, t * y'] = t • ![0, 0, y, y'] := by
    ext i
    fin_cases i <;> simp
  unfold fiveCertEnergy
  rw [hv, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

theorem cleanOuterPoint_mem_outerBox {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} {i j k z : Option (ZMod p)}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hz : z ∈ Sᶜ) :
    cleanOuterPoint S i j k z ∈ outerBox := by
  refine ⟨abs_le.mp (abs_outside_le_two hp4 hi hj hk hz), ?_, ?_⟩
  · dsimp only [cleanOuterPoint]
    set r := Real.sqrt (cleanOuterWeightSq S i j k z)
    by_cases hr : r = 0
    · simp [hr]
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      apply abs_le.mp
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      calc |TwoCopies.weight S i j k z|
          = Real.sqrt (TwoCopies.weight S i j k z ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ r := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · dsimp only [cleanOuterPoint]
    set r := Real.sqrt (cleanOuterWeightSq S i j k z)
    by_cases hr : r = 0
    · simp [hr]
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      apply abs_le.mp
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      calc |cleanWeight' S i j k z|
          = Real.sqrt (cleanWeight' S i j k z ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ r := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem cleanOuterEnergyMeasure_ae_mem_outerBox {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (S : Finset (Option (ZMod p))) :
    ∀ᵐ x ∂cleanOuterEnergyMeasure S, x ∈ outerBox := by
  rw [cleanOuterEnergyMeasure]
  refine Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr fun q hq => ?_) _
  simp only [Finset.mem_product] at hq
  refine Measure.ae_smul_measure ?_ _
  simp only [ae_dirac_eq, Filter.eventually_pure]
  exact cleanOuterPoint_mem_outerBox hp4 hq.1.1 hq.1.2.1 hq.1.2.2 hq.2

/-- The repaired exterior measure normalized by its positive total mass. -/
def cleanOuterProbMeasure (S : Finset (Option K)) (hS : S.Nonempty)
    (hmass : 0 < cleanOuterTotalMass S) : ProbabilityMeasure (ℝ × ℝ × ℝ) :=
  ⟨(ENNReal.ofReal (cleanOuterTotalMass S))⁻¹ • cleanOuterEnergyMeasure S, by
    constructor
    rw [smul_apply, smul_eq_mul, cleanOuterEnergyMeasure_univ hS,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hmass).ne' ENNReal.ofReal_ne_top]⟩

theorem cleanOuterProbMeasure_ae_mem_outerBox {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : S.Nonempty) (hmass : 0 < cleanOuterTotalMass S) :
    ∀ᵐ x ∂(cleanOuterProbMeasure S hS hmass : Measure (ℝ × ℝ × ℝ)), x ∈ outerBox :=
  Measure.ae_smul_measure (cleanOuterEnergyMeasure_ae_mem_outerBox hp4 S) _

theorem cleanOuterTotalMass_mul_integral {S : Finset (Option K)} (hS : S.Nonempty)
    (hmass : 0 < cleanOuterTotalMass S) (g : ℝ × ℝ × ℝ → ℝ) :
    cleanOuterTotalMass S *
        ∫ p, g p ∂(cleanOuterProbMeasure S hS hmass : Measure (ℝ × ℝ × ℝ)) =
      ∫ p, g p ∂cleanOuterEnergyMeasure S := by
  change cleanOuterTotalMass S *
      ∫ p, g p ∂((ENNReal.ofReal (cleanOuterTotalMass S))⁻¹ • cleanOuterEnergyMeasure S) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hmass.le, smul_eq_mul,
    mul_inv_cancel_left₀ hmass.ne']

end CleanMeasure

/-! ## Prokhorov extraction with the repaired exterior measure -/

section CleanExtraction

/-- Unconditional Prokhorov extraction of a `TwoCopies.RowLimit` whose exterior law comes from
the repaired measure, along any sequence of prime-field projective cliques at ratio `5 / 8`.
The interior fields come from `exists_rowLimit_subseq`; `mass` and `cubic` are unchanged,
`cross` moves by `O(n^(-1/2))`, and `lower` holds by domination of the second column. -/
theorem exists_cleanRowLimit_subseq
    {p : ℕ → ℕ} [∀ k, Fact (p k).Prime] (hp4 : ∀ k, p k % 4 = 1)
    (S : ∀ k, Finset (Option (ZMod (p k))))
    (hn : ∀ k, 3 ≤ (S k).card)
    (hc : ∀ k, ∀ a ∈ S k, ∀ b ∈ S k, a ≠ b → Spectral.projConfR (ZMod (p k)) a b = 1)
    (hinf : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hcard : Tendsto (fun k => ((S k).card : ℝ)) atTop atTop)
    (hr : Tendsto (fun k => TwoCopies.scale (S k)) atTop (𝓝 (5 / 8))) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (ℝ × ℝ)) (ν : Measure (ℝ × ℝ × ℝ)),
      StrictMono φ ∧
      TwoCopies.RowLimit atTop (fun k => S (φ k)) (μ : Measure (ℝ × ℝ)) ν
        Prod.fst Prod.snd Prod.fst (fun q => q.2.1) (fun q => q.2.2) ∧
      (∀ᵐ a ∂(μ : Measure (ℝ × ℝ)), a.1 ∈ Set.Icc (-2 : ℝ) 2) ∧
      (∀ᵐ z ∂ν, z.1 ∈ Set.Icc (-2 : ℝ) 2) ∧
      Tendsto (fun k => finiteInteriorEnergy (S (φ k))) atTop
        (𝓝 (∫ a, fiveCertEnergy a.1 ![1, a.1 - 5 / 8, 5 / 8, 5 / 8 * a.2]
          ∂(μ : Measure (ℝ × ℝ)))) ∧
      Tendsto (fun k => cleanFiniteExteriorEnergy (S (φ k))) atTop
        (𝓝 (∫ z, fiveCertEnergy z.1 ![0, 0, z.2.1, z.2.2] ∂ν)) := by
  have hn2 : ∀ k, 2 ≤ (S k).card := fun k => by have := hn k; omega
  have hS_ne : ∀ k, (S k).Nonempty := fun k => Finset.card_pos.mp (by have := hn k; omega)
  have hquart : Tendsto (fun k => max (Higher.quartetMeanSq (S k) - 4) 0) atTop (𝓝 0) := by
    have h : ∀ k, max (Higher.quartetMeanSq (S k) - 4) 0 = 0 := fun k =>
      max_eq_right (by linarith [quartetMeanSq_le_four (hp4 k) (S k)])
    simp only [h]
    exact tendsto_const_nhds
  obtain ⟨φ₁, μ, ν₁, hφ₁, -, hlaw₁, hμ_supp, -, hint₁, -⟩ :=
    exists_rowLimit_subseq hp4 S hn2 hc hinf hr hquart
  have hq₁ : ∀ k, Fintype.card (ZMod (p (φ₁ k))) % 4 = 1 := fun k => by
    simpa [ZMod.card] using hp4 (φ₁ k)
  have hinf₁ : Tendsto (fun k => (Fintype.card (ZMod (p (φ₁ k))) : ℝ)) atTop atTop :=
    (hinf.comp hφ₁.tendsto_atTop).congr fun k => by simp [ZMod.card]
  have hL := (hlaw₁.exterior hq₁ (fun k => hn2 (φ₁ k)) (fun k => hc (φ₁ k)) hinf₁
    (hr.comp hφ₁.tendsto_atTop)).2.2
  set L := ∫ z, z.2.1 ^ 2 ∂ν₁
  have evL : ∀ᶠ k in atTop, L / 2 ≤ TwoCopies.outerRows (S (φ₁ k)) (fun _ y _ => y ^ 2) :=
    hlaw₁.mass.eventually (le_mem_nhds (by linarith))
  have ev24 := hφ₁.tendsto_atTop.eventually
    (eventually_scale_and_outerTotalMass_bounds hp4 S hn2 hc hinf hr hquart)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (evL.and ev24)
  have hclean_mem : ∀ k, cleanOuterTotalMass (S (φ₁ (k + N))) ∈ Set.Icc (L / 2) 24 := fun k => by
    obtain ⟨h1, -, h2⟩ := hN (k + N) (Nat.le_add_left N k)
    have hle := cleanOuterTotalMass_le (S (φ₁ (k + N)))
    rw [cleanOuterTotalMass_eq_add] at hle ⊢
    have h0 := cleanOuterRows_secondCol_nonneg (S := S (φ₁ (k + N)))
    exact ⟨by linarith, by linarith [h2.2]⟩
  have hcol24 : ∀ k,
      TwoCopies.outerRows (S (φ₁ (k + N))) (fun _ _ y' => y' ^ 2) ≤ 24 := fun k => by
    obtain ⟨-, -, h2⟩ := hN (k + N) (Nat.le_add_left N k)
    have h0 := outerRows_mass_nonneg (S := S (φ₁ (k + N)))
    rw [outerTotalMass_eq_add] at h2
    linarith [h2.2]
  have hmass_pos : ∀ k, 0 < cleanOuterTotalMass (S (φ₁ (k + N))) := fun k =>
    lt_of_lt_of_le (by linarith) (hclean_mem k).1
  let νSeq : ℕ → ProbabilityMeasure (ℝ × ℝ × ℝ) := fun k =>
    cleanOuterProbMeasure (S (φ₁ (k + N))) (hS_ne _) (hmass_pos k)
  have hνSeq_supp : ∀ k, ∀ᵐ x ∂(νSeq k : Measure (ℝ × ℝ × ℝ)), x ∈ outerBox := fun k =>
    cleanOuterProbMeasure_ae_mem_outerBox (hp4 (φ₁ (k + N))) (hS_ne _) (hmass_pos k)
  obtain ⟨σ₂, ν₀, hσ₂, hν₀_tend₂, hν₀_box⟩ :=
    exists_weakLimit_of_compact_support isCompact_outerBox νSeq hνSeq_supp
  obtain ⟨M, hM_box, σ₃, hσ₃, hM_tend⟩ :=
    isCompact_Icc.isSeqCompact fun k => hclean_mem (σ₂ k)
  have hM_nn : 0 ≤ M := le_trans (by linarith) hM_box.1
  let τ : ℕ → ℕ := fun k => σ₂ (σ₃ k) + N
  have hτ : StrictMono τ := fun a b hab => Nat.add_lt_add_right (hσ₂ (hσ₃ hab)) N
  let ψ : ℕ → ℕ := fun k => φ₁ (τ k)
  have hψ : StrictMono ψ := hφ₁.comp hτ
  let ν : Measure (ℝ × ℝ × ℝ) := ENNReal.ofReal M • (ν₀ : Measure (ℝ × ℝ × ℝ))
  have hν₀_tend : Tendsto (fun k => νSeq (σ₂ (σ₃ k))) atTop (𝓝 ν₀) :=
    hν₀_tend₂.comp hσ₃.tendsto_atTop
  have houter_conv : ∀ {g : ℝ × ℝ × ℝ → ℝ}, ContinuousOn g outerBox →
      Tendsto (fun k => ∫ x, g x ∂cleanOuterEnergyMeasure (S (ψ k))) atTop
        (𝓝 (∫ x, g x ∂ν)) := by
    intro g hg
    have h1 := hM_tend.mul (tendsto_integral_outerBox hν₀_tend
      (fun k => hνSeq_supp (σ₂ (σ₃ k))) hν₀_box hg)
    have hlim : M * ∫ x, g x ∂(ν₀ : Measure (ℝ × ℝ × ℝ)) = ∫ x, g x ∂ν := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hM_nn, smul_eq_mul]
    rw [hlim] at h1
    exact h1.congr fun k =>
      cleanOuterTotalMass_mul_integral (hS_ne (ψ k)) (hmass_pos (σ₂ (σ₃ k))) g
  -- the first-column observables
  have hmass : Tendsto (fun k => TwoCopies.outerRows (S (ψ k)) (fun _ y _ => y ^ 2))
      atTop (𝓝 (∫ z, z.2.1 ^ 2 ∂ν)) :=
    (houter_conv ((continuous_fst.comp continuous_snd).continuousOn.pow 2)).congr
      fun k => integral_cleanOuterEnergyMeasure_mass (S (ψ k))
  have hcubic : Tendsto (fun k => TwoCopies.outerRows (S (ψ k)) (fun x y _ => x * y ^ 2))
      atTop (𝓝 (∫ z, z.1 * z.2.1 ^ 2 ∂ν)) :=
    (houter_conv (continuous_fst.continuousOn.mul
      ((continuous_fst.comp continuous_snd).continuousOn.pow 2))).congr
      fun k => integral_cleanOuterEnergyMeasure_cubic (S (ψ k))
  -- the cross moment, up to the `O(n^(-1/2))` repeated-triple shift
  have hclean_cross : Tendsto (fun k => cleanOuterRows (S (ψ k)) (fun _ y y' => y * y'))
      atTop (𝓝 (∫ z, z.2.1 * z.2.2 ∂ν)) :=
    (houter_conv ((continuous_fst.comp continuous_snd).continuousOn.mul
      (continuous_snd.comp continuous_snd).continuousOn)).congr
      fun k => integral_cleanOuterEnergyMeasure_cross (S (ψ k))
  have hdiff : Tendsto (fun k => TwoCopies.outerRows (S (ψ k)) (fun _ y y' => y * y') -
      cleanOuterRows (S (ψ k)) (fun _ y y' => y * y')) atTop (𝓝 0) := by
    have hcardψ : Tendsto (fun k => ((S (ψ k)).card : ℝ)) atTop atTop :=
      hcard.comp hψ.tendsto_atTop
    have h72 : Tendsto (fun k => Real.sqrt (72 / ((S (ψ k)).card : ℝ))) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_const_nhds.div_atTop hcardψ : Tendsto (fun k => (72 : ℝ) /
          ((S (ψ k)).card : ℝ)) atTop (𝓝 0))
      rw [Real.sqrt_zero] at this
      exact this
    refine squeeze_zero_norm (fun k => ?_) h72
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    have hqk : Fintype.card (ZMod (p (ψ k))) % 4 = 1 := by simpa [ZMod.card] using hp4 (ψ k)
    have hN0 : (0 : ℝ) < (S (ψ k)).card := by exact_mod_cast (by have := hn (ψ k); omega)
    refine (sq_outerRows_cross_sub_le hqk (hn (ψ k))).trans ?_
    have h24 := hcol24 (σ₂ (σ₃ k))
    calc 3 / ((S (ψ k)).card : ℝ) * TwoCopies.outerRows (S (ψ k)) (fun _ _ y' => y' ^ 2)
        ≤ 3 / ((S (ψ k)).card : ℝ) * 24 := mul_le_mul_of_nonneg_left h24 (by positivity)
      _ = 72 / ((S (ψ k)).card : ℝ) := by ring
  have hcross : Tendsto (fun k => TwoCopies.outerRows (S (ψ k)) (fun _ y y' => y * y'))
      atTop (𝓝 (∫ z, z.2.1 * z.2.2 ∂ν)) := by
    have h := hclean_cross.add hdiff
    rw [add_zero] at h
    exact h.congr fun k => by ring
  -- the second column, by domination
  have hsecondCol : Tendsto (fun k => cleanOuterRows (S (ψ k)) (fun _ _ y' => y' ^ 2))
      atTop (𝓝 (∫ z, z.2.2 ^ 2 ∂ν)) :=
    (houter_conv ((continuous_snd.comp continuous_snd).continuousOn.pow 2)).congr
      fun k => integral_cleanOuterEnergyMeasure_secondCol (S (ψ k))
  have hlower : (∫⁻ z, ENNReal.ofReal (z.2.2 ^ 2) ∂ν) ≤
      liminf (fun k =>
        ENNReal.ofReal (TwoCopies.outerRows (S (ψ k)) (fun _ _ y' => y' ^ 2))) atTop := by
    have hint0 : Integrable (fun z : ℝ × ℝ × ℝ => z.2.2 ^ 2) (ν₀ : Measure (ℝ × ℝ × ℝ)) := by
      refine (integrable_const (1 : ℝ)).mono'
        ((continuous_snd.comp continuous_snd).pow 2).aestronglyMeasurable ?_
      filter_upwards [hν₀_box] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |z.2.2| ≤ 1 := abs_le.mpr hz.2.2
      nlinarith [sq_abs z.2.2, abs_nonneg z.2.2]
    have hint : Integrable (fun z : ℝ × ℝ × ℝ => z.2.2 ^ 2) ν :=
      hint0.smul_measure ENNReal.ofReal_ne_top
    have hlhs : (∫⁻ z, ENNReal.ofReal (z.2.2 ^ 2) ∂ν) = ENNReal.ofReal (∫ z, z.2.2 ^ 2 ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)).symm
    have hlim : Tendsto
        (fun k => ENNReal.ofReal (cleanOuterRows (S (ψ k)) (fun _ _ y' => y' ^ 2)))
        atTop (𝓝 (ENNReal.ofReal (∫ z, z.2.2 ^ 2 ∂ν))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsecondCol
    calc (∫⁻ z, ENNReal.ofReal (z.2.2 ^ 2) ∂ν)
        = liminf (fun k =>
            ENNReal.ofReal (cleanOuterRows (S (ψ k)) (fun _ _ y' => y' ^ 2))) atTop :=
          hlhs.trans hlim.liminf_eq.symm
      _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun k =>
          ENNReal.ofReal_le_ofReal cleanOuterRows_secondCol_le)
  have hlaw : TwoCopies.RowLimit atTop (fun k => S (ψ k)) (μ : Measure (ℝ × ℝ)) ν
      Prod.fst Prod.snd Prod.fst (fun q => q.2.1) (fun q => q.2.2) :=
    { mt := measurable_fst
      mm := measurable_snd
      ms := measurable_fst
      mw := measurable_fst.comp measurable_snd
      mw' := measurable_snd.comp measurable_snd
      centered := hlaw₁.centered.comp hτ.tendsto_atTop
      average := hlaw₁.average.comp hτ.tendsto_atTop
      mixed := hlaw₁.mixed.comp hτ.tendsto_atTop
      innerNorm := hlaw₁.innerNorm.comp hτ.tendsto_atTop
      mass := hmass
      cross := hcross
      cubic := hcubic
      lower := hlower }
  have hext_energy : Tendsto (fun k => cleanFiniteExteriorEnergy (S (ψ k))) atTop
      (𝓝 (∫ z, fiveCertEnergy z.1 ![0, 0, z.2.1, z.2.2] ∂ν)) :=
    (houter_conv continuousOn_outerEnergy).congr
      fun k => integral_cleanOuterEnergyMeasure_energy (S (ψ k))
  exact ⟨ψ, μ, ν, hψ, hlaw, hμ_supp, Measure.ae_smul_measure (hν₀_box.mono fun _ h => h.1) _,
    hint₁.comp hτ.tendsto_atTop, hext_energy⟩

/-- `cleanEnergy_contradiction`: no sequence of prime-field projective cliques at ratio `5 / 8`
has nonpositive limit superior of `finiteInteriorEnergy + cleanFiniteExteriorEnergy`. -/
theorem cleanEnergy_contradiction
    {p : ℕ → ℕ} [∀ k, Fact (p k).Prime] (hp4 : ∀ k, p k % 4 = 1)
    (S : ∀ k, Finset (Option (ZMod (p k))))
    (hn : ∀ k, 3 ≤ (S k).card)
    (hc : ∀ k, ∀ a ∈ S k, ∀ b ∈ S k, a ≠ b → Spectral.projConfR (ZMod (p k)) a b = 1)
    (hinf : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (hcard : Tendsto (fun k => ((S k).card : ℝ)) atTop atTop)
    (hr : Tendsto (fun k => TwoCopies.scale (S k)) atTop (𝓝 (5 / 8)))
    (henergy : Tendsto (fun k =>
      max (finiteInteriorEnergy (S k) + cleanFiniteExteriorEnergy (S k)) 0) atTop (𝓝 0)) :
    False := by
  obtain ⟨φ, μ, ν, hφ, hlaw, hμ_supp, hν_supp, hint_tend, hext_tend⟩ :=
    exists_cleanRowLimit_subseq hp4 S hn hc hinf hcard hr
  have hmax_eq :
      max ((∫ a, fiveCertEnergy a.1 ![1, a.1 - 5 / 8, 5 / 8, 5 / 8 * a.2]
            ∂(μ : Measure (ℝ × ℝ))) +
          (∫ z, fiveCertEnergy z.1 ![0, 0, z.2.1, z.2.2] ∂ν)) 0 = 0 :=
    tendsto_nhds_unique ((hint_tend.add hext_tend).max tendsto_const_nhds)
      (henergy.comp hφ.tendsto_atTop)
  have htotal :
      (∫ a, fiveCertEnergy a.1 ![1, a.1 - 5 / 8, 5 / 8, 5 / 8 * a.2] ∂(μ : Measure (ℝ × ℝ))) +
        (∫ z, fiveCertEnergy z.1 ![0, 0, z.2.1, z.2.2] ∂ν) ≤ 0 :=
    (le_max_left _ _).trans_eq hmax_eq
  have hquart : Tendsto (fun k => max (Higher.quartetMeanSq (S (φ k)) - 4) 0) atTop (𝓝 0) := by
    have h : ∀ k, max (Higher.quartetMeanSq (S (φ k)) - 4) 0 = 0 := fun k =>
      max_eq_right (by linarith [quartetMeanSq_le_four (hp4 (φ k)) (S (φ k))])
    simp only [h]
    exact tendsto_const_nhds
  exact fiveEighths_clique_family_contradiction
    (fun k => by simpa [ZMod.card] using hp4 (φ k))
    (fun k => by have := hn (φ k); omega)
    (fun k => hc (φ k))
    ((hinf.comp hφ.tendsto_atTop).congr fun k => by simp [ZMod.card])
    (hr.comp hφ.tendsto_atTop) hquart hlaw hμ_supp hν_supp htotal

/-- No `PrimeCliqueSeq` at ratio `5 / 8` has nonpositive limit superior of the interior energy
plus the repaired exterior energy. -/
theorem fiveEighths_no_primeCliqueSeq_of_cleanEnergy (seq : PrimeCliqueSeq)
    (hp_top : Tendsto seq.p atTop atTop)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
      atTop (𝓝 (5 / 8)))
    (henergy : Tendsto (fun k =>
      have : Fact (seq.p k).Prime := seq.prime k
      max (finiteInteriorEnergy (seq.S k) + cleanFiniteExteriorEnergy (seq.S k)) 0)
        atTop (𝓝 0)) :
    False := by
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  have hinf : Tendsto (fun k => (seq.p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp_top
  have hr : Tendsto (fun k => TwoCopies.scale (seq.S k)) atTop (𝓝 (5 / 8)) := by
    simpa only [TwoCopies.scale, ZMod.card] using hratio
  exact cleanEnergy_contradiction seq.mod_four seq.S
    (fun k => le_trans (by decide : 3 ≤ 5) (seq.card_ge_five k)) seq.clique hinf
    (tendsto_natCast_atTop_atTop.comp seq.card_tendsto) hr henergy

end CleanExtraction

/-! ## Row 12 from the shifted chart moments alone -/

section Sequences

/-- `hcomp_ext` for the repaired exterior energy, unconditionally: along every prime clique
sequence at ratio `5 / 8`, `cleanFiniteExteriorEnergy ≤ chartExteriorEnergy + o(1)` with
`D(t) = t - 5/8`. -/
theorem eventually_cleanFiniteExteriorEnergy_le (seq : PrimeCliqueSeq)
    (hp_top : Tendsto seq.p atTop atTop)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (5 / 8))) :
    ∀ ε > 0, ∀ᶠ k in atTop,
      have : Fact (seq.p k).Prime := seq.prime k
      cleanFiniteExteriorEnergy (seq.S k) ≤ chartExteriorEnergy chartShift (seq.S k) + ε := by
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
  have evB : ∀ᶠ k in atTop, 51 * m * (1 / ((seq.S k).card : ℝ)) < ε / 2 := by
    have := hn0.const_mul (51 * m)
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
  have key := cleanFiniteExteriorEnergy_le hq (seq.clique k) (by omega) hr
    (fun T hT => hasseRest_of_prime hp4 hT)
    (fun T hT z hz => by
      simp only [Finset.mem_product] at hT
      exact abs_outside_le_two hp4 hT.1 hT.2.1 hT.2.2 hz) hm (by positivity) herr
  have hB' : 51 * m / ((seq.S k).card : ℝ) < ε / 2 := by
    rw [div_eq_mul_one_div]; exact hB
  linarith

/-- The shifted chart moments give `liminf E_T ⟨v₂, T_p v₂⟩ ≥ 0` along a prime clique sequence
at ratio `5 / 8`. This is the operator step inside
`paleyCliqueConst_lt_fiveEighths_of_shifted_moments`, stated for one sequence. -/
theorem eventually_chartOperatorForm_ge (d : ℝ → ℝ) (b : ℝ) (seq : PrimeCliqueSeq)
    (hp_top : Tendsto seq.p atTop atTop)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
      (𝓝 (5 / 8)))
    (hmom : ChartShiftedMoments d b seq) :
    ∀ η > 0, ∀ᶠ k in atTop,
      have : Fact (seq.p k).Prime := seq.prime k
      chartOperatorForm d b (seq.S k) ≥ -η := by
  intro η hη
  obtain ⟨CF, hCF, hF⟩ :=
    CliqueFrameSecondMoment.tau_cliqueFrame_sq_le_unconditional (1 / 2) (by norm_num)
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  obtain ⟨M, hM, hmom⟩ := hmom
  set ε := η / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hMε : 0 < M + ε := by linarith
  have hr0 : 0 ≤ M / (M + ε) := div_nonneg hM hMε.le
  have hr1 : M / (M + ε) < 1 := (div_lt_one hMε).mpr (by linarith)
  obtain ⟨K, hK, hdecay⟩ := exists_llExp_decay hr0 hr1
  obtain ⟨C, hC⟩ := hmom K hK
  set η' := ε ^ 2 / (CF * (M + ε) ^ 2) with hη'
  have hη'0 : 0 < η' := by positivity
  have hpR : Tendsto (fun k => (seq.p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp_top
  have hdk := hpR.eventually (hdecay (C / (M + ε)) η' hη'0)
  have hsix : ∀ᶠ k in atTop, 6 ≤ (seq.S k).card :=
    seq.card_tendsto.eventually (eventually_ge_atTop 6)
  have hhalf : ∀ᶠ k in atTop, (1 / 2 : ℝ) < ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ) :=
    hratio.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hC, hdk, hsix, hhalf] with k hCk hdk hk6 hkh
  obtain ⟨hm1, hdec⟩ := hdk
  simp only at hCk ⊢
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by
    rw [ZMod.card]
    exact seq.mod_four k
  set m := llExp K (seq.p k : ℝ) with hmdef
  obtain ⟨E, hEs, hEpos, hEle⟩ := exists_chart_tail_majorant hq d b hM hε.le hm1
  have hE0 := normTrace_mul_self_nonneg hEs
  have hpow : 0 < (M + ε) ^ (2 * m) := pow_pos hMε _
  have hsqrtp : 0 < Real.sqrt (seq.p k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (seq.prime k).out.pos)
  have hEtau : normTrace (E * E) ≤ (M + ε) ^ 2 * ((M / (M + ε)) ^ (2 * m) +
      (C / (M + ε)) ^ (2 * m) / Real.sqrt (seq.p k : ℝ)) := by
    calc normTrace (E * E) ≤ (M + ε) ^ 2 * normTrace ((M • 1 - chartCompressed d b) ^ (2 * m)) /
          (M + ε) ^ (2 * m) := (le_div_iff₀ hpow).mpr hEle
      _ ≤ (M + ε) ^ 2 * (M ^ (2 * m) + C ^ (2 * m) / Real.sqrt (seq.p k : ℝ)) /
          (M + ε) ^ (2 * m) := by gcongr
      _ = _ := by
          rw [div_pow, div_pow]
          field_simp
  have hcard : (1 / 2 : ℝ) * Real.sqrt (seq.p k : ℝ) ≤ (seq.S k).card := by
    rw [lt_div_iff₀ hsqrtp] at hkh
    exact hkh.le
  have hFk := hF (seq.p k) (seq.mod_four k) (seq.S k) (seq.clique k) hk6 hcard
  rw [sq] at hFk
  have hlogp : 0 ≤ Real.log (seq.p k : ℝ) := Real.log_nonneg (by
    exact_mod_cast (seq.prime k).out.one_lt.le)
  have hbound : normTrace (Spectral.cliqueFrame (seq.S k) * Spectral.cliqueFrame (seq.S k)) *
      normTrace (E * E) ≤ ε ^ 2 := by
    calc _ ≤ CF * Real.log (seq.p k : ℝ) * normTrace (E * E) :=
          mul_le_mul_of_nonneg_right hFk hE0
      _ ≤ CF * Real.log (seq.p k : ℝ) * ((M + ε) ^ 2 * ((M / (M + ε)) ^ (2 * m) +
          (C / (M + ε)) ^ (2 * m) / Real.sqrt (seq.p k : ℝ))) :=
          mul_le_mul_of_nonneg_left hEtau (by positivity)
      _ = CF * (M + ε) ^ 2 * (Real.log (seq.p k : ℝ) * ((M / (M + ε)) ^ (2 * m) +
          (C / (M + ε)) ^ (2 * m) / Real.sqrt (seq.p k : ℝ))) := by ring
      _ ≤ CF * (M + ε) ^ 2 * η' := mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = ε ^ 2 := by rw [hη']; field_simp
  have hroot : Real.sqrt (normTrace (Spectral.cliqueFrame (seq.S k) *
      Spectral.cliqueFrame (seq.S k)) * normTrace (E * E)) ≤ ε := by
    rw [Real.sqrt_le_left hε.le]
    exact hbound
  have hlow := neg_sub_sqrt_le_chartOperatorForm hq (seq.clique k) (by omega) hEs hEpos
  linarith

/-- **Row 12 (`5 / 8`) from the shifted chart moments alone.** If along every prime clique
sequence at ratio `5 / 8` the compressed chart operator at `D(t) = t - 5/8` has the even shifted
moments of `ChartShiftedMoments`, then `paleyCliqueConst < 5 / 8`. The interior comparison is
`eventually_finiteInteriorEnergy_le`, the repaired exterior comparison is
`eventually_cleanFiniteExteriorEnergy_le`, the chart step is `chartTwoCopyEnergy_le`, and the
limit is `fiveEighths_no_primeCliqueSeq_of_cleanEnergy`; no comparison, repeated-anchor,
quartet or operator hypothesis remains. -/
theorem paleyCliqueConst_lt_fiveEighths_of_chartShiftedMoments_only (b : ℝ)
    (h : ∀ seq : PrimeCliqueSeq,
      StrictMono seq.p →
      Tendsto seq.p atTop atTop →
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 (5 / 8)) →
      ChartShiftedMoments chartShift b seq) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  by_contra! hle
  obtain ⟨seq, hmono, hp_top, hratio⟩ :=
    Higher.SignedChainBridge.exists_primeCliqueSeq_of_le_paleyCliqueConst (by norm_num) hle
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  have hop := eventually_chartOperatorForm_ge chartShift b seq hp_top hratio
    (h seq hmono hp_top hratio)
  have hint := eventually_finiteInteriorEnergy_le seq hp_top hratio
  have hext := eventually_cleanFiniteExteriorEnergy_le seq hp_top hratio
  refine fiveEighths_no_primeCliqueSeq_of_cleanEnergy seq hp_top hratio
    (tendsto_max_zero_iff.2 fun ε hε => ?_)
  filter_upwards [hint (ε / 3) (by positivity), hext (ε / 3) (by positivity),
    hop (ε / 3) (by positivity)] with k h1 h2 h3
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by
    rw [ZMod.card]
    exact seq.mod_four k
  have hle := chartTwoCopyEnergy_le hq (seq.clique k) chartShift b
  have hsplit := chartTwoCopyEnergy_eq_split hq (seq.clique k) chartShift
  simp only at h1 h2 h3 ⊢
  linarith

end Sequences

end Paley.FreeProb.Row12DistinctTripleRepair

end
