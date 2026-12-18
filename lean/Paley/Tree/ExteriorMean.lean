/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Paley.Spectral.OutlierBound

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exterior Mean Identities (`lem:exmean`) on the Projective Line

Implements the exact finite-field conference-matrix identities and numerical constant verification
used in Lemma 14.2 (`lem:exmean`, the manuscript ):
- `cliqueCorrH`: extended clique correlation `h_{z, u} = n⁻¹ ∑_{a ∈ S} C_{z, a} C_{u, a}` on
 `Option K × Option K`.
- `sum_projConf_mul_cliqueCorrH_eq_zero`: for any `z ∉ S`, `∑_u C_{z, u} h_{z, u} = 0`.
- `sum_cliqueCorrH_sq_eq`: for any `z ∉ S`, `∑_u h_{z, u}² = q / n`.
- `sum_clique_projConf_mul_cliqueCorrH_eq`: for a projective clique `S` and `z ∉ S`,
 `∑_{u ∈ S} C_{z, u} h_{z, u} = g_z² / n - 1`.
- `cliqueCorrH_cubic_cauchy_schwarz`: for `z ∉ S`,
 `(∑_u C_{z, u} h_{z, u}³)² ≤ (q / n) ∑_{u ≠ z} (h_{z, u}² - 1 / n)²`.
- `exmean_const_lt_038`: exact rational verification at `c = 5/8` that
 `√(c (4 - c²)) / 4 < 38 / 100`.
-/

open scoped BigOperators

public section

namespace Paley.Tree

section ExteriorCorrelations

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Extended clique correlation `h_{z, u} = n⁻¹ ∑_{a ∈ S} C_{z, a} C_{u, a}` on `ℙ¹(K)`. -/
@[expose] noncomputable def cliqueCorrH (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (z u : Option K) : ℝ :=
  ((S.card : ℝ)⁻¹) * ∑ a ∈ S, Spectral.projConfR K z a * Spectral.projConfR K u a

/-- Projective clique sum `g_z = ∑_{a ∈ S} C_{z, a}` on `ℙ¹(K)`. -/
@[expose] noncomputable def cliqueSignSum (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (z : Option K) : ℝ :=
  ∑ a ∈ S, Spectral.projConfR K z a

/-- Orthogonality of projective conference matrix rows:
`∑_u C_{x, u} C_{y, u} = q` if `x = y` and `0` if `x ≠ y`. -/
lemma sum_projConfR_mul (hq : Fintype.card K % 4 = 1) (x y : Option K) :
    ∑ u : Option K, Spectral.projConfR K x u * Spectral.projConfR K y u =
      if x = y then (Fintype.card K : ℝ) else 0 := by
  have hent := congrFun (congrFun (Spectral.projConfR_mul_self (K := K) hq) x) y
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_boole] at hent
  simpa only [Spectral.projConfR_symm hq y] using hent

/-- For any `z ∉ S`, `∑_u C_{z, u} h_{z, u} = 0` (`lem:exmean`). -/
theorem sum_projConf_mul_cliqueCorrH_eq_zero (hq : Fintype.card K % 4 = 1)
    (S : Finset (Option K)) {z : Option K} (hz : z ∉ S) :
    ∑ u : Option K, Spectral.projConfR K z u * cliqueCorrH K S z u = 0 := by
  have hrew : ∑ u : Option K, Spectral.projConfR K z u * cliqueCorrH K S z u =
      ((S.card : ℝ)⁻¹) * ∑ a ∈ S, Spectral.projConfR K z a *
        ∑ u : Option K, Spectral.projConfR K z u * Spectral.projConfR K a u := by
    unfold cliqueCorrH
    calc ∑ u : Option K, Spectral.projConfR K z u *
          ((S.card : ℝ)⁻¹ * ∑ a ∈ S, Spectral.projConfR K z a * Spectral.projConfR K u a)
        = (S.card : ℝ)⁻¹ * ∑ u : Option K, ∑ a ∈ S,
            Spectral.projConfR K z u * (Spectral.projConfR K z a * Spectral.projConfR K u a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by rw [← mul_assoc, mul_comm _ ((S.card : ℝ)⁻¹),
            mul_assoc, Finset.mul_sum]
      _ = (S.card : ℝ)⁻¹ * ∑ a ∈ S, ∑ u : Option K,
            Spectral.projConfR K z a * (Spectral.projConfR K z u * Spectral.projConfR K a u) := by
          rw [Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
          rw [Spectral.projConfR_symm hq u a]; ring
      _ = (S.card : ℝ)⁻¹ * ∑ a ∈ S, Spectral.projConfR K z a *
            ∑ u : Option K, Spectral.projConfR K z u * Spectral.projConfR K a u := by
          congr 1; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  rw [hrew]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a ha => ?_)
  have hza : z ≠ a := fun h => hz (h ▸ ha)
  rw [sum_projConfR_mul hq z a, ite_eq_right_iff.mpr (fun h => absurd h hza), mul_zero]

/-- For any `z ∉ S` (`S.Nonempty`), `∑_u h_{z, u}² = q / n` (`lem:exmean`). -/
theorem sum_cliqueCorrH_sq_eq (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hS : S.Nonempty) {z : Option K} (hz : z ∉ S) :
    ∑ u : Option K, (cliqueCorrH K S z u) ^ 2 = (Fintype.card K : ℝ) / (S.card : ℝ) := by
  have hn_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  unfold cliqueCorrH
  have hsq : ∀ u : Option K,
      ((S.card : ℝ)⁻¹ * ∑ a ∈ S, Spectral.projConfR K z a * Spectral.projConfR K u a) ^ 2 =
      ((S.card : ℝ)⁻¹) ^ 2 *
        ∑ a ∈ S, ∑ b ∈ S,
          (Spectral.projConfR K z a * Spectral.projConfR K z b) *
            (Spectral.projConfR K a u * Spectral.projConfR K b u) := fun u => by
    rw [mul_pow]
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Spectral.projConfR_symm hq u a, Spectral.projConfR_symm hq u b]; ring
  simp_rw [hsq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ a ∈ S,
      ∑ u : Option K, ∑ b ∈ S,
        (Spectral.projConfR K z a * Spectral.projConfR K z b) *
          (Spectral.projConfR K a u * Spectral.projConfR K b u) =
      (Fintype.card K : ℝ) := fun a ha => by
    rw [Finset.sum_comm]
    have hdiag : ∀ b ∈ S,
        ∑ u : Option K,
          (Spectral.projConfR K z a * Spectral.projConfR K z b) *
            (Spectral.projConfR K a u * Spectral.projConfR K b u) =
        if a = b then (Fintype.card K : ℝ) else 0 := fun b hb => by
      rw [← Finset.mul_sum, sum_projConfR_mul hq a b]
      split_ifs with hab
      · subst hab
        have hza : z ≠ a := fun h => hz (h ▸ ha)
        have hsq1 : Spectral.projConfR K z a * Spectral.projConfR K z a = 1 := by
          have := Spectral.projConfR_sq_eq_one_of_ne hq hza
          linarith [sq (Spectral.projConfR K z a)]
        rw [hsq1, one_mul]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq S a, ite_eq_left_iff.mpr fun h => absurd ha h]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  field_simp [hn_pos.ne']

/-- For a projective clique `S` (`∀ a ∈ S, ∀ b ∈ S, a ≠ b → C_{a, b} = 1`) and `z ∉ S`,
`∑_{u ∈ S} C_{z, u} h_{z, u} = g_z² / n - 1` (`lem:exmean`). -/
theorem sum_clique_projConf_mul_cliqueCorrH_eq (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hS : S.Nonempty)
    (hclique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Spectral.projConfR K a b = 1)
    {z : Option K} (hz : z ∉ S) :
    ∑ u ∈ S, Spectral.projConfR K z u * cliqueCorrH K S z u =
      (cliqueSignSum K S z) ^ 2 / (S.card : ℝ) - 1 := by
  have hn_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  unfold cliqueCorrH cliqueSignSum
  have hrew : ∑ u ∈ S, Spectral.projConfR K z u *
        ((S.card : ℝ)⁻¹ * ∑ a ∈ S, Spectral.projConfR K z a * Spectral.projConfR K u a) =
      (S.card : ℝ)⁻¹ * ∑ a ∈ S, ∑ u ∈ S,
        Spectral.projConfR K z u * (Spectral.projConfR K z a * Spectral.projConfR K u a) := by
    calc ∑ u ∈ S, Spectral.projConfR K z u *
          ((S.card : ℝ)⁻¹ * ∑ a ∈ S, Spectral.projConfR K z a * Spectral.projConfR K u a)
        = (S.card : ℝ)⁻¹ * ∑ u ∈ S, ∑ a ∈ S,
            Spectral.projConfR K z u * (Spectral.projConfR K z a * Spectral.projConfR K u a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by rw [← mul_assoc, mul_comm _ ((S.card : ℝ)⁻¹),
            mul_assoc, Finset.mul_sum]
      _ = (S.card : ℝ)⁻¹ * ∑ a ∈ S, ∑ u ∈ S,
            Spectral.projConfR K z u * (Spectral.projConfR K z a * Spectral.projConfR K u a) := by
          rw [Finset.sum_comm]
  rw [hrew]
  have hterm : ∀ a ∈ S,
      ∑ u ∈ S, Spectral.projConfR K z u *
        (Spectral.projConfR K z a * Spectral.projConfR K u a) =
      Spectral.projConfR K z a * (∑ u ∈ S, Spectral.projConfR K z u) - 1 := fun a ha => by
    have hsplit : ∀ u ∈ S,
        Spectral.projConfR K z u * (Spectral.projConfR K z a * Spectral.projConfR K u a) =
        if u = a then 0 else Spectral.projConfR K z a * Spectral.projConfR K z u := fun u hu => by
      by_cases hua : u = a
      · subst hua
        simp [Spectral.projConfR_diag hq]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hua, hclique u hu a ha hua, mul_one]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have hsum_erase : ∑ u ∈ S.filter (fun u => ¬ u = a),
          Spectral.projConfR K z a * Spectral.projConfR K z u =
        (∑ u ∈ S, Spectral.projConfR K z a * Spectral.projConfR K z u) -
          Spectral.projConfR K z a * Spectral.projConfR K z a := by
      have hpart := Finset.sum_filter_add_sum_filter_not S (fun u => u = a)
        (fun u => Spectral.projConfR K z a * Spectral.projConfR K z u)
      have hsing : ∑ u ∈ S.filter (fun u => u = a),
          Spectral.projConfR K z a * Spectral.projConfR K z u =
          Spectral.projConfR K z a * Spectral.projConfR K z a := by
        rw [Finset.filter_eq', ite_eq_left_iff.mpr fun h => absurd ha h, Finset.sum_singleton]
      linarith
    rw [hsum_erase, ← Finset.mul_sum]
    have hza : z ≠ a := fun h => hz (h ▸ ha)
    have hsq1 : Spectral.projConfR K z a * Spectral.projConfR K z a = 1 := by
      have := Spectral.projConfR_sq_eq_one_of_ne hq hza
      linarith [sq (Spectral.projConfR K z a)]
    rw [hsq1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
    nsmul_eq_mul, mul_one, mul_sub]
  field_simp [hn_pos.ne']

/-- Cauchy-Schwarz cubic bound on exterior rows (`lem:exmean`):
for `z ∉ S`, `(∑_u C_{z, u} h_{z, u}³)² ≤ (q / n) ∑_{u ≠ z} (h_{z, u}² - 1 / n)²`. -/
theorem cliqueCorrH_cubic_cauchy_schwarz (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hS : S.Nonempty) {z : Option K} (hz : z ∉ S) :
    (∑ u : Option K, Spectral.projConfR K z u * (cliqueCorrH K S z u) ^ 3) ^ 2 ≤
      ((Fintype.card K : ℝ) / (S.card : ℝ)) *
        ∑ u ∈ Finset.univ.erase z, ((cliqueCorrH K S z u) ^ 2 - 1 / (S.card : ℝ)) ^ 2 := by
  have hzero := sum_projConf_mul_cliqueCorrH_eq_zero hq S hz
  have hshift : ∑ u : Option K, Spectral.projConfR K z u * (cliqueCorrH K S z u) ^ 3 =
      ∑ u ∈ Finset.univ.erase z,
        (Spectral.projConfR K z u * cliqueCorrH K S z u) *
          ((cliqueCorrH K S z u) ^ 2 - 1 / (S.card : ℝ)) := by
    have hfull : ∑ u : Option K, Spectral.projConfR K z u * (cliqueCorrH K S z u) ^ 3 =
        ∑ u : Option K,
          (Spectral.projConfR K z u * cliqueCorrH K S z u) *
            ((cliqueCorrH K S z u) ^ 2 - 1 / (S.card : ℝ)) := by
      have hdiff : ∑ u : Option K,
            (Spectral.projConfR K z u * cliqueCorrH K S z u) *
              ((cliqueCorrH K S z u) ^ 2 - 1 / (S.card : ℝ)) =
          (∑ u : Option K, Spectral.projConfR K z u * (cliqueCorrH K S z u) ^ 3) -
            (1 / (S.card : ℝ)) *
              ∑ u : Option K, Spectral.projConfR K z u * cliqueCorrH K S z u := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hdiff, hzero, mul_zero, sub_zero]
    rw [hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    simp [Spectral.projConfR_diag hq]
  rw [hshift]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase z)
    (fun u => Spectral.projConfR K z u * cliqueCorrH K S z u)
    (fun u => (cliqueCorrH K S z u) ^ 2 - 1 / (S.card : ℝ))
  have hleft : ∑ u ∈ Finset.univ.erase z, (Spectral.projConfR K z u * cliqueCorrH K S z u) ^ 2 ≤
      (Fintype.card K : ℝ) / (S.card : ℝ) := by
    rw [← sum_cliqueCorrH_sq_eq hq hS hz]
    calc ∑ u ∈ Finset.univ.erase z, (Spectral.projConfR K z u * cliqueCorrH K S z u) ^ 2
        = ∑ u ∈ Finset.univ.erase z, (cliqueCorrH K S z u) ^ 2 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hzu : z ≠ u := (Finset.mem_erase.mp hu).1.symm
          rw [mul_pow, Spectral.projConfR_sq_eq_one_of_ne hq hzu, one_mul]
      _ ≤ ∑ u : Option K, (cliqueCorrH K S z u) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun u => sq_nonneg _
  refine hcs.trans ?_
  exact mul_le_mul_of_nonneg_right hleft (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Exact numerical verification at `c = 5 / 8` for Lemma 14.2 (`lem:exmean`):
`√(c (4 - c²)) / 4 < 38 / 100`. -/
theorem exmean_const_lt_038 :
    let c : ℝ := 5 / 8
    Real.sqrt (c * (4 - c ^ 2)) / 4 < (38 / 100 : ℝ) := by
  intro c
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4), Real.sqrt_lt' (by norm_num)]
  dsimp only [c]
  norm_num

end ExteriorCorrelations

end Paley.Tree

end
