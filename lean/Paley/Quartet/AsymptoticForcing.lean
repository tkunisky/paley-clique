/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Basic.ConferenceMatrix
public import Paley.Frozen.Defs.PaleyCliqueConst
public import Paley.Frozen.Theorems.RichProjectivities
public import Paley.Quartet.FreeModel
public import Paley.Quartet.SpectralForcing
public import Paley.Tree.OuterRootDilation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Sign-Space Forcing and End-to-End Conditional Clique Bounds

Connects the finite sign-space forcing inequality `forcing_eigenvalue_count_ge`
(`Paley.Quartet.SpectralForcing`) and the sealed theorem `Paley.rich_projectivities` (`thm:rich`)
with the doubly-logarithmic edge transfer interface to prove upper bounds on `paleyCliqueConst`:
- `paleyCliqueConst_le_of_forcing_threshold`: if `0 ≤ λ, γ, η`, `0 < c₀`,
 `z < (3/4 + 2 η) c₀² + (λ + γ) c₀`, the operator norm of `forcingY` is uniformly bounded, the
 five nonidentity mixed forms vanish on large cliques, and for every `h > z` the sign-space
 eigenvalue count above `h` is `o(|D| / log p)`, then `paleyCliqueConst ≤ c₀`.
- `paleyCliqueConst_lt_of_forcing_threshold`: strict version `paleyCliqueConst < c₀` obtained by
 backing off `c₀` by an explicit algebraic margin `τ > 0`.
- `cliqueBound_c68634297_quartet_of_edge`: conditional assembly of `thm:quartet` (Table 1 Row 5).
- `cliqueBound_c68030_linear_of_edge`: conditional assembly of `thm:linear` (Table 1 Row 6).
- `cliqueBound_c66605_dilation_of_edge`: conditional assembly of `thm:dilation` (Table 1 Row 7).
- `cliqueBound_c64180_semicircle_of_edge`: conditional assembly of `thm:semi` (Table 1 Row 10).
-/

open scoped LinearAlgebra.Projectivization Matrix MatrixGroups Pointwise

public section

namespace Paley.Quartet

section Interfaces

/-- Uniform operator-norm bound hypothesis on `forcingY (ZMod p) b lam gam eta` for primes
`p ≡ 1 (mod 4)`. -/
@[expose] def ForcingNormBound (b lam gam eta : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
    matOpNormLe (forcingY (ZMod p) b lam gam eta) M

/-- Asymptotic mixed-form decay hypothesis (`lem:mixed`) for `forcingY - h I` on large cliques
`|A| ≥ c_min √p`. -/
@[expose] def MixedFormVanishes (b lam gam eta z c_min : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
    ∀ (hp4 : p % 4 = 1) (A : Finset (ZMod p)),
      (paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)).IsClique (A : Set (ZMod p)) →
      c_min * Real.sqrt (p : ℝ) ≤ (A.card : ℝ) →
      ∀ h : ℝ, |h| ≤ |z| + 1 →
      ∀ π : Equiv.Perm (Fin 3), π ≠ 1 →
        let S := insert none (A.image some)
        let D := forcingY (ZMod p) b lam gam eta - h • 1
        ((Spectral.orderedTriples S).card : ℝ)⁻¹ * ∑ t ∈ Spectral.orderedTriples S,
          |dotProduct (D *ᵥ Spectral.cliqueChartVec S t)
            (permMat (ZMod p) π *ᵥ Spectral.cliqueChartVec S t)| ≤ ε

/-- Doubly-logarithmic spectral edge hypothesis (`prop:transfer`): for every `h > z`, the fraction
of sign-space eigenvalues of `forcingY` strictly greater than `h` is `o(1 / log p)` along primes
`p ≡ 1 (4)`. -/
@[expose] def SignSpaceEdgeAt (b lam gam eta z : ℝ) : Prop :=
  ∀ h : ℝ, z < h → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
    ∀ (hp4 : p % 4 = 1),
      let hq4 : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
      Real.log (p : ℝ) *
        ((forcingCount (forcingY_isSymm hq4 b lam gam eta) signProj_isSymm h : ℝ) /
          ((Spectral.localSet (ZMod p)).card : ℝ)) ≤ δ

end Interfaces

section Helpers

/-- Convert `Paley.rich_projectivities` (`ℙ¹(ZMod p)`) to the `Option (ZMod p)` finset form
expected by `forcing_eigenvalue_count_ge`. -/
private lemma rich_option_of_sealed {C : ℝ}
    (hC : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (S : Set (ℙ (ZMod p) (Fin 2 → ZMod p))),
        (S.ncard : ℝ) ≤ 2 * Real.sqrt (p : ℝ) →
      ∀ (k : ℕ), 3 ≤ k → k ≤ S.ncard →
        ({g : PGL(Fin 2, ZMod p) | k ≤ (S ∩ g • S).ncard}.ncard : ℝ) ≤
          C * (S.ncard : ℝ) ^ 6 / (k : ℝ) ^ 5)
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) [Fintype (PGL(Fin 2, ZMod p))]
    {S : Finset (Option (ZMod p))} (hSle : (S.card : ℝ) ≤ 2 * Real.sqrt (p : ℝ))
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ S.card) :
    ((Finset.univ.filter fun g : PGL(Fin 2, ZMod p) =>
        k ≤ (S ∩ S.image (Spectral.pgl2Act g)).card).card : ℝ) ≤
      C * (S.card : ℝ) ^ 6 / (k : ℝ) ^ 5 := by
  classical
  let Sp : Set (ℙ (ZMod p) (Fin 2 → ZMod p)) := Spectral.optionEquivProj '' (S : Set _)
  have hSp_card : Sp.ncard = S.card := by
    rw [Set.ncard_image_of_injective _ Spectral.optionEquivProj.injective, Set.ncard_coe_finset]
  have hbound := hC p hp2 Sp (by rw [hSp_card]; exact hSle) k hk3 (by rw [hSp_card]; exact hkn)
  rw [hSp_card] at hbound
  have hset : ((Finset.univ.filter fun g : PGL(Fin 2, ZMod p) =>
        k ≤ (S ∩ S.image (Spectral.pgl2Act g)).card).card : ℝ) =
      ({g : PGL(Fin 2, ZMod p) | k ≤ (Sp ∩ g • Sp).ncard}.ncard : ℝ) := by
    rw [← Set.ncard_coe_finset]
    congr 2; ext g
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have hcard_eq : (Sp ∩ g • Sp).ncard = (S ∩ S.image (Spectral.pgl2Act g)).card := by
      have h1 : Sp ∩ g • Sp =
          Spectral.optionEquivProj '' ((S ∩ S.image (Spectral.pgl2Act g) :
            Finset (Option (ZMod p))) : Set (Option (ZMod p))) := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_image, Finset.mem_coe, Set.mem_smul_set, Sp,
          Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨y, hyS, rfl⟩, ⟨w, ⟨x, hxS, rfl⟩, hgw⟩⟩
          have hgx : Spectral.pgl2Act g x = y :=
            Spectral.optionEquivProj.injective ((Spectral.optionEquivProj_pgl2Act g x).trans hgw)
          exact ⟨y, ⟨hyS, x, hxS, hgx⟩, rfl⟩
        · rintro ⟨y, ⟨hyS, x, hxS, rfl⟩, rfl⟩
          exact ⟨⟨Spectral.pgl2Act g x, hyS, rfl⟩,
            ⟨Spectral.optionEquivProj x, ⟨x, hxS, rfl⟩,
              (Spectral.optionEquivProj_pgl2Act g x).symm⟩⟩
      rw [h1, Set.ncard_image_of_injective _ Spectral.optionEquivProj.injective,
        Set.ncard_coe_finset]
    rw [hcard_eq]
  rw [hset]; exact hbound

/-- Finite-`p` lower bound on the forcing gap: if `0 ≤ lam, gam, eta`, `c₀ < m / √p`,
`n = m + 1 ≥ 12`, and `p` is large enough that the `O(1 / √p)` shift is at most `Δ / 4`, then
`(3 c / 4 + gam + 2 eta c) μ₀ + lam c - h ≥ Δ / 4`. -/
private lemma forcing_mean_lower_of_large_p
    {lam gam eta h c₀ Δ : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (heta : 0 ≤ eta)
    (hc₀ : 0 < c₀)
    (hgap₀ : Δ / 2 ≤ (3 / 4 + 2 * eta) * c₀ ^ 2 + (lam + gam) * c₀ - h)
    {p m : ℕ} (hp_pos : (0 : ℝ) < (p : ℝ)) (hm_gt : c₀ < (m : ℝ) / Real.sqrt (p : ℝ))
    (hm_le : (m : ℝ) ≤ Real.sqrt (p : ℝ)) (hn12 : (12 : ℝ) ≤ (m : ℝ) + 1)
    (herr : ((3 / 4 + 2 * eta) * 2 + lam + gam) * (3 / Real.sqrt (p : ℝ)) +
        (3 / 4 + gam + 2 * eta) * (12 / (c₀ ^ 2 * Real.sqrt (p : ℝ))) ≤ Δ / 4) :
    let n : ℝ := (m : ℝ) + 1
    let c : ℝ := (n - 4) / Real.sqrt (p : ℝ)
    let μ₀ : ℝ := c - (6 * n - 8) * Real.sqrt (p : ℝ) / ((n - 1) * (n - 2) * (n - 3))
    Δ / 4 ≤ (3 * c / 4 + gam + 2 * eta * c) * μ₀ + lam * c - h := by
  intro n c μ₀
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hc_le1 : c ≤ 1 := by
    dsimp only [c, n]; rw [div_le_one hsqrt_pos]; linarith
  have hc_ge : c₀ - 3 / Real.sqrt (p : ℝ) ≤ c := by
    have h1 : c = (m : ℝ) / Real.sqrt (p : ℝ) - 3 / Real.sqrt (p : ℝ) := by
      dsimp only [c, n]; ring
    linarith
  have hc_nn : 0 ≤ c := by
    dsimp only [c, n]; exact div_nonneg (by linarith) hsqrt_pos.le
  have hcn_ge : c₀ * Real.sqrt (p : ℝ) ≤ n := by
    have h1 := (lt_div_iff₀ hsqrt_pos).mp hm_gt
    dsimp only [n]; linarith
  have hden_pos : 0 < (n - 1) * (n - 2) * (n - 3) := by
    have : 0 < n - 1 := by linarith
    have : 0 < n - 2 := by linarith
    have : 0 < n - 3 := by linarith
    positivity
  have hshift_le : (6 * n - 8) * Real.sqrt (p : ℝ) / ((n - 1) * (n - 2) * (n - 3)) ≤
      12 / (c₀ ^ 2 * Real.sqrt (p : ℝ)) := by
    have hden_ge : n ^ 3 / 2 ≤ (n - 1) * (n - 2) * (n - 3) := by
      have h1 : (n - 1) * (n - 2) * (n - 3) - n ^ 3 / 2 =
          (n ^ 2 * (n - 12) + 22 * n - 12) / 2 := by ring
      have h2 : 0 ≤ n ^ 2 * (n - 12) := mul_nonneg (sq_nonneg n) (by linarith)
      linarith
    have hnum_le : (6 * n - 8) * Real.sqrt (p : ℝ) ≤ 6 * n * Real.sqrt (p : ℝ) := by nlinarith
    have hstep1 : (6 * n - 8) * Real.sqrt (p : ℝ) / ((n - 1) * (n - 2) * (n - 3)) ≤
        (6 * n * Real.sqrt (p : ℝ)) / (n ^ 3 / 2) :=
      div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    have hstep2 : (6 * n * Real.sqrt (p : ℝ)) / (n ^ 3 / 2) = 12 * Real.sqrt (p : ℝ) / n ^ 2 := by
      have hn_ne : n ≠ 0 := by linarith
      field_simp [hn_ne]; ring
    have hn2_ge : c₀ ^ 2 * (p : ℝ) ≤ n ^ 2 := by
      calc c₀ ^ 2 * (p : ℝ) = (c₀ * Real.sqrt (p : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hp_pos.le]
        _ ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hcn_ge 2
    have hstep3 : 12 * Real.sqrt (p : ℝ) / n ^ 2 ≤ 12 / (c₀ ^ 2 * Real.sqrt (p : ℝ)) := by
      have h1 : 12 / (c₀ ^ 2 * Real.sqrt (p : ℝ)) =
          12 * Real.sqrt (p : ℝ) / (c₀ ^ 2 * (p : ℝ)) := by
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
        field_simp [hsqrt_pos.ne', hc₀.ne', hp_pos.ne']
        nlinarith [hsq]
      rw [h1]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hn2_ge
    exact hstep1.trans (hstep2.le.trans hstep3)
  have hcoef_le : 3 * c / 4 + gam + 2 * eta * c ≤ 3 / 4 + gam + 2 * eta := by nlinarith
  have hmu_term : (3 * c / 4 + gam + 2 * eta * c) * c -
        (3 / 4 + gam + 2 * eta) * (12 / (c₀ ^ 2 * Real.sqrt (p : ℝ))) ≤
      (3 * c / 4 + gam + 2 * eta * c) * μ₀ := by
    have h1 : (3 * c / 4 + gam + 2 * eta * c) *
        ((6 * n - 8) * Real.sqrt (p : ℝ) / ((n - 1) * (n - 2) * (n - 3))) ≤
        (3 / 4 + gam + 2 * eta) * (12 / (c₀ ^ 2 * Real.sqrt (p : ℝ))) :=
      mul_le_mul hcoef_le hshift_le (div_nonneg (by nlinarith) hden_pos.le) (by positivity)
    dsimp only [μ₀]; linarith
  have hc0_le1 : c₀ ≤ 1 := by
    have h1 : (m : ℝ) / Real.sqrt (p : ℝ) ≤ 1 := (div_le_one hsqrt_pos).mpr hm_le
    linarith
  have hquad_diff : ((3 / 4 + 2 * eta) * c₀ ^ 2 + (lam + gam) * c₀) -
        ((3 / 4 + 2 * eta) * c ^ 2 + (lam + gam) * c) ≤
      ((3 / 4 + 2 * eta) * 2 + lam + gam) * (3 / Real.sqrt (p : ℝ)) := by
    by_cases hcc0 : c₀ ≤ c
    · have hpos1 : 0 ≤ 3 / 4 + 2 * eta := by positivity
      have h1 : (3 / 4 + 2 * eta) * c₀ ^ 2 ≤ (3 / 4 + 2 * eta) * c ^ 2 := by
        have hsq : c₀ ^ 2 ≤ c ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left hsq hpos1
      have h2 : (lam + gam) * c₀ ≤ (lam + gam) * c := by nlinarith
      have h3 : 0 ≤ ((3 / 4 + 2 * eta) * 2 + lam + gam) * (3 / Real.sqrt (p : ℝ)) := by positivity
      linarith
    · push Not at hcc0
      have hdiff_eq : ((3 / 4 + 2 * eta) * c₀ ^ 2 + (lam + gam) * c₀) -
            ((3 / 4 + 2 * eta) * c ^ 2 + (lam + gam) * c) =
          (c₀ - c) * ((3 / 4 + 2 * eta) * (c₀ + c) + (lam + gam)) := by ring
      rw [hdiff_eq]
      have hfac1 : c₀ - c ≤ 3 / Real.sqrt (p : ℝ) := by linarith
      have hfac2 : (3 / 4 + 2 * eta) * (c₀ + c) + (lam + gam) ≤
          (3 / 4 + 2 * eta) * 2 + lam + gam := by nlinarith
      calc (c₀ - c) * ((3 / 4 + 2 * eta) * (c₀ + c) + (lam + gam))
          ≤ (3 / Real.sqrt (p : ℝ)) * ((3 / 4 + 2 * eta) * 2 + lam + gam) :=
            mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
        _ = ((3 / 4 + 2 * eta) * 2 + lam + gam) * (3 / Real.sqrt (p : ℝ)) := by ring
  have hrew : (3 * c / 4 + gam + 2 * eta * c) * c + lam * c =
      (3 / 4 + 2 * eta) * c ^ 2 + (lam + gam) * c := by ring
  linarith

/-- Extract a maximum Paley clique `A` of size `m = cliqueNum (paleyGraph (ZMod p) _)` together
with `S = {∞} ∪ A` of size `m + 1`. -/
private lemma exists_max_paleyClique {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    let hq4 : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
    ∃ A : Finset (ZMod p),
      (paleyGraph (ZMod p) hq4).IsClique (A : Set (ZMod p)) ∧
      A.card = (paleyGraph (ZMod p) hq4).cliqueNum ∧
      (insert none (A.image some)).card = (paleyGraph (ZMod p) hq4).cliqueNum + 1 := by
  intro hq4
  obtain ⟨A, hA⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := paleyGraph (ZMod p) hq4)
  refine ⟨A, hA.isClique, hA.card_eq, ?_⟩
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective (ZMod p)), hA.card_eq]

/-- Algebraic lower bound converting `forcing_eigenvalue_count_ge` into a constant lower bound on
`log p * (forcingCount / |D|)`. -/
private lemma forcing_log_frac_ge {p n N_loc : ℕ} {c₀ Δ M h Cr gval fc : ℝ}
    (hp25 : 25 ≤ p) (hc₀ : 0 < c₀) (hΔ : 0 < Δ) (hM : 0 < M) (hCr : 0 < Cr)
    (hN : 0 < N_loc) (hn1 : 1 ≤ n)
    (hn_ge : c₀ * Real.sqrt (p : ℝ) ≤ (n : ℝ)) (hn_le : (n : ℝ) ≤ 2 * Real.sqrt (p : ℝ))
    (hgap : Δ / 48 ≤ gval)
    (hfc : (N_loc : ℝ) * max 0 gval ^ 2 /
      ((M + |h|) ^ 2 * (36 * Cr * ((p : ℝ) / (n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)))) ≤ fc) :
    (Δ / 48) ^ 2 / ((M + |h|) ^ 2 * (72 * Cr / c₀ ^ 2)) ≤
      Real.log (p : ℝ) * (fc / (N_loc : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hN_pos_r : (0 : ℝ) < (N_loc : ℝ) := by exact_mod_cast hN
  have hp_ge5 : (5 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [show (5 : ℝ) = Real.sqrt 25 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hp25)
  have hlog_ge1 : 1 ≤ Real.log (p : ℝ) := by
    have h3 : Real.exp 1 ≤ (p : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9])
      (by exact_mod_cast hp25 : (25 : ℝ) ≤ (p : ℝ))
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hlog_n_le : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (p : ℝ) := by
    have hnp : (n : ℝ) ≤ (p : ℝ) := by
      have : 2 * Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
        nlinarith [hp_ge5]
      linarith
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hnp
    linarith
  have hp_div_n2 : (p : ℝ) / (n : ℝ) ^ 2 ≤ 1 / c₀ ^ 2 := by
    have hsq : c₀ ^ 2 * (p : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc c₀ ^ 2 * (p : ℝ) = (c₀ * Real.sqrt (p : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hp_pos.le]
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn_ge 2
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hden_le : (M + |h|) ^ 2 * (36 * Cr * ((p : ℝ) / (n : ℝ) ^ 2) * (1 + Real.log (n : ℝ))) ≤
      (M + |h|) ^ 2 * (72 * Cr / c₀ ^ 2) * Real.log (p : ℝ) := by
    have h1 : 36 * Cr * ((p : ℝ) / (n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)) ≤
        36 * Cr * (1 / c₀ ^ 2) * (2 * Real.log (p : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp_div_n2 (by positivity)) hlog_n_le
        (by linarith) (by positivity)
    have h2 : 36 * Cr * (1 / c₀ ^ 2) * (2 * Real.log (p : ℝ)) =
        (72 * Cr / c₀ ^ 2) * Real.log (p : ℝ) := by ring
    have h3 := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (sq_nonneg (M + |h|))
    linarith
  have hden_pos : 0 < (M + |h|) ^ 2 * (36 * Cr * ((p : ℝ) / (n : ℝ) ^ 2) *
      (1 + Real.log (n : ℝ))) := by
    have hMh : 0 < M + |h| := by linarith [abs_nonneg h]
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hfc_div : max 0 gval ^ 2 /
      ((M + |h|) ^ 2 * (36 * Cr * ((p : ℝ) / (n : ℝ) ^ 2) * (1 + Real.log (n : ℝ)))) ≤
      fc / (N_loc : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hN_pos_r]
    linarith [(div_le_iff₀ hden_pos).mp hfc]
  have hnum_ge : (Δ / 48) ^ 2 ≤ max 0 gval ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hgap.trans (le_max_right 0 gval)) 2
  have hfrac_ge : (Δ / 48) ^ 2 / ((M + |h|) ^ 2 * (72 * Cr / c₀ ^ 2) * Real.log (p : ℝ)) ≤
      fc / (N_loc : ℝ) :=
    (div_le_div₀ (by positivity) hnum_ge hden_pos hden_le).trans hfc_div
  have hmul := mul_le_mul_of_nonneg_left hfrac_ge (by linarith : 0 ≤ Real.log (p : ℝ))
  have heq : Real.log (p : ℝ) *
      ((Δ / 48) ^ 2 / ((M + |h|) ^ 2 * (72 * Cr / c₀ ^ 2) * Real.log (p : ℝ))) =
      (Δ / 48) ^ 2 / ((M + |h|) ^ 2 * (72 * Cr / c₀ ^ 2)) := by
    have hlog_ne : Real.log (p : ℝ) ≠ 0 := by linarith
    field_simp [hlog_ne]
  linarith

end Helpers

section AsymptoticBounds

/-- Master asymptotic forcing contradiction (`prop:force` + `prop:transfer` + sealed `thm:rich`),
restricted to `0 ≤ lam` (whereas `prop:force` holds for arbitrary real `lam`; every Table 1
specialization satisfies `0 ≤ lam`, which guarantees monotonicity of the forcing polynomial in
the clique ratio): if `0 ≤ lam, gam, eta`, `0 < c₀`, `z < (3/4 + 2 η) c₀² + (λ + γ) c₀`,
`forcingY` has a uniform operator norm bound, the five nonidentity mixed forms vanish on cliques
of size `≥ c₀ √p`, and the sign-space eigenvalue fraction above any `h > z` is `o(1 / log p)`,
then `paleyCliqueConst ≤ c₀`. -/
theorem paleyCliqueConst_le_of_forcing_threshold
    {b lam gam eta z c₀ : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (heta : 0 ≤ eta) (hc₀ : 0 < c₀)
    (hmargin : z < (3 / 4 + 2 * eta) * c₀ ^ 2 + (lam + gam) * c₀)
    (hnorm : ForcingNormBound b lam gam eta)
    (hmix : MixedFormVanishes b lam gam eta z c₀)
    (hedge : SignSpaceEdgeAt b lam gam eta z) :
    paleyCliqueConst ≤ ((c₀ : ℝ) : EReal) := by
  by_cases hc₀1 : 1 ≤ c₀
  · refine Basic.paleyCliqueConst_le_of_eventually c₀ ⟨5, fun p hp hp4 _ => ?_⟩
    have hle := Basic.paleyGraph_cliqueNum_le_sqrt (K := ZMod p) (by simpa [ZMod.card] using hp4)
    have hp_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.out.pos)
    exact ((div_le_one hp_pos).mpr (by simpa [ZMod.card] using hle)).trans hc₀1
  push Not at hc₀1
  rcases Paley.rich_projectivities with ⟨Cr, hCr_pos, hCr⟩
  rcases hnorm with ⟨M, hM_pos, hM⟩
  set Δ : ℝ := (3 / 4 + 2 * eta) * c₀ ^ 2 + (lam + gam) * c₀ - z
  have hΔ_pos : 0 < Δ := sub_pos.mpr hmargin
  set h : ℝ := z + min (Δ / 2) 1
  have hzh : z < h := by
    have : 0 < min (Δ / 2) 1 := lt_min (by positivity) (by norm_num)
    dsimp only [h]; linarith
  have hh_abs : |h| ≤ |z| + 1 := by
    have h1 : 0 ≤ min (Δ / 2) 1 := le_min (by positivity) (by norm_num)
    have h2 : min (Δ / 2) 1 ≤ 1 := min_le_right _ _
    dsimp only [h]
    calc |z + min (Δ / 2) 1| ≤ |z| + |min (Δ / 2) 1| := abs_add_le _ _
      _ = |z| + min (Δ / 2) 1 := by rw [abs_of_nonneg h1]
      _ ≤ |z| + 1 := by linarith
  have hgap₀ : Δ / 2 ≤ (3 / 4 + 2 * eta) * c₀ ^ 2 + (lam + gam) * c₀ - h := by
    have : min (Δ / 2) 1 ≤ Δ / 2 := min_le_left _ _
    have hΔ_def : Δ = (3 / 4 + 2 * eta) * c₀ ^ 2 + (lam + gam) * c₀ - z := rfl
    dsimp only [h]; linarith
  obtain ⟨N_mix, hN_mix⟩ := hmix (Δ / 40) (by positivity)
  set δ_low : ℝ := (Δ / 48) ^ 2 / ((M + |h|) ^ 2 * (72 * Cr / c₀ ^ 2))
  have hδ_pos : 0 < δ_low := by
    have hMh : 0 < M + |h| := by linarith [abs_nonneg h]
    positivity
  obtain ⟨N_edge, hN_edge⟩ := hedge h hzh (δ_low / 2) (by positivity)
  let K_err : ℝ := ((3 / 4 + 2 * eta) * 2 + lam + gam) * 3 +
    (3 / 4 + gam + 2 * eta) * (12 / c₀ ^ 2)
  let N_alg : ℕ := max 25 (max (Nat.ceil ((12 / c₀) ^ 2) + 1)
    (Nat.ceil ((4 * K_err / Δ) ^ 2) + 1))
  let N₀ : ℕ := max N_alg (max N_mix N_edge)
  refine Basic.paleyCliqueConst_le_of_eventually c₀ ⟨N₀, fun p hp hp4 hN => ?_⟩
  classical
  have hfinPGL : Finite (PGL(Fin 2, ZMod p)) :=
    Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
  let _ : Fintype (PGL(Fin 2, ZMod p)) := Fintype.ofFinite _
  have hq4 : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hp25 : 25 ≤ p := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  by_contra hgt; push Not at hgt
  obtain ⟨A, hA, hA_card, hS_card⟩ := exists_max_paleyClique hp4
  let S : Finset (Option (ZMod p)) := insert none (A.image some)
  set m : ℕ := (paleyGraph (ZMod p) hq4).cliqueNum
  have hm_le : (m : ℝ) ≤ Real.sqrt (p : ℝ) := by
    simpa [ZMod.card] using Basic.paleyGraph_cliqueNum_le_sqrt (K := ZMod p) hq4
  have hA_ge : c₀ * Real.sqrt (p : ℝ) ≤ (A.card : ℝ) := by
    rw [hA_card]; exact ((lt_div_iff₀ hsqrt_pos).mp hgt).le
  have hS_le : (S.card : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p))
    have : (S.card : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hS_card
    linarith
  have hn12 : (12 : ℝ) ≤ (m : ℝ) + 1 := by
    have hceil : (12 / c₀) ^ 2 ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by
        have h1 : Nat.ceil ((12 / c₀) ^ 2) + 1 ≤ p :=
          (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
        exact_mod_cast (by omega : Nat.ceil ((12 / c₀) ^ 2) ≤ p))
    have hsq : 12 / c₀ ≤ Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 12 / c₀)]
      exact Real.sqrt_le_sqrt hceil
    have h12 : 12 ≤ c₀ * Real.sqrt (p : ℝ) := by linarith [(div_le_iff₀ hc₀).mp hsq]
    have hm_ge := ((lt_div_iff₀ hsqrt_pos).mp hgt).le
    linarith
  have hS_ge6 : 6 ≤ S.card := by
    have : (12 : ℝ) ≤ (S.card : ℝ) := by
      have : (S.card : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hS_card
      linarith
    exact_mod_cast (by linarith : (6 : ℝ) ≤ (S.card : ℝ))
  have hD_pos : 0 < (Spectral.localSet (ZMod p)).card := by
    have h4 := Spectral.four_mul_card_localSet (K := ZMod p) hq4
    simp only [ZMod.card] at h4
    omega
  have herr : ((3 / 4 + 2 * eta) * 2 + lam + gam) * (3 / Real.sqrt (p : ℝ)) +
      (3 / 4 + gam + 2 * eta) * (12 / (c₀ ^ 2 * Real.sqrt (p : ℝ))) ≤ Δ / 4 := by
    have hceil : (4 * K_err / Δ) ^ 2 ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by
        have h1 : Nat.ceil ((4 * K_err / Δ) ^ 2) + 1 ≤ p :=
          (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
        exact_mod_cast (by omega : Nat.ceil ((4 * K_err / Δ) ^ 2) ≤ p))
    have hsq : 4 * K_err / Δ ≤ Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * K_err / Δ)]
      exact Real.sqrt_le_sqrt hceil
    have hrew : ((3 / 4 + 2 * eta) * 2 + lam + gam) * (3 / Real.sqrt (p : ℝ)) +
        (3 / 4 + gam + 2 * eta) * (12 / (c₀ ^ 2 * Real.sqrt (p : ℝ))) =
        K_err / Real.sqrt (p : ℝ) := by
      dsimp only [K_err]; ring
    rw [hrew, div_le_iff₀ hsqrt_pos]
    have h1 := (div_le_iff₀ hΔ_pos).mp hsq
    linarith
  have hmean := forcing_mean_lower_of_large_p hlam hgam heta hc₀ hgap₀ hp_pos hgt hm_le hn12 herr
  have hrich_opt : ∀ k : ℕ, 3 ≤ k → k ≤ S.card →
      ((Finset.univ.filter fun g : PGL(Fin 2, ZMod p) =>
        k ≤ (S ∩ S.image (Spectral.pgl2Act g)).card).card : ℝ) ≤
        Cr * (S.card : ℝ) ^ 6 / (k : ℝ) ^ 5 :=
    fun k hk3 hkn => rich_option_of_sealed hCr (by omega) hS_le hk3 hkn
  have hmix_p := hN_mix p ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) hp4 A hA hA_ge
    h hh_abs
  have hfc := forcing_eigenvalue_count_ge hq4 hA hS_ge6 hD_pos hCr_pos.le hrich_opt
    b lam gam eta h hgam heta (hM p hp4) hmix_p
  simp only [ZMod.card] at hfc
  have hgap_ge : Δ / 48 ≤
      (((3 * (((S.card : ℝ) - 4) / Real.sqrt (p : ℝ)) / 4 + gam +
        2 * eta * (((S.card : ℝ) - 4) / Real.sqrt (p : ℝ))) *
        ((((S.card : ℝ) - 4) / Real.sqrt (p : ℝ)) -
          (6 * (S.card : ℝ) - 8) * Real.sqrt (p : ℝ) /
            (((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) * ((S.card : ℝ) - 3))) +
        lam * (((S.card : ℝ) - 4) / Real.sqrt (p : ℝ)) - h - 5 * (Δ / 40)) / 6) := by
    have hS_eq : (S.card : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hS_card
    rw [hS_eq]; linarith [hmean]
  have hS_ge_c : c₀ * Real.sqrt (p : ℝ) ≤ (S.card : ℝ) := by
    have : (S.card : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hS_card
    have hm_ge := ((lt_div_iff₀ hsqrt_pos).mp hgt).le
    linarith
  have hlow_frac : δ_low ≤ Real.log (p : ℝ) *
      ((forcingCount (forcingY_isSymm hq4 b lam gam eta) signProj_isSymm h : ℝ) /
        ((Spectral.localSet (ZMod p)).card : ℝ)) :=
    forcing_log_frac_ge hp25 hc₀ hΔ_pos hM_pos hCr_pos hD_pos (by omega) hS_ge_c hS_le hgap_ge hfc
  have hup := hN_edge p ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) hp4
  linarith

/-- Strict asymptotic forcing bound (`paleyCliqueConst < c₀`, restricted to `0 ≤ lam`): if
`z < (3/4 + 2 η) c₀² + (λ + γ) c₀` strictly, backing off `c₀` by an explicit margin `τ > 0` yields
`paleyCliqueConst < c₀`. -/
theorem paleyCliqueConst_lt_of_forcing_threshold
    {b lam gam eta z c₀ : ℝ} (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (heta : 0 ≤ eta) (hc₀ : 0 < c₀)
    (hmargin : z < (3 / 4 + 2 * eta) * c₀ ^ 2 + (lam + gam) * c₀)
    (hnorm : ForcingNormBound b lam gam eta)
    (hmix : MixedFormVanishes b lam gam eta z (c₀ / 2))
    (hedge : SignSpaceEdgeAt b lam gam eta z) :
    paleyCliqueConst < ((c₀ : ℝ) : EReal) := by
  set Δ : ℝ := (3 / 4 + 2 * eta) * c₀ ^ 2 + (lam + gam) * c₀ - z
  have hΔ : 0 < Δ := sub_pos.mpr hmargin
  let L : ℝ := 2 * (3 / 4 + 2 * eta) * c₀ + (lam + gam) + 1
  have hL : 0 < L := by positivity
  let τ : ℝ := min (c₀ / 2) (Δ / (2 * L))
  have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
  let c₁ : ℝ := c₀ - τ
  have hc₁_ge : c₀ / 2 ≤ c₁ := by
    have : τ ≤ c₀ / 2 := min_le_left _ _
    dsimp only [c₁]; linarith
  have hc₁_pos : 0 < c₁ := by linarith
  have hc₁_lt : c₁ < c₀ := by dsimp only [c₁]; linarith
  have hmargin₁ : z < (3 / 4 + 2 * eta) * c₁ ^ 2 + (lam + gam) * c₁ := by
    have hdiff : ((3 / 4 + 2 * eta) * c₀ ^ 2 + (lam + gam) * c₀) -
        ((3 / 4 + 2 * eta) * c₁ ^ 2 + (lam + gam) * c₁) =
        τ * ((3 / 4 + 2 * eta) * (c₀ + c₁) + (lam + gam)) := by
      dsimp only [c₁]; ring
    have hfac : (3 / 4 + 2 * eta) * (c₀ + c₁) + (lam + gam) ≤ L := by
      dsimp only [L]; nlinarith
    have hτL : τ * L ≤ Δ / 2 := by
      have hle : τ ≤ Δ / (2 * L) := min_le_right _ _
      have := mul_le_mul_of_nonneg_right hle hL.le
      refine this.trans_eq ?_
      field_simp [hL.ne']
    have hbound : τ * ((3 / 4 + 2 * eta) * (c₀ + c₁) + (lam + gam)) ≤ Δ / 2 :=
      (mul_le_mul_of_nonneg_left hfac hτ_pos.le).trans hτL
    dsimp only [Δ] at hbound; linarith
  have hmix₁ : MixedFormVanishes b lam gam eta z c₁ := fun ε hε => by
    obtain ⟨N, hN⟩ := hmix ε hε
    refine ⟨N, fun p hp hNp hp4 A hA hcard => hN p hNp hp4 A hA ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right hc₁_ge (Real.sqrt_nonneg _)) hcard
  have hle := paleyCliqueConst_le_of_forcing_threshold hlam hgam heta hc₁_pos hmargin₁ hnorm hmix₁
    hedge
  exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hc₁_lt)

/-- Conditional assembly of Theorem 9.3 (`thm:quartet`, Table 1 Row 5):
given `ForcingNormBound`, `MixedFormVanishes`, and `SignSpaceEdgeAt` at `b = 3541 / 6250`,
`λ = γ = η = 0`, and `z = 0.35330`, `paleyCliqueConst ≤ √(4 * 0.35330 / 3) < 0.68634297`. -/
theorem cliqueBound_c68634297_quartet_of_edge
    (hnorm : ForcingNormBound (qParamB : ℝ) 0 0 0)
    (hmix : MixedFormVanishes (qParamB : ℝ) 0 0 0 (35330 / 100000 : ℝ)
      (Real.sqrt (4 * (35330 / 100000 : ℝ) / 3)))
    (hedge : SignSpaceEdgeAt (qParamB : ℝ) 0 0 0 (35330 / 100000 : ℝ)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  refine ⟨?_, quartet_const_lt⟩
  set cStar : ℝ := Real.sqrt (4 * (35330 / 100000 : ℝ) / 3)
  have hcStar_pos : 0 < cStar := Real.sqrt_pos.mpr (by norm_num)
  have hcStar_sq : cStar ^ 2 = 4 * (35330 / 100000 : ℝ) / 3 := Real.sq_sqrt (by norm_num)
  by_contra hlt; push Not at hlt
  rcases EReal.exists_between_coe_real hlt with ⟨r, hr1, hr2⟩
  have hr_gt : cStar < r := EReal.coe_lt_coe_iff.mp hr1
  have hr_pos : 0 < r := lt_trans hcStar_pos hr_gt
  have hmargin : (35330 / 100000 : ℝ) < (3 / 4 + 2 * 0) * r ^ 2 + (0 + 0) * r := by
    have hsq : cStar ^ 2 < r ^ 2 := by nlinarith
    rw [hcStar_sq] at hsq
    linarith
  have hmix_r : MixedFormVanishes (qParamB : ℝ) 0 0 0 (35330 / 100000 : ℝ) r := fun ε hε => by
    obtain ⟨N, hN⟩ := hmix ε hε
    refine ⟨N, fun p hp hNp hp4 A hA hcard => hN p hNp hp4 A hA ?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right hr_gt.le (Real.sqrt_nonneg _)) hcard
  have hle := paleyCliqueConst_le_of_forcing_threshold le_rfl le_rfl le_rfl hr_pos hmargin hnorm
    hmix_r hedge
  exact not_lt_of_ge hle hr2

/-- Conditional assembly of Theorem 10.3 (`thm:linear`, Table 1 Row 6):
`paleyCliqueConst < 0.68030`. -/
theorem cliqueBound_c68030_linear_of_edge
    (hnorm : ForcingNormBound (572792982099 / 1000000000000 : ℝ)
      (7389505918 / 1000000000000 : ℝ) 0 0)
    (hmix : MixedFormVanishes (572792982099 / 1000000000000 : ℝ)
      (7389505918 / 1000000000000 : ℝ) 0 0 (35211 / 100000 : ℝ) ((68030 / 100000 : ℝ) / 2))
    (hedge : SignSpaceEdgeAt (572792982099 / 1000000000000 : ℝ)
      (7389505918 / 1000000000000 : ℝ) 0 0 (35211 / 100000 : ℝ)) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) := by
  have hm := Tree.linear_forcing_margin_gt
  refine paleyCliqueConst_lt_of_forcing_threshold (by norm_num) le_rfl le_rfl (by norm_num) ?_
    hnorm hmix hedge
  dsimp only at hm; linarith

/-- Conditional assembly of Theorem 11.4 (`thm:dilation`, Table 1 Row 7):
`paleyCliqueConst < 0.66605`. -/
theorem cliqueBound_c66605_dilation_of_edge
    (hnorm : ForcingNormBound (608788268242 / 1000000000000 : ℝ)
      (18185 / 1000000000000 : ℝ)
      ((13878429826 / 1000000000000 : ℝ) / (1497 / 1000 : ℝ))
      ((92075206593 / 1000000000000 : ℝ) / (1497 / 1000 : ℝ)))
    (hmix : MixedFormVanishes (608788268242 / 1000000000000 : ℝ)
      (18185 / 1000000000000 : ℝ)
      ((13878429826 / 1000000000000 : ℝ) / (1497 / 1000 : ℝ))
      ((92075206593 / 1000000000000 : ℝ) / (1497 / 1000 : ℝ))
      (393460531394 / 1000000000000 : ℝ) ((66605 / 100000 : ℝ) / 2))
    (hedge : SignSpaceEdgeAt (608788268242 / 1000000000000 : ℝ)
      (18185 / 1000000000000 : ℝ)
      ((13878429826 / 1000000000000 : ℝ) / (1497 / 1000 : ℝ))
      ((92075206593 / 1000000000000 : ℝ) / (1497 / 1000 : ℝ))
      (393460531394 / 1000000000000 : ℝ)) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) := by
  have hm := Tree.dilation_forcing_margin_gt
  refine paleyCliqueConst_lt_of_forcing_threshold (by norm_num) (by positivity) (by positivity)
    (by norm_num) ?_ hnorm hmix hedge
  dsimp only at hm; linarith

/-- Conditional assembly of Theorem 13.2 (`thm:semi`, Table 1 Row 10):
`paleyCliqueConst < 0.64180`. -/
theorem cliqueBound_c64180_semicircle_of_edge
    (hnorm : ForcingNormBound (608788268242 / 1000000000000 : ℝ)
      (18185 / 1000000000000 : ℝ) (13878429826 / 1000000000000 : ℝ)
      (92075206593 / 1000000000000 : ℝ))
    (hmix : MixedFormVanishes (608788268242 / 1000000000000 : ℝ)
      (18185 / 1000000000000 : ℝ) (13878429826 / 1000000000000 : ℝ)
      (92075206593 / 1000000000000 : ℝ) (393460531394 / 1000000000000 : ℝ)
      ((64180 / 100000 : ℝ) / 2))
    (hedge : SignSpaceEdgeAt (608788268242 / 1000000000000 : ℝ)
      (18185 / 1000000000000 : ℝ) (13878429826 / 1000000000000 : ℝ)
      (92075206593 / 1000000000000 : ℝ) (393460531394 / 1000000000000 : ℝ)) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) := by
  have hm := Tree.semicircle_forcing_margin_gt
  refine paleyCliqueConst_lt_of_forcing_threshold (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ hnorm hmix hedge
  dsimp only at hm; linarith

end AsymptoticBounds

end Paley.Quartet

end
