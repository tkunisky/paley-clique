/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeInteriorRows

import Mathlib.Tactic

/-!
Expansion of the two padded steps by sign pairs
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

open TwoCopiesRowLimitBridge Row12DistinctTripleRepair

local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

open PairCert.Row17 Rows7To12ModelComparisonsPush

open Rows9And11And12OutlierSectorBridge

open WideCert.Row17

open ResidualTree
open Row5FiniteFieldChart

local notation "n" => (S.card : ℝ)

variable {i j k : Option K}
variable (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)

include hq hi hj hk in
theorem pad_expand (v : Option K → ℝ) (z : Option K) :
    4 * pad S (i,j,k) v z =
      (1 + signPair S i j z + signPair S i k z + signPair S j k z) * v z := by
  by_cases hz : z ∈ S
  · norm_num [pad, hz, signPair]
  have ha := ne_of_mem_of_not_mem hi hz |>.symm
  have e := projConfR_sq_eq_one_of_ne hq ha
  have g (u : Option K) (hu : u ∈ S) : C z u = C z i ∨ C z u = -C z i :=
    sq_eq_sq_iff_eq_or_eq_neg.mp
      ((projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hu hz).symm).trans e.symm)
  have hne : -C z i ≠ C z i := by intro h; nlinarith
  simp only [pad, signPair, hz, false_or, inTriple, ha, ne_eq, not_false_eq_true,
    true_and, SignsAgree, ↓reduceIte, projConfR_symm hq _ z]
  rcases g j hj with h|h <;> rcases g k hk with f|f <;>
    norm_num [h, f, hne, ← sq, e]

include hq hc hi hj hk in
theorem once_expand :
    (4 : ℝ) • once S (i,j,k) =
      U *ᵥ cliqueVec S + twoSign S i j + twoSign S i k + twoSign S j k := by
  funext z
  simp only [once, Pi.smul_apply, smul_eq_mul, pad_expand hq hi hj hk,
    twoSign_mul hq hc, Pi.add_apply, Pi.mul_apply]
  ring

include hq hc hi hj hk in
theorem step_expand :
    (4 : ℝ) • (U *ᵥ once S (i,j,k)) =
      cliqueVec S + image S i j + image S i k + image S j k := by
  rw [← Matrix.mulVec_smul, once_expand hq hc hi hj hk, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_add, mulVec_mulVec, projU_mul_self hq, one_mulVec]
  rfl

include hq hc hi hj hk in
theorem step_small (hv : SmallMeans S) {z : Option K} (hz : z ∈ S) :
    |(U *ᵥ once S (i,j,k)) z| ≤ 8 / Real.sqrt n := by
  have hh := congrFun (step_expand hq hc hi hj hk) z
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hh
  have hv₁ : |cliqueVec S z| ≤ 8 / Real.sqrt n := by
    rw [cliqueVec, ite_eq_left hz, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h := abs_add_le (cliqueVec S z) (image S i j z)
  have h' := abs_add_le (cliqueVec S z + image S i j z) (image S i k z)
  have h'' := abs_add_le (cliqueVec S z + image S i j z + image S i k z) (image S j k z)
  rw [← hh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h''
  linarith only [hv₁, h, h', h'', image_small hq hc hv hi hj hz,
    image_small hq hc hv hi hk hz, image_small hq hc hv hj hk hz]

include hq hc ht in
theorem outer_gap (hv : SmallMeans S) :
    let v := twice S T - selectTriple T (U *ᵥ once S T)
    v ⬝ᵥ v ≤ 192 / n := by
  intro v
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr ⟨_, (anchors_mem ht).1.1⟩)
  have h (z : Option K) (hz : z ∉ S \ rest S T) : v z = 0 := by
    have : z ∈ S → inTriple T z := fun hm =>
      rest_inTriple hc ht (by_contradiction fun he => hz (mem_sdiff.mpr ⟨hm, he⟩))
    simp only [v, Pi.sub_apply, twice, selectTriple, pad, or_iff_right_of_imp this, sub_self]
  rw [dotProduct, ← sum_subset (subset_univ (S \ rest S T)) (fun z _ hz => by simp [h z hz])]
  have hb (z : Option K) (hz : z ∈ S \ rest S T) : v z * v z ≤ 64 / n := by
    have hz' := (mem_sdiff.mp hz).1
    obtain ⟨⟨ha,hb,hd⟩,_⟩ := anchors_mem ht
    by_cases g : inTriple T z
    · have hz0 : v z = 0 := by simp [v, twice, selectTriple, pad, g]
      rw [hz0, mul_zero]
      positivity
    have he := step_small hq hc ha hb hd hv hz'
    rw [← sq, ← sq_abs]
    simp only [v, twice, Pi.sub_apply, pad, hz', true_or, ↓reduceIte, selectTriple, g, sub_zero]
    refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans_eq ?_
    rw [div_pow, Real.sq_sqrt hn.le]
    norm_num
  refine (sum_le_card_nsmul _ _ _ hb).trans_eq ?_
  rw [nsmul_eq_mul, card_sdiff_rest ht]
  ring

end

end Paley.Higher.ExchangeTree
