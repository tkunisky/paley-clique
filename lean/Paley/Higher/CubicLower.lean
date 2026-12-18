/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.CubicCommonMark

import Mathlib.Tactic

/-!
Lower bound for the cubic contrast by completing a square along the clique vector.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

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

include hq in
theorem conf_lower (v : Option K → ℝ) : -(v ⬝ᵥ v) ≤ v ⬝ᵥ U *ᵥ v := by
  have h := (matOpNormLe_projU hq).abs_dotProduct_mulVec_le v v
  have hn : 0 ≤ v ⬝ᵥ v := sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [one_mul, Real.mul_self_sqrt hn] at h
  exact (abs_le.mp h).1

include hq hc in
theorem column_lower (t : ℝ) {a : Option K} (ha : a ∈ S) :
    cliqueCp S ^ 3 + 2 * (cliqueCp S + t) * (residualSign S a ⬝ᵥ extW S) -
      fourthBias S - (1 + cliqueCp S) * t ^ 2 ≤
      meanColumn S a ⬝ᵥ U *ᵥ meanColumn S a := by
  have hs : S.Nonempty := ⟨a, ha⟩
  have hy : U *ᵥ cliqueVec S = extW S + cliqueCp S • cliqueVec S := (sub_add_cancel _ _).symm
  have hv := conf_lower hq (residualSign S a - t • cliqueVec S)
  simp only [meanColumn, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    conf_swap hq (cliqueVec S) (residualSign S a), hy, dotProduct_comm (cliqueVec S)
    (residualSign S a), residual_orthogonal hq hc, residual_norm hq hc ha,
    dotProduct_cliqueVec_self hs, dotProduct_cliqueVec_extW_eq_zero hq hc] at hv ⊢
  linarith only [hv]

include hq hc in
theorem cubic_lower_tangent (hs : S.Nonempty) (t : ℝ) :
    6 * (cliqueCp S ^ 3 + (2 * cliqueCp S - 1 + 2*t) * fourthBias S -
      (1 + cliqueCp S) * t ^ 2) ≤ independentCubic S := by
  rw [independent_reduce hq hs]
  have h := expect_le_expect (s := S) (fun _ ha => column_lower hq hc t ha)
  rw [expect_sub_distrib, expect_sub_distrib, expect_add_distrib, ← mul_expect,
    residual_cross, expect_const hs, expect_const hs, expect_const hs] at h
  linarith only [h]

def cubicFloor (S : Finset (Option K)) : ℝ :=
  6 * (cliqueCp S ^ 3 + (2 * cliqueCp S - 1) * (TwoCopies.scale S * TwoCopies.first S))

include hq hc in
theorem independent_lower (hs : S.Nonempty) :
    cubicFloor S ≤ independentCubic S := by
  rw [cubicFloor, ← bias_exact hq hc hs]
  simpa using cubic_lower_tangent hq hc hs 0

def combinedFloor (seq : PrimeCliqueSeq) (k : ℕ) :=
  have : Fact (seq.p k).Prime := seq.prime k
  energyMean (seq.S k) + row13Theta * cubicFloor (seq.S k)

theorem combined_upper (ho : Rows6To23.OpenWordCancellationStmt) (seq : PrimeCliqueSeq)
    {c : ℝ} (hc : 0 < c) (hp : Tendsto seq.p atTop atTop)
    (hr : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, combinedFloor seq k ≤ ε := by
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  have h := energy_upper ho seq hc hp hr
  have hd := (samplingError_limit.comp
    (tendsto_natCast_atTop_atTop.comp seq.card_tendsto)).const_mul row13Theta
  rw [mul_zero] at hd
  intro ε hε
  filter_upwards [h _ (half_pos hε), hd.eventually (ge_mem_nhds (half_pos hε))] with k hk he
  have hq := card_zmod_mod_four _ (seq.mod_four k)
  have hn : 4 ≤ (seq.S k).card := le_trans (by decide) (seq.card_ge_five k)
  have hl := independent_lower hq (seq.clique k) (card_pos.mp (by omega))
  have hu := (abs_le.mp (sampling_bound hq (seq.clique k) hn)).2
  have ht := row13_params_valid.2.2.1
  simp only [energyAndCubic, testValue, cubic_projective (seq.mod_four k) (seq.clique k) hn] at hk
  simp only [Function.comp_apply] at he
  simp only [combinedFloor]
  linarith only [hk, he, mul_le_mul_of_nonneg_left hl ht, mul_le_mul_of_nonneg_left hu ht]

end

end Paley.Higher.SignedLines
