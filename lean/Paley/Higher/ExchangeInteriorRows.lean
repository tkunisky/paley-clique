/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeTriplePadding
public import Paley.Higher.QuarticConditional
import Mathlib.Tactic

/-!
The returned pair column on the clique, including repeated marks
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

def residual (S : Finset (Option K)) (i j : Option K) :=
  U *ᵥ (fun z => C i z * C j z * extW S z)

def image (S : Finset (Option K)) (i j : Option K) :=
  U *ᵥ twoSign S i j

theorem image_split (S : Finset (Option K)) (i j : Option K) :
    image S i j = cliqueCp S • (U *ᵥ cliqueVec S) + residual S i j := by
  rw [image, residual, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
  rfl

theorem mean_expand (S : Finset (Option K)) (i j k : Option K) :
    TwoCopies.mean S i j k = (∑ z ∈ Sᶜ, C z i * C z j * C z k * cliqueSignSum K S z) /
      Real.sqrt (Fintype.card K) / S.card := by
  rw [TwoCopies.mean, expect_eq_sum_div_card]
  simp only [TwoCopies.face, ← sum_div, cliqueSignSum, Finset.mul_sum]
  rw [sum_comm]

include hq hc in
theorem inside_residual (hs : S.Nonempty) (i j k : Option K) :
    Real.sqrt n * residual S i j k = TwoCopies.scale S * TwoCopies.mean S i j k := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  rw [residual, mulVec, dotProduct, ← sum_subset (subset_univ Sᶜ), mean_expand,
    Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  · refine sum_congr rfl fun z hz => ?_
    rw [TwoCopies.residual hz, projU, Matrix.smul_apply, smul_eq_mul, TwoCopies.scale,
      projConfR_symm hq i z, projConfR_symm hq j z, projConfR_symm hq k z]
    field_simp
  · intro z _ hz
    rw [extW_eq_zero_on_clique hq hc (not_not.mp (mt mem_compl.mpr hz)), mul_zero, mul_zero]

include hq hc in
theorem inside_image (i j : Option K) {k : Option K} (hk : k ∈ S) :
    Real.sqrt n * image S i j k =
      cliqueCp S ^ 2 + TwoCopies.scale S * TwoCopies.mean S i j k := by
  have hs : S.Nonempty := ⟨k,hk⟩
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  rw [image_split, Pi.add_apply, Pi.smul_apply, smul_eq_mul, projU_cliqueVec_on_clique hq hc hk,
    cliqueVec, ite_eq_left hk, mul_add, inside_residual hq hc hs]
  congr 1
  field_simp

def SmallMeans (S : Finset (Option K)) :=
  TwoCopies.scale S ≤ 1 ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, |TwoCopies.mean S i j k| ≤ 7

theorem small_means {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    {A : Finset (Option (ZMod l))} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod l) x y = 1)
    (hn : 2 ≤ A.card) (hl : 1 / 2 ≤ TwoCopies.scale A) (hu : TwoCopies.scale A ≤ 1) :
    SmallMeans A :=
  ⟨hu, fun _ hi _ hj _ hk => abs_mean_le_seven hp hn hA hl hu hi hj hk⟩

include hq hc in
theorem image_small (hv : SmallMeans S) {i j k : Option K} (hi : i ∈ S) (hj : j ∈ S)
    (hk : k ∈ S) : |image S i j k| ≤ 8 / Real.sqrt n := by
  have hs : S.Nonempty := ⟨k,hk⟩
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  rw [le_div_iff₀' (by positivity), ← abs_of_pos (Real.sqrt_pos.mpr hn), ← abs_mul,
    inside_image hq hc i j hk]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (show 0 ≤ TwoCopies.scale S by unfold TwoCopies.scale; positivity)]
  have hcp : cliqueCp S ^ 2 ≤ 1 := sub_nonneg.mp (by
    rw [← dotProduct_extW_self hq hc hs]; exact Quartet.dotProduct_self_nonneg _)
  exact (add_le_add hcp (mul_le_mul hv.1 (hv.2 i hi j hj k hk)
    (abs_nonneg _) zero_le_one)).trans (by norm_num)

end

end Paley.Higher.ExchangeTree
