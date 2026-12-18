/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisGapState
public import Paley.Higher.FourAxisTransposes
import all Paley.FreeProb.ChartToOpenPathComparison
import Mathlib.Tactic

/-!
Diagonal weights preserve the support of every sampled clique vector.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductTree

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference MellinByConference.Curve.Convolution
open MellinByConference.Curve.Convolution.Vertex
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths
open ChartToOpenPathComparison Row5SineDiagonalization
open Paley.Spectral Paley.Quartet Matrix Finset
open scoped Matrix
open Paley.FreeProb FiveFaceCliqueBridge Row12TwoCopyOperatorBridge CliqueFrameArithmeticBridge
open SignedLines (state state_eq state_unit testValue Marks rot)
open Rows9And11And12OutlierSectorBridge
open Filter Topology
open FourAxis
open SignedLines (centerV centerCombo rep_center state_bound)

noncomputable section

def weightedGap (c : ℝ) : Family := fun p =>
  (centerV (ZMod p) c)ᵀ * combinedGap p * centerV (ZMod p) c

variable {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
variable {S : Finset (Option (ZMod p))}
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod p) x y = 1)

include hp hc in
theorem weighted_state (c : ℝ) :
    state S (weightedGap c p) = lost (ZMod p) *
      state S ((centerV (ZMod p) c)ᵀ * centerV (ZMod p) c) := by
  rw [← smul_eq_mul, ← map_smul, state_eq, state_eq]
  refine Finset.expect_congr rfl fun t ht => ?_
  have hd (x : localSet (ZMod p)) (hx : cliqueChartVec S t x = 0) :
      (centerV (ZMod p) c *ᵥ cliqueChartVec S t) x = 0 := by
    rw [centerV, Matrix.add_mulVec, opV, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, hx, mul_zero, smul_zero, zero_add]
  have he : lost (ZMod p) • ((centerV (ZMod p) c)ᵀ * centerV (ZMod p) c) =
      (centerV (ZMod p) c)ᵀ * (lost (ZMod p) • (1 : ChartMat (ZMod p))) *
        centerV (ZMod p) c := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [he, weightedGap]
  simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ (centerV (ZMod p) c)ᵀ,
    ← Matrix.mulVec_transpose, transpose_transpose]
  simp only [Matrix.mulVec, dotProduct] at hd ⊢
  apply sum_congr rfl
  intro x _
  by_cases hx : cliqueChartVec S t x = 0
  · rw [hd x hx, zero_mul, zero_mul]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : cliqueChartVec S t y = 0
  · rw [hd y hy, mul_zero, mul_zero]
  have hq := card_zmod_mod_four p hp
  have h := or_iff_not_imp_left.mpr (projConfR_eq_one_of_cliqueChartVec hq hc ht hx hy)
  rw [combinedGap_apply hp x y h]

include hp hc in
theorem weighted_bound (hn : 5 ≤ S.card) (c : ℝ) :
    |state S (weightedGap c p)| ≤ 3 / Real.sqrt (p : ℝ) * ((2 + |-c|) * (2 + |-c|)) := by
  have h : matOpNormLe (centerV (ZMod p) c) (2 + |-c|) := by
    simpa only [centerV, mul_one] using
      matOpNormLe_add (matOpNormLe_opV_chart hp)
        (matOpNormLe_smul (matOpNormLe_one (α := localSet (ZMod p))) (-c))
  have hb := matOpNormLe_mul (matOpNormLe_transpose h) h
  have hu := state_unit (card_zmod_mod_four _ hp) hc hn
  have hd := state_bound (matOpNormLe_smul hb (-1)) hu
  rw [map_smul, smul_eq_mul, neg_one_mul, abs_neg, abs_one, one_mul] at hd
  have hl := lost_bound (card_zmod_mod_four _ hp)
  rw [ZMod.card] at hl
  rw [weighted_state hp hc, abs_mul]
  exact mul_le_mul hl (abs_le.mpr ⟨state_bound hb hu, neg_le_neg_iff.mp hd⟩)
    (abs_nonneg _) (by positivity)

theorem weighted_limit (c : ℝ) (seq : PrimeCliqueSeq) (h : Tendsto seq.p atTop atTop) :
    Tendsto (fun k => testValue seq (weightedGap c) k) atTop (𝓝 0) := by
  have hq : Tendsto (fun k => 3 / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp h))
  have ht := hq.mul_const ((2 + |-c|) * (2 + |-c|))
  rw [zero_mul] at ht
  apply squeeze_zero_norm (fun k => ?_) ht
  let : Fact (seq.p k).Prime := seq.prime k
  rw [Real.norm_eq_abs]
  exact weighted_bound (seq.mod_four k) (seq.clique k) (seq.card_ge_five k) c

end

end Paley.Higher.ProductTree
