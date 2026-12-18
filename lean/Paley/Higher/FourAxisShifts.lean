/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisMoments
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
The trace bound for powers of a shifted positive operator follows from the Rayleigh quotient.
As in the two-axis comparison, the puncture leaves the zeroth moment equal to one.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open Finset

noncomputable section

open Rows7To12FromOpenWordCascadePush (sample cubic detMean)

/-- A bound purely on the scalar trace of the formal polynomial.
Only the asymptotic growth of its powers is needed. -/
def ModelBound (L : Combo) (e : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, moment L k ≤ e ^ k

theorem moment_zero (L : Combo) :
    moment L 0 = 1 := by
  have h (g : List DetLetter) := modelTrace_det g
  have a := h []
  have b := h [.mask true false]
  have c := h [.mask false true]
  have d := h [.mask true true]
  simp only [List.map_nil, List.map_cons] at a b c d
  rw [show detMean [] = 1 from ite_eq_left ⟨rfl, rfl, rfl⟩] at a
  rw [show detMean [.mask true false] = 0 from ite_eq_right (by decide +kernel)] at b
  rw [show detMean [.mask false true] = 0 from ite_eq_right (by decide +kernel)] at c
  rw [show detMean [.mask true true] = 0 from ite_eq_right (by decide +kernel)] at d
  norm_num [moment, power, promote, embed, inject, dPlusCombo, evalLin, a, b, c, d]
private theorem sample_tendsto
    {A : Family} {L : Combo} (h : Realizes A L) (k : ℕ) (hk : k ≠ 0) :
    Tendsto (sample A k) atTop (𝓝 (moment L k)) := by
  obtain ⟨D, -, hd⟩ := moment_comparison h
  have ht := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp primeModFourSeq_tendsto_atTop)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := D ^ k)).div_atTop ht)
  filter_upwards [primeModFourSeq_tendsto_atTop.eventually (eventually_ge_atTop 40)]
    with n hn
  let : Fact (primeModFourSeq n).val.Prime := ⟨(primeModFourSeq n).property.1⟩
  rw [Real.norm_eq_abs]
  exact hd _ hn (primeModFourSeq n).property.2 k hk

/-- Bound the Rayleigh quotient only on powers of the shifted operator. -/
def FormBound (L : Combo) (e : ℝ) : Prop :=
  ∀ n : ℕ, moment L (2 * n + 1) ≤ e * moment L (2 * n)

theorem modelBound_of_form
    {A : Family} {L : Combo} (h : Realizes A L)
    (ha : ∀ p [Fact p.Prime], p % 4 = 1 → (A p).PosSemidef)
    {e : ℝ} (he : 0 < e) (hf : FormBound L e) : ModelBound L e := by
  have step (k : ℕ) : moment L (k + 1) ≤ e * moment L k := by
    rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, rfl⟩
    · rw [hn, ← two_mul]
      exact hf n
    let j := 2 * n + 1
    have ht := sample_tendsto h
    have hc : 2 * e * moment L (j + 1) ≤
        moment L (j + 2) + e ^ 2 * moment L j := by
      refine le_of_tendsto_of_tendsto' ((ht (j + 1) (by omega)).const_mul (2 * e))
        ((ht (j + 2) (by omega)).add ((ht j (by unfold j; omega)).const_mul (e ^ 2))) ?_
      intro i
      let : Fact (primeModFourSeq i).val.Prime := ⟨(primeModFourSeq i).property.1⟩
      exact cubic (ha _ (primeModFourSeq i).property.2) e j
    have hu := hf (n + 1)
    rw [show 2 * (n + 1) = j + 1 by unfold j; omega] at hu
    change moment L (j + 1) ≤ e * moment L j
    apply le_of_mul_le_mul_left _ he
    linarith
  refine Eventually.of_forall fun k => ?_
  induction k with
  | zero => rw [pow_zero, moment_zero]
  | succ k ih =>
    rw [pow_succ']
    exact (step k).trans (mul_le_mul_of_nonneg_left ih he.le)

end

end Paley.Higher.FourAxis
