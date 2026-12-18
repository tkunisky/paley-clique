/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ChebyshevChartTraceBridge

/-!
# Exact maximization of the Chebyshev chart bound

The residual box has a common maximizer for all times and all envelopes.
The empty family maximizes the second-root sum. The resulting comparison remains
an open hypothesis, equivalent to excluding limiting laws on the three intervals.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalExactResidualMaximization

open Filter MeasureTheory
open Paley.Higher.FinalChebyshevChartTraceBridge
open Paley.Spectral Paley.Tree Paley.Higher.Exterior
open Paley.Higher.FinalReducedSourceOpenWordBridge
open Paley.Higher.FinalHigherExteriorCoordsConstruction
open Paley.Higher.FinalCliqueFiniteFieldChartConstruction
open Paley.Higher.FinalFiniteFieldSpectralLimitBridge
open Paley.Higher.FinalStrictCompactnessRepair
open Paley.Higher.FinalOpenPathChartBridge
open Paley.Higher.FinalChartCoreAndRoundingBridge
open Paley.Higher.FinalBoxBoundsAndExteriorReduction
open Paley.Higher.FinalConcreteBoxes Paley.Higher.FinalExteriorDischarge
open Paley.Higher.FinalResidualBridge Paley.Higher.FinalSlotIdentification
open Paley.Higher.FinalCliqueChartBridge Paley.Higher.FinalAssembly
open Paley.Higher.FiniteFieldAnova Paley.Higher.SignedChainBridge
open Paley.FreeProb Paley.FreeProb.FiveFaceCliqueBridge

variable {a : Replay} {H : ℝ} {p : Mega9OuterParams}

theorem one_three_not_mem_residualFinset :
    (1 : Fin 64) ∉ residualFinset ∧ (3 : Fin 64) ∉ residualFinset := by decide

theorem paths_chartMoments (tr : ConvergentPrimeCliqueTraces a H) (res : Fin 64 → ℝ) :
    a.paths (chartMoments tr res) = a.paths (chartMoments tr 0) := by
  simp only [Replay.paths, chartMoments_of_not_residual tr res 4 (by decide),
    chartMoments_of_not_residual tr res 5 (by decide),
    chartMoments_of_not_residual tr res 6 (by decide)]

/-- All dependence on the residuals is linear, for every replay. -/
theorem reducedSourceRHS_split (p : Mega9OuterParams)
    (tr : StrictConvergentPrimeCliqueTraces a H) (res : Fin 64 → ℝ) (l : Fin 25 → ℝ) (k : ℕ) :
    reducedSourceRHS p tr res l k = reducedSourceRHS p tr 0 0 k +
      (∑ i ∈ residualFinset, (a.source.val i : ℝ) * res i) +
      ∑ j : Fin 25, (a.long j : ℝ) * l j := by
  have hv : value a.source (chartMoments tr.toConvergent res) =
      value a.source (chartMoments tr.toConvergent 0) +
        ∑ i ∈ residualFinset, (a.source.val i : ℝ) * res i := by
    simp only [value, dot]
    simp_rw [chartMoments_eq_add tr.toConvergent res, mul_add, Finset.sum_add_distrib,
      mul_ite, mul_zero]
    rw [residualFinset, Finset.sum_filter]
  have hz : dot a.long (0 : Fin 25 → ℝ) = 0 := by simp [dot]
  simp only [reducedSourceRHS, hv, hz, paths_chartMoments tr.toConvergent res,
    chartMoments_of_not_residual tr.toConvergent res 1 (by decide),
    chartMoments_of_not_residual tr.toConvergent res 3 (by decide), add_zero]
  unfold dot
  abel

def maxReducedSourceRHS (p : Mega9OuterParams) (tr : StrictConvergentPrimeCliqueTraces a H)
    (k : ℕ) : ℝ :=
  reducedSourceRHS p tr 0 0 k + (residualRoundingRHS a : ℝ)

def optShortRes (a : Replay) (i : Fin 64) : ℝ :=
  if i ∈ residualFinset then (if 0 ≤ a.source.val i then 4 else -4) else 0

def optLongRes (a : Replay) (j : Fin 25) : ℝ :=
  if 0 ≤ a.long j then 4 else -4

theorem optShortRes_box (a : Replay) :
    ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |optShortRes a i| ≤ 4 := by
  intro i hi _
  simp only [optShortRes, hi, ↓reduceIte]
  split <;> norm_num

theorem optLongRes_box (a : Replay) : ∀ j : Fin 25, a.long j ≠ 0 → |optLongRes a j| ≤ 4 := by
  intro j _
  unfold optLongRes
  split <;> norm_num

theorem le_maxReducedSourceRHS (hp : (mega9DissentingBlock p).PosDef)
    (tr : StrictConvergentPrimeCliqueTraces a H) (k : ℕ)
    {res : Fin 64 → ℝ} {l : Fin 25 → ℝ}
    (hs : ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res i| ≤ 4)
    (hl : ∀ j : Fin 25, a.long j ≠ 0 → |l j| ≤ 4)
    {ι : Type*} [Fintype ι] (x v : ι → Fin 5 → ℝ) :
    reducedSourceRHS p tr res l k + (∑ i, secondRootQuad p (x i) (v i)) ≤
      maxReducedSourceRHS p tr k := by
  refine (add_le_of_nonpos_right (Finset.sum_nonpos fun i _ =>
    secondRootQuad_nonpos hp (x i) (v i))).trans ?_
  rw [reducedSourceRHS_split, add_assoc, maxReducedSourceRHS, residualRoundingRHS_cast]
  exact add_le_add_right (residualRounding_of_live_boxes hs hl) _

private theorem mul_opt (q : ℚ) :
    (q : ℝ) * (if 0 ≤ q then 4 else -4) = |(q : ℝ)| * 4 := by
  split
  · next h => rw [abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ q)]
  · next h =>
      rw [abs_of_neg (by exact_mod_cast lt_of_not_ge h : (q : ℝ) < 0), neg_mul, mul_neg]

theorem reducedSourceRHS_opt (p : Mega9OuterParams)
    (tr : StrictConvergentPrimeCliqueTraces a H) (k : ℕ) :
    reducedSourceRHS p tr (optShortRes a) (optLongRes a) k = maxReducedSourceRHS p tr k := by
  rw [reducedSourceRHS_split, add_assoc, maxReducedSourceRHS, residualRoundingRHS_cast]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
    (Finset.sum_congr rfl fun j _ => mul_opt (a.long j)))
  simp only [optShortRes, hi, ↓reduceIte, mul_opt]

/-- The envelope comparison after maximizing over all auxiliary choices. -/
def MaxChebyshevChartTraceBound (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : StrictConvergentPrimeCliqueTraces a H) : Prop :=
  ∀ ε > 0,
    ∃ (C_I : ChebMat 4) (C_D : ChebMat 3) (C_E : ChebMat 5),
      C_I.IsSymm ∧ C_D.IsSymm ∧ C_E.IsSymm ∧
      IsChebUpperEnvelope (mega9InteriorMat p) C_I ∧
      IsChebUpperEnvelope (mega9DeviationMat p) C_D ∧
      IsChebUpperEnvelope (mega9ExteriorMat p) C_E ∧
      ∀ᶠ k in atTop,
        have : Fact (tr.seq.p k).Prime := tr.seq.prime k
        chebChartEnergy C_I C_D C_E (tr.seq.S k) (a.q.c : ℝ) ≤
          maxReducedSourceRHS p tr k + ε

theorem nonempty_chebyshevChartTraceBound_iff_max (hp : (mega9DissentingBlock p).PosDef)
    (tr : StrictConvergentPrimeCliqueTraces a H) :
    Nonempty (ChebyshevChartTraceBound a p H tr) ↔ MaxChebyshevChartTraceBound a p H tr := by
  constructor
  · rintro ⟨B⟩ ε hε
    obtain ⟨I, D, E, si, sd, se, hi, hd, he, hu⟩ := B.upper_cheb ε hε
    refine ⟨I, D, E, si, sd, se, hi, hd, he, ?_⟩
    filter_upwards [hu] with k hk
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    let inst := B.finRoot k
    dsimp only at hk ⊢
    rw [chebChartEnergy_eq_cheb_sums]
    exact hk.trans (add_le_add_left
      (le_maxReducedSourceRHS hp tr k (B.short k) (B.long k) (B.x k) (B.v k)) ε)
  · intro h
    refine ⟨{
      ι := fun _ => PEmpty
      x := fun _ => PEmpty.elim
      v := fun _ => PEmpty.elim
      res := fun _ => optShortRes a
      l := fun _ => optLongRes a
      short := fun _ => optShortRes_box a
      long := fun _ => optLongRes_box a
      upper_cheb := ?_ }⟩
    intro ε hε
    obtain ⟨I, D, E, si, sd, se, hi, hd, he, hu⟩ := h ε hε
    refine ⟨I, D, E, si, sd, se, hi, hd, he, ?_⟩
    filter_upwards [hu] with k hk
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    dsimp only at hk ⊢
    rw [← chebChartEnergy_eq_cheb_sums, reducedSourceRHS_opt]
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hk

theorem nonempty_chebyshevChartTraceBound_iff_max_low
    (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H) :
    Nonempty (ChebyshevChartTraceBound FinalAssembly.low finalLow H tr) ↔
      MaxChebyshevChartTraceBound FinalAssembly.low finalLow H tr :=
  nonempty_chebyshevChartTraceBound_iff_max finalLow_dissentingBlock_posDef tr

theorem nonempty_chebyshevChartTraceBound_iff_max_mid
    (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H) :
    Nonempty (ChebyshevChartTraceBound FinalAssembly.mid finalMid H tr) ↔
      MaxChebyshevChartTraceBound FinalAssembly.mid finalMid H tr :=
  nonempty_chebyshevChartTraceBound_iff_max finalMid_dissentingBlock_posDef tr

theorem nonempty_chebyshevChartTraceBound_iff_max_high
    (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high H) :
    Nonempty (ChebyshevChartTraceBound FinalAssembly.high finalHigh H tr) ↔
      MaxChebyshevChartTraceBound FinalAssembly.high finalHigh H tr :=
  nonempty_chebyshevChartTraceBound_iff_max finalHigh_dissentingBlock_posDef tr

structure FinalMaxChebyshevInput : Prop where
  low : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H),
    H ∈ Set.Icc 0 (161 / 100000) →
    MaxChebyshevChartTraceBound FinalAssembly.low finalLow H tr
  mid : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H),
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    MaxChebyshevChartTraceBound FinalAssembly.mid finalMid H tr
  high : ∀ {Hr : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high Hr),
    6 / 1000 ≤ Hr →
    MaxChebyshevChartTraceBound FinalAssembly.high finalHigh Hr tr

theorem finalMaxChebyshevInput_iff_chebyshevChartTraceInput :
    FinalMaxChebyshevInput ↔ FinalChebyshevChartTraceInput := by
  constructor
  · intro h
    exact {
      low tr hH := (nonempty_chebyshevChartTraceBound_iff_max_low tr).mpr (h.low tr hH)
      mid tr hH := (nonempty_chebyshevChartTraceBound_iff_max_mid tr).mpr (h.mid tr hH)
      high tr hH := (nonempty_chebyshevChartTraceBound_iff_max_high tr).mpr (h.high tr hH) }
  · intro h
    exact {
      low tr hH := (nonempty_chebyshevChartTraceBound_iff_max_low tr).mp (h.low tr hH)
      mid tr hH := (nonempty_chebyshevChartTraceBound_iff_max_mid tr).mp (h.mid tr hH)
      high tr hH := (nonempty_chebyshevChartTraceBound_iff_max_high tr).mp (h.high tr hH) }

theorem finalMaxChebyshevInput_iff_polynomialSourceInput :
    FinalMaxChebyshevInput ↔ FinalPolynomialSourceInput :=
  finalMaxChebyshevInput_iff_chebyshevChartTraceInput.trans
    finalChebyshevChartTraceInput_iff_polynomialSourceInput

theorem finalMaxChebyshevInput_iff_singleScalarSourceInput :
    FinalMaxChebyshevInput ↔ FinalSingleScalarSourceInput :=
  finalMaxChebyshevInput_iff_chebyshevChartTraceInput.trans
    finalChebyshevChartTraceInput_iff_singleScalarSourceInput

private theorem law_nonneg {c : ℝ} (h : LimitingCliqueLaw c H) : 0 ≤ H := by
  obtain ⟨seq, ν, _, hr, hν, rfl⟩ := h.exists_seq
  have hm := (limit_cliqueFaceLaw_fourthMoment_of_weak_tendsto seq hν h.pos hr).mean
  have hmap : ∫ x, x ∂((ν : Measure (Fin 5 → ℝ)).map (fun v => v 0)) =
      ∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ)) :=
    integral_map (measurable_pi_apply 0).aemeasurable continuous_id.aestronglyMeasurable
  rw [hmap] at hm
  exact mul_nonneg h.pos.le (sub_nonneg.mpr hm)

private theorem realization (h : FinalMaxChebyshevInput) : FinalCliqueRealizationData := by
  have hs := finalMaxChebyshevInput_iff_singleScalarSourceInput.mp h
  have hc := hs.toCliqueChartDataInput.toFiniteFieldChartInput.toStrictCompactChartCoreInput
  have ht := hc.toCompactChartCoreInput.toTighterInput.toSharpInput.toConcreteInput
  exact ht.toResidualInput.toSlotInput.toChartInput.toRealizationData

/-- The high branch excludes laws at the smaller ratio only above the cutoff.
Conversely, the exclusions rule out every strict bundle in the comparison. -/
theorem finalMaxChebyshevInput_iff_not_limitingCliqueLaw :
    FinalMaxChebyshevInput ↔
      (∀ H : ℝ, ¬ LimitingCliqueLaw (59395 / 100000) H) ∧
      (∀ H : ℝ, 6 / 1000 ≤ H → ¬ LimitingCliqueLaw (59380 / 100000) H) := by
  constructor
  · intro h
    have data := realization h
    constructor
    · intro H hl
      rw [show (59395 / 100000 : ℝ) = 11879 / 20000 by norm_num] at hl
      have h0 := law_nonneg hl
      have u := realizes_of_realizationData data hl h0
      rcases le_or_gt H (161 / 100000) with h₁ | h₁
      · exact low_contradiction ⟨h0, h₁⟩ (u.first h₁).some
      rcases le_or_gt H (6 / 1000) with h₂ | h₂
      · exact mid_contradiction ⟨h₁.le, h₂⟩ (u.middle h₁ h₂).some
      obtain ⟨Hr, hr, ⟨s⟩⟩ := u.last h₂
      exact high_contradiction (by linarith only [hr, h₂]) s
    · intro H hH hl
      rw [show (59380 / 100000 : ℝ) = 2969 / 5000 by norm_num] at hl
      exact high_contradiction hH (data.high hl hH).some
  · rintro ⟨hc, hr⟩
    refine ⟨fun {H} tr _ => (hc H ?_).elim, fun {H} tr _ => (hc H ?_).elim,
      fun {H} tr hH => (hr H hH ?_).elim⟩
    · simpa only [low_c] using tr.limitingCliqueLaw
    · simpa only [mid_c] using tr.limitingCliqueLaw
    · simpa only [high_c] using tr.limitingCliqueLaw

theorem cliqueBound_c59395_of_maxChebyshevInput (h : FinalMaxChebyshevInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_chebyshevChartTraceInput
    (finalMaxChebyshevInput_iff_chebyshevChartTraceInput.mp h)

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from
`FinalMaxChebyshevInput`. -/
theorem main_of_maxChebyshevInput (h : FinalMaxChebyshevInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_chebyshevChartTraceInput
    (finalMaxChebyshevInput_iff_chebyshevChartTraceInput.mp h)

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from `FinalMaxChebyshevInput`. -/
theorem table1_cascade_of_maxChebyshevInput (h : FinalMaxChebyshevInput) :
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
  table1_cascade_of_chebyshevChartTraceInput
    (finalMaxChebyshevInput_iff_chebyshevChartTraceInput.mp h)

/-- Row 12 (`5 / 8`) from `FinalMaxChebyshevInput`. -/
theorem row12_of_maxChebyshevInput (h : FinalMaxChebyshevInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_chebyshevChartTraceInput
    (finalMaxChebyshevInput_iff_chebyshevChartTraceInput.mp h)

end Paley.Higher.FinalExactResidualMaximization

end
