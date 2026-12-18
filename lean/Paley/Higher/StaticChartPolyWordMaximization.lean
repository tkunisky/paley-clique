/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ChartOpenWordBridge
public import Paley.Higher.ExactResidualMaximization

/-!
# Static chart energy after residual maximization

The same corner of the residual box works for every envelope and every sequence index.
The remaining operator comparison is an open hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalStaticChartPolyWordMaximization

open Filter Matrix
open Paley.Higher.FinalChartOpenWordBridge
open Paley.Higher.FinalExactResidualMaximization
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

def maxStaticSourceRHS (p : Mega9OuterParams) (tr : StrictConvergentPrimeCliqueTraces a H) : ℝ :=
  staticSourceRHS p tr 0 0 + (residualRoundingRHS a : ℝ)

theorem staticSourceRHS_split (p : Mega9OuterParams)
    (tr : StrictConvergentPrimeCliqueTraces a H) (res : Fin 64 → ℝ) (l : Fin 25 → ℝ) :
    staticSourceRHS p tr res l = staticSourceRHS p tr 0 0 +
      (∑ i ∈ residualFinset, (a.source.val i : ℝ) * res i) +
      ∑ j : Fin 25, (a.long j : ℝ) * l j := by
  have h := reducedSourceRHS_split p tr res l 0
  unfold reducedSourceRHS at h
  unfold staticSourceRHS
  dsimp only at h ⊢
  linarith only [h]

theorem le_maxStaticSourceRHS (hp : (mega9DissentingBlock p).PosDef)
    (tr : StrictConvergentPrimeCliqueTraces a H)
    {res : Fin 64 → ℝ} {l : Fin 25 → ℝ}
    (hs : ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res i| ≤ 4)
    (hl : ∀ j : Fin 25, a.long j ≠ 0 → |l j| ≤ 4)
    {ι : Type*} [Fintype ι] (x v : ι → Fin 5 → ℝ) :
    staticSourceRHS p tr res l + (∑ i, secondRootQuad p (x i) (v i)) ≤
      maxStaticSourceRHS p tr := by
  refine (add_le_of_nonpos_right (Finset.sum_nonpos fun i _ =>
    secondRootQuad_nonpos hp (x i) (v i))).trans ?_
  rw [staticSourceRHS_split, add_assoc, maxStaticSourceRHS, residualRoundingRHS_cast]
  exact add_le_add_right (residualRounding_of_live_boxes hs hl) _

theorem staticSourceRHS_opt (p : Mega9OuterParams)
    (tr : StrictConvergentPrimeCliqueTraces a H) :
    staticSourceRHS p tr (optShortRes a) (optLongRes a) = maxStaticSourceRHS p tr := by
  have h := reducedSourceRHS_opt p tr 0
  unfold maxReducedSourceRHS reducedSourceRHS at h
  unfold maxStaticSourceRHS staticSourceRHS
  dsimp only at h ⊢
  linarith only [h]

def MaxStaticChartPolyWordBound (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : StrictConvergentPrimeCliqueTraces a H) : Prop :=
  ∀ ε > 0,
    ∃ (C_I : ChebMat 4) (C_D : ChebMat 3) (C_E : ChebMat 5),
      C_I.IsSymm ∧ C_D.IsSymm ∧ C_E.IsSymm ∧
      IsChebUpperEnvelope (mega9InteriorMat p) C_I ∧
      IsChebUpperEnvelope (mega9DeviationMat p) C_D ∧
      IsChebUpperEnvelope (mega9ExteriorMat p) C_E ∧
      ∀ᶠ k in atTop,
        have : Fact (tr.seq.p k).Prime := tr.seq.prime k
        chartOpEnergy 0 0 (chebMatAdd C_I (rhsChebI p)) (chebMatAdd C_D (rhsChebD p))
            (chebMatAdd C_E (rhsChebE p)) (tr.seq.S k) (a.q.c : ℝ) ≤
          maxStaticSourceRHS p tr + ε

theorem nonempty_chartPolyWordBound_iff_maxStatic (hp : (mega9DissentingBlock p).PosDef)
    (hpc : p.c = a.q.c) (tr : StrictConvergentPrimeCliqueTraces a H) :
    Nonempty (ChartPolyWordBound a p H tr) ↔ MaxStaticChartPolyWordBound a p H tr := by
  constructor
  · rintro ⟨B⟩ ε hε
    have hb := (nonempty_chebyshevChartTraceBound_iff_max hp tr).mp
      ⟨B.toChebyshevChartTraceBound⟩
    obtain ⟨I, D, E, si, sd, se, hi, hd, he, hu⟩ := hb (ε / 2) (half_pos hε)
    have hc := (extCoincEnergy_tendsto_zero tr (chebMatAdd E (rhsChebE p))).eventually
      (Ioi_mem_nhds (neg_neg_of_pos (half_pos hε)))
    refine ⟨I, D, E, si, sd, se, hi, hd, he, ?_⟩
    filter_upwards [hu, hc] with k hk hco
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have hdif := chebChartEnergy_sub_reducedSourceRHS_eq_chartOpEnergy p hpc tr I D E 0 0 k
    dsimp only [maxReducedSourceRHS, maxStaticSourceRHS] at hk hco hdif ⊢
    linarith only [hk, hco, hdif]
  · intro h
    refine ⟨ChartPolyWordBound.ofStaticRHS hpc (fun _ => PEmpty)
      (fun _ => PEmpty.elim) (fun _ => PEmpty.elim)
      (fun _ => optShortRes a) (fun _ => optLongRes a)
      (fun _ => optShortRes_box a) (fun _ => optLongRes_box a) ?_⟩
    unfold MaxStaticChartPolyWordBound at h
    simpa only [staticSourceRHS_opt, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using h

theorem nonempty_chartPolyWordBound_iff_maxStatic_low
    (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H) :
    Nonempty (ChartPolyWordBound FinalAssembly.low finalLow H tr) ↔
      MaxStaticChartPolyWordBound FinalAssembly.low finalLow H tr :=
  nonempty_chartPolyWordBound_iff_maxStatic finalLow_dissentingBlock_posDef finalLow_c_eq tr

theorem nonempty_chartPolyWordBound_iff_maxStatic_mid
    (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H) :
    Nonempty (ChartPolyWordBound FinalAssembly.mid finalMid H tr) ↔
      MaxStaticChartPolyWordBound FinalAssembly.mid finalMid H tr :=
  nonempty_chartPolyWordBound_iff_maxStatic finalMid_dissentingBlock_posDef finalMid_c_eq tr

theorem nonempty_chartPolyWordBound_iff_maxStatic_high
    (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high H) :
    Nonempty (ChartPolyWordBound FinalAssembly.high finalHigh H tr) ↔
      MaxStaticChartPolyWordBound FinalAssembly.high finalHigh H tr :=
  nonempty_chartPolyWordBound_iff_maxStatic finalHigh_dissentingBlock_posDef finalHigh_c_eq tr

/-! ## Absorbing the fixed polynomials into the envelopes -/

def combinedInteriorMat (p : Mega9OuterParams) (t : ℝ) : Square 4 :=
  mega9InteriorMat p t + (rhsChebI p).eval t

def combinedDeviationMat (p : Mega9OuterParams) (t : ℝ) : Square 3 :=
  mega9DeviationMat p t + (rhsChebD p).eval t

def combinedExteriorMat (p : Mega9OuterParams) (t : ℝ) : Square 5 :=
  mega9ExteriorMat p t + (rhsChebE p).eval t

private def diff {d : ℕ} (C R : ChebMat d) : ChebMat d :=
  chebMatAdd C ⟨R.deg, fun m => -R.coeff m⟩

private theorem diff_symm {d : ℕ} {C R : ChebMat d} (h : C.IsSymm) (hr : R.IsSymm) :
    (diff C R).IsSymm :=
  chebMatAdd_isSymm h fun m => by simp only [transpose_neg, hr m]

private theorem diff_eval {d : ℕ} (C R : ChebMat d) (t : ℝ) :
    (diff C R).eval t = C.eval t - R.eval t := by
  rw [diff, chebMatAdd_eval]
  simp only [ChebMat.eval, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem shift {d : ℕ} {M : ℝ → Square d} {C : ChebMat d}
    (h : IsChebUpperEnvelope M C) (R : ChebMat d) :
    IsChebUpperEnvelope (fun t => M t + R.eval t) (chebMatAdd C R) := by
  intro t ht u
  simp only [chebMatAdd_eval, add_mulVec, dotProduct_add]
  exact add_le_add_left (h t ht u) _

private theorem unshift {d : ℕ} {M : ℝ → Square d} {C : ChebMat d} (R : ChebMat d)
    (h : IsChebUpperEnvelope (fun t => M t + R.eval t) C) :
    IsChebUpperEnvelope M (diff C R) := by
  intro t ht u
  rw [diff_eval, sub_mulVec, dotProduct_sub, le_sub_iff_add_le]
  simpa only [add_mulVec, dotProduct_add] using h t ht u

/-- Subtraction followed by addition may increase the degree by padding with zeros. -/
private theorem coinc_cancel {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (C R : ChebMat 5) (S : Finset (Option K)) :
    extCoincEnergy (chebMatAdd (diff C R) R) S = extCoincEnergy C S := by
  have hd : C.deg ≤ (chebMatAdd (diff C R) R).deg := by
    simp [diff, chebMatAdd]
  unfold extCoincEnergy
  symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hd 1))]
  · refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_range, diff, chebMatAdd] at hm ⊢
    split_ifs <;> first | omega | simp
  · intro m _ hm
    simp only [Finset.mem_range, diff, chebMatAdd] at hm ⊢
    split_ifs <;> first | omega | simp

def CombinedChartPolyWordBound (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : StrictConvergentPrimeCliqueTraces a H) : Prop :=
  ∀ ε > 0,
    ∃ (C_I : ChebMat 4) (C_D : ChebMat 3) (C_E : ChebMat 5),
      C_I.IsSymm ∧ C_D.IsSymm ∧ C_E.IsSymm ∧
      IsChebUpperEnvelope (combinedInteriorMat p) C_I ∧
      IsChebUpperEnvelope (combinedDeviationMat p) C_D ∧
      IsChebUpperEnvelope (combinedExteriorMat p) C_E ∧
      ∀ᶠ k in atTop,
        have : Fact (tr.seq.p k).Prime := tr.seq.prime k
        chartOpEnergy 0 0 C_I C_D C_E (tr.seq.S k) (a.q.c : ℝ) ≤
          maxStaticSourceRHS p tr + ε

theorem maxStaticChartPolyWordBound_iff_combined
    (tr : StrictConvergentPrimeCliqueTraces a H) :
    MaxStaticChartPolyWordBound a p H tr ↔ CombinedChartPolyWordBound a p H tr := by
  constructor
  · intro h ε hε
    obtain ⟨I, D, E, si, sd, se, hi, hd, he, hu⟩ := h ε hε
    exact ⟨_, _, _, chebMatAdd_isSymm si (rhsChebI_isSymm p),
      chebMatAdd_isSymm sd (rhsChebD_isSymm p), chebMatAdd_isSymm se (rhsChebE_isSymm p),
      shift hi _, shift hd _, shift he _, hu⟩
  · intro h ε hε
    obtain ⟨I, D, E, si, sd, se, hi, hd, he, hu⟩ := h ε hε
    refine ⟨_, _, _, diff_symm si (rhsChebI_isSymm p), diff_symm sd (rhsChebD_isSymm p),
      diff_symm se (rhsChebE_isSymm p), unshift _ hi, unshift _ hd, unshift _ he, ?_⟩
    filter_upwards [hu] with k hk
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have hq : Fintype.card (ZMod (tr.seq.p k)) % 4 = 1 := by
      simpa [ZMod.card] using tr.seq.mod_four k
    have h4 : 4 ≤ (tr.seq.S k).card := by have := tr.seq.card_ge_five k; omega
    have hop := chebChartEnergy_eq_chartOpEnergy_add hq (tr.seq.clique k) h4 0 0
    dsimp only at hk ⊢
    have eq := hop (chebMatAdd (diff I (rhsChebI p)) (rhsChebI p))
      (chebMatAdd (diff D (rhsChebD p)) (rhsChebD p))
      (chebMatAdd (diff E (rhsChebE p)) (rhsChebE p)) (a.q.c : ℝ)
    rw [coinc_cancel] at eq
    have heq : _ = chebChartEnergy I D E (tr.seq.S k) (a.q.c : ℝ) :=
      eq.symm.trans (by simp only [chebChartEnergy, chebMatAdd_eval, diff_eval, sub_add_cancel])
    rw [hop I D E] at heq
    rw [add_right_cancel heq]
    exact hk

structure FinalMaxStaticChartPolyWordInput : Prop where
  low : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H),
    H ∈ Set.Icc 0 (161 / 100000) →
    MaxStaticChartPolyWordBound FinalAssembly.low finalLow H tr
  mid : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H),
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    MaxStaticChartPolyWordBound FinalAssembly.mid finalMid H tr
  high : ∀ {Hr : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high Hr),
    6 / 1000 ≤ Hr →
    MaxStaticChartPolyWordBound FinalAssembly.high finalHigh Hr tr

theorem finalMaxStaticChartPolyWordInput_iff_chartPolyWordInput :
    FinalMaxStaticChartPolyWordInput ↔ FinalChartPolyWordInput := by
  constructor
  · intro h
    exact {
      low tr hH := (nonempty_chartPolyWordBound_iff_maxStatic_low tr).mpr (h.low tr hH)
      mid tr hH := (nonempty_chartPolyWordBound_iff_maxStatic_mid tr).mpr (h.mid tr hH)
      high tr hH := (nonempty_chartPolyWordBound_iff_maxStatic_high tr).mpr (h.high tr hH) }
  · intro h
    exact {
      low tr hH := (nonempty_chartPolyWordBound_iff_maxStatic_low tr).mp (h.low tr hH)
      mid tr hH := (nonempty_chartPolyWordBound_iff_maxStatic_mid tr).mp (h.mid tr hH)
      high tr hH := (nonempty_chartPolyWordBound_iff_maxStatic_high tr).mp (h.high tr hH) }

theorem finalMaxStaticChartPolyWordInput_iff_chebyshevChartTraceInput :
    FinalMaxStaticChartPolyWordInput ↔ FinalChebyshevChartTraceInput :=
  finalMaxStaticChartPolyWordInput_iff_chartPolyWordInput.trans
    finalChartPolyWordInput_iff_chebyshevChartTraceInput

theorem finalMaxStaticChartPolyWordInput_iff_polynomialSourceInput :
    FinalMaxStaticChartPolyWordInput ↔ FinalPolynomialSourceInput :=
  finalMaxStaticChartPolyWordInput_iff_chartPolyWordInput.trans
    finalChartPolyWordInput_iff_polynomialSourceInput

theorem finalMaxStaticChartPolyWordInput_iff_singleScalarSourceInput :
    FinalMaxStaticChartPolyWordInput ↔ FinalSingleScalarSourceInput :=
  finalMaxStaticChartPolyWordInput_iff_chartPolyWordInput.trans
    finalChartPolyWordInput_iff_singleScalarSourceInput

theorem finalMaxStaticChartPolyWordInput_iff_maxChebyshevInput :
    FinalMaxStaticChartPolyWordInput ↔ FinalMaxChebyshevInput :=
  finalMaxStaticChartPolyWordInput_iff_chebyshevChartTraceInput.trans
    finalMaxChebyshevInput_iff_chebyshevChartTraceInput.symm

theorem finalMaxStaticChartPolyWordInput_iff_not_limitingCliqueLaw :
    FinalMaxStaticChartPolyWordInput ↔
      (∀ H : ℝ, ¬ LimitingCliqueLaw (59395 / 100000) H) ∧
      (∀ H : ℝ, 6 / 1000 ≤ H → ¬ LimitingCliqueLaw (59380 / 100000) H) :=
  finalMaxStaticChartPolyWordInput_iff_maxChebyshevInput.trans
    finalMaxChebyshevInput_iff_not_limitingCliqueLaw

theorem cliqueBound_c59395_of_maxStaticChartPolyWordInput (h : FinalMaxStaticChartPolyWordInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_chartPolyWordInput
    (finalMaxStaticChartPolyWordInput_iff_chartPolyWordInput.mp h)

theorem main_of_maxStaticChartPolyWordInput (h : FinalMaxStaticChartPolyWordInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_chartPolyWordInput
    (finalMaxStaticChartPolyWordInput_iff_chartPolyWordInput.mp h)

theorem table1_cascade_of_maxStaticChartPolyWordInput (h : FinalMaxStaticChartPolyWordInput) :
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
  table1_cascade_of_chartPolyWordInput
    (finalMaxStaticChartPolyWordInput_iff_chartPolyWordInput.mp h)

theorem row12_of_maxStaticChartPolyWordInput (h : FinalMaxStaticChartPolyWordInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_chartPolyWordInput
    (finalMaxStaticChartPolyWordInput_iff_chartPolyWordInput.mp h)

end Paley.Higher.FinalStaticChartPolyWordMaximization

end
