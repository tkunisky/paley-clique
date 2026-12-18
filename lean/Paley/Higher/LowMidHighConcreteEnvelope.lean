/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.CliqueBilinearTransferBridge

/-! # Combined envelopes and the residual clique comparison -/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalLowMidHighConcreteEnvelopePush

open Paley.Higher.FinalCliqueBilinearTransferBridge

open Paley.Higher.FinalStaticChartPolyWordMaximization
open Paley.Higher.FinalChartOpenWordBridge
open Filter Finset Matrix Topology
open Paley.Spectral Paley.Tree Paley.Higher.Exterior
open Paley.Higher.FinalChebyshevChartTraceBridge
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
open Paley.FreeProb.AmalgamatedCentering
open Paley.FreeProb.ChartToOpenPathComparison
open Paley.FreeProb.Row10AndRow7OpenWordBridge
open Paley.FreeProb.Row12IndependentMarkBridge
open Paley.FreeProb.Row12SpectralTailAndAnchorBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge
open Paley.Arithmetic.AppendixAAdmissible
open scoped BigOperators Polynomial

variable {a : Replay} {H : ℝ} {p : Mega9OuterParams}
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

private theorem eval_continuous {d : ℕ} (C : ChebMat d) : Continuous C.eval := by
  unfold ChebMat.eval chebUHalf
  fun_prop

def CombinedContinuous (p : Mega9OuterParams) : Prop :=
  ContinuousOn (combinedInteriorMat p) (Set.Icc (-2 : ℝ) 2) ∧
  ContinuousOn (combinedDeviationMat p) (Set.Icc (-2 : ℝ) 2) ∧
  ContinuousOn (combinedExteriorMat p) (Set.Icc (-2 : ℝ) 2)

theorem combined_continuous (hv : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef) :
    CombinedContinuous p :=
  ⟨(continuousOn_mega9InteriorMat hv).add (eval_continuous (rhsChebI p)).continuousOn,
   (continuousOn_mega9DeviationMat hv).add (eval_continuous (rhsChebD p)).continuousOn,
   (continuousOn_mega9ExteriorMat hv).add (eval_continuous (rhsChebE p)).continuousOn⟩

def CombinedSymmetric (p : Mega9OuterParams) : Prop :=
  ∀ t ∈ Set.Icc (-2 : ℝ) 2,
    (combinedInteriorMat p t)ᵀ = combinedInteriorMat p t ∧
    (combinedDeviationMat p t)ᵀ = combinedDeviationMat p t ∧
    (combinedExteriorMat p t)ᵀ = combinedExteriorMat p t

theorem combined_symmetric (hv : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef)
    (hr : p.Rᵀ = p.R) (hh : p.Hᵀ = p.H) : CombinedSymmetric p := by
  intro t ht
  have vi := (isHermitian_iff_isSymm.mp
    (hv (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩).inv.isHermitian).eq
  have hk : (mega9Kernel p t)ᵀ = mega9Kernel p t := by
    simp only [mega9Kernel, transpose_sub, transpose_mul, hr, hh, vi, Matrix.mul_assoc]
  simp only [combinedInteriorMat, combinedDeviationMat, combinedExteriorMat, mega9InteriorMat,
    mega9DeviationMat, mega9ExteriorMat, transpose_add, transpose_mul, transpose_transpose, hk,
    ChebMat.eval_isSymm (rhsChebI_isSymm p), ChebMat.eval_isSymm (rhsChebD_isSymm p),
    ChebMat.eval_isSymm (rhsChebE_isSymm p), Matrix.mul_assoc, and_self]

/-- Positivity of the polynomial alone cannot give symmetry of the compressed matrices. -/
theorem positive_V_without_symmetry :
    ∃ p : Mega9OuterParams, (∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef) ∧
      ¬ CombinedSymmetric p := by
  let q : Mega9OuterParams := { finalLow with R := 0, H := -Matrix.single 4 5 1 }
  refine ⟨q, FinalReducedSourceOpenWordBridge.finalLow_V_posDef, fun h => ?_⟩
  have hs := (h 0 ⟨by norm_num, by norm_num⟩).2.2
  rw [combinedExteriorMat, transpose_add, ChebMat.eval_isSymm (rhsChebE_isSymm q)] at hs
  have hk : mega9Kernel q 0 = Matrix.single 4 5 1 := by
    simp only [mega9Kernel, q, Matrix.zero_mul, sub_zero, zero_sub, neg_neg]
  have hm : (mega9ExteriorMat q 0)ᵀ = mega9ExteriorMat q 0 := add_right_cancel hs
  have he := congrArg (fun M : Square 5 => M 0 1) hm
  rw [mega9ExteriorMat, hk, transpose_apply] at he
  norm_num [Matrix.mul_apply, Matrix.single_apply, mega9WE, Fin.sum_univ_succ] at he

private theorem shift_eps {d : ℕ} {M : ℝ → Square d} {C : ChebMat d} {ε : ℝ}
    (h : IsEpsChebUpperEnvelope M C ε) (R : ChebMat d) :
    IsEpsChebUpperEnvelope (fun t => M t + R.eval t) (chebMatAdd C R) ε := by
  intro t ht u
  simp only [chebMatAdd_eval, add_mulVec, dotProduct_add]
  exact ⟨add_le_add (h t ht u).1 le_rfl, by linarith only [(h t ht u).2]⟩

def Tight (p : Mega9OuterParams) (ε : ℝ) (I : ChebMat 4) (D : ChebMat 3)
    (E : ChebMat 5) : Prop :=
  I.IsSymm ∧ D.IsSymm ∧ E.IsSymm ∧
  IsEpsChebUpperEnvelope (combinedInteriorMat p) I ε ∧
  IsEpsChebUpperEnvelope (combinedDeviationMat p) D ε ∧
  IsEpsChebUpperEnvelope (combinedExteriorMat p) E ε ∧
  ∀ (q : ℕ) [Fact q.Prime], q % 4 = 1 → ∀ S : Finset (Option (ZMod q)),
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod q) x y = 1) → 4 ≤ S.card → ∀ c : ℝ,
    let b := totalChartEnergy p S c + chebChartEnergy (rhsChebI p) (rhsChebD p) (rhsChebE p) S c
    chartOpEnergy 0 0 I D E S c + extCoincEnergy E S ∈ Set.Icc b (b + ε * chartTotalL2Bound c)

theorem exists_tight (hv : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef)
    {ε : ℝ} (hε : 0 < ε) : ∃ I D E, Tight p ε I D E := by
  obtain ⟨I, D, E, si, sd, se, hi, hd, he⟩ := exists_mega9Energy_cheb_upper_envelope hv hε
  refine ⟨_, _, _, chebMatAdd_isSymm si (rhsChebI_isSymm p),
    chebMatAdd_isSymm sd (rhsChebD_isSymm p), chebMatAdd_isSymm se (rhsChebE_isSymm p),
    shift_eps hi _, shift_eps hd _, shift_eps he _, ?_⟩
  intro q inst hp S hc hs c
  have hq : Fintype.card (ZMod q) % 4 = 1 := by simpa [ZMod.card]
  dsimp only
  rw [← chebChartEnergy_eq_chartOpEnergy_add hq hc hs, chebChartEnergy_chebMatAdd]
  exact ⟨add_le_add
    (totalChartEnergy_le_chebChartEnergy hp hi.toUpper hd.toUpper he.toUpper S c) le_rfl, by
    linarith only [chebChartEnergy_le_totalChartEnergy_add hp hε.le hi hd he hc hs c]⟩

def Certified (p : Mega9OuterParams) : Prop :=
  CombinedContinuous p ∧ CombinedSymmetric p ∧ ∀ ε > 0, ∃ I D E, Tight p ε I D E

private theorem certified (hv : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef)
    (hr : p.R.PosDef) (hh : p.Hᵀ = p.H) : Certified p :=
  ⟨combined_continuous hv, combined_symmetric hv (isHermitian_iff_isSymm.mp hr.isHermitian).eq hh,
    fun _ hε => exists_tight hv hε⟩

theorem certifiedLow : Certified finalLow := by
  apply certified FinalReducedSourceOpenWordBridge.finalLow_V_posDef finalLow_R_posDef
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem certifiedMid : Certified finalMid := by
  apply certified FinalReducedSourceOpenWordBridge.finalMid_V_posDef finalMid_R_posDef
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem certifiedHigh : Certified finalHigh := by
  apply certified FinalReducedSourceOpenWordBridge.finalHigh_V_posDef finalHigh_R_posDef
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

variable (tr : StrictConvergentPrimeCliqueTraces a H)
variable (I : ChebMat 4) (D : ChebMat 3) (E : ChebMat 5)

private theorem four (k : ℕ) : 4 ≤ (tr.seq.S k).card :=
  le_trans (by decide : 4 ≤ 5) (tr.seq.card_ge_five k)

theorem tight_eventually {ε : ℝ} (h : Tight p ε I D E) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop,
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      let S := tr.seq.S k
      let c := (a.q.c : ℝ)
      let b := totalChartEnergy p S c + chebChartEnergy (rhsChebI p) (rhsChebD p) (rhsChebE p) S c
      chartOpEnergy 0 0 I D E S c ∈ Set.Icc (b - δ) (b + ε * chartTotalL2Bound c + δ) := by
  filter_upwards [(extCoincEnergy_tendsto_zero tr E).eventually
    (Ioo_mem_nhds (neg_neg_of_pos hδ) hδ)] with k hk
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  have hb := h.2.2.2.2.2.2 _ (tr.seq.mod_four k) _ (tr.seq.clique k) (four tr k) a.q.c
  dsimp only at hk hb ⊢
  constructor <;> linarith only [hb.1, hb.2, hk.1, hk.2]

/-- The identity part of the constant frame coordinate through degree one.
The normalized trace of the identity is written as one. -/
def tracePart (K : Type) [Field K] [Fintype K] [DecidableEq K] (I : ChebMat 4) : ℝ :=
  I.coeff 0 0 0 + (if 1 ≤ I.deg then I.coeff 1 0 0 else 0) * normTrace (chartCheb K 2)

theorem tracePart_eq (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K) :
    tracePart K I = I.coeff 0 0 0 * normTrace (chartCheb K 1) +
      (if 1 ≤ I.deg then I.coeff 1 0 0 else 0) * normTrace (chartCheb K 2) := by
  rw [chartCheb_one, normTrace_one' hq hn, mul_one, tracePart]

theorem tracePart_tendsto :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      tracePart (ZMod (tr.seq.p k)) I) atTop (𝓝 (I.coeff 0 0 0)) := by
  have ht : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      normTrace (chartCheb (ZMod (tr.seq.p k)) 2)) atTop (𝓝 0) := by
    have hb := (tr.seq.inv_sqrt_p_tendsto tr.hratio).const_mul (7 * (↑(2 : ℕ) : ℝ))
    rw [mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [tr.hp_top.eventually (eventually_ge_atTop 13)] with k hk
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    dsimp only
    rw [Real.norm_eq_abs, ← div_eq_mul_inv]
    exact abs_normTrace_chartCheb_zmod_le (tr.seq.mod_four k) hk le_rfl
  simpa only [tracePart, mul_zero, add_zero] using
    (ht.const_mul (if 1 ≤ I.deg then I.coeff 1 0 0 else 0)).const_add (I.coeff 0 0 0)

/-- Positive-degree representation of a Gram entry. The first term tests the
degree-one transform of the right vector against degree one. -/
def liftedGram {ι : Type} [Fintype ι] {d : ℕ} (w t : ι → ℝ) (v : ι → Fin d → ℝ)
    (i j : Fin d) : ℝ :=
  (∑ x, w x * (chebUHalf 1 (t x) * v x i * (chebUHalf 1 (t x) * v x j))) -
    ∑ x, w x * (chebUHalf 2 (t x) * v x i * v x j)

theorem liftedGram_eq {ι : Type} [Fintype ι] {d : ℕ} (w t : ι → ℝ) (v : ι → Fin d → ℝ)
    (i j : Fin d) :
    liftedGram w t v i j = ∑ x, w x * (chebUHalf 0 (t x) * v x i * v x j) := by
  rw [liftedGram, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [chebUHalf_zero, chebUHalf_one, chebUHalf_two]
  ring

def higher {d : ℕ} (C : ChebMat d) (f : ℕ → Fin d → Fin d → ℝ) : ℝ :=
  ∑ m ∈ range C.deg, degreeCost C f (m + 1)

theorem contract_split {d : ℕ} (C : ChebMat d) (f : ℕ → Fin d → Fin d → ℝ) :
    contract C f = degreeCost C f 0 + higher C f := by
  unfold contract
  rw [sum_range_succ', add_comm]
  rfl

def diagonalPart (S : Finset (Option K)) (c : ℝ) : ℝ :=
  I.coeff 0 1 1 * quartetChebMode S c 0 1 1 +
  D.coeff 0 0 0 * deviationChebMode S c 0 0 0 +
  E.coeff 0 0 0 * extChebMode S c 0 0 0

/-- Entries outside the four evaluated diagonal coordinates. -/
def otherGram (S : Finset (Option K)) (c : ℝ) : ℝ :=
  let u := liftedGram (quartetWeight S) quartetVal
    (fun q => mega9Lift (quadY (cliqueTripleVec S c) q))
  let v := liftedGram (quartetWeight S) quartetVal (quadD (cliqueTripleVec S c))
  let w := liftedGram (extWeight S) extVal (cliqueExtVec S c)
  (∑ i, ∑ j, I.coeff 0 i j * u i j) - I.coeff 0 0 0 * u 0 0 - I.coeff 0 1 1 * u 1 1 +
    ((∑ i, ∑ j, D.coeff 0 i j * v i j) - D.coeff 0 0 0 * v 0 0) +
    ((∑ i, ∑ j, E.coeff 0 i j * w i j) - E.coeff 0 0 0 * w 0 0)

/-- The original positive modes with the identity trace removed, plus the
remaining Gram entries expressed on transformed vectors. Restricting to
the original vectors would leave the latter entries unaccounted for. -/
def cliqueFrameBilinearTail (S : Finset (Option K)) (c : ℝ) : ℝ :=
  higher I (quartetChebMode S c) -
    (if 1 ≤ I.deg then I.coeff 1 0 0 else 0) * normTrace (chartCheb K 2) +
  higher D (deviationChebMode S c) + higher E (extChebMode S c) + otherGram I D E S c

theorem energy_split {S : Finset (Option K)} (hs : 4 ≤ S.card) (c : ℝ) :
    chebChartEnergy I D E S c =
      tracePart K I + diagonalPart I D E S c + cliqueFrameBilinearTail I D E S c := by
  rw [chebChartEnergy_eq_cheb_sums]
  change contract I (quartetChebMode S c) + contract D (deviationChebMode S c) +
    contract E (extChebMode S c) = _
  rw [contract_split, contract_split, contract_split]
  simp only [cliqueFrameBilinearTail, otherGram, liftedGram_eq, tracePart, diagonalPart,
    degreeCost, quartetChebMode, deviationChebMode, extChebMode]
  have h := quartetChebMode_zero_zero_zero hs c
  unfold quartetChebMode at h
  rw [h]
  ring

theorem operator_split {q : ℕ} [Fact q.Prime] (hp : q % 4 = 1)
    {S : Finset (Option (ZMod q))}
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod q) x y = 1)
    (hs : 4 ≤ S.card) (c : ℝ) :
    chartOpEnergy 0 0 I D E S c =
      tracePart (ZMod q) I + diagonalPart I D E S c + cliqueFrameBilinearTail I D E S c -
        extCoincEnergy E S := by
  have hq : Fintype.card (ZMod q) % 4 = 1 := by simpa [ZMod.card]
  rw [eq_sub_iff_add_eq, ← chebChartEnergy_eq_chartOpEnergy_add hq hc hs, energy_split I D E hs]

theorem word_split {q : ℕ} [Fact q.Prime] (hp : q % 4 = 1)
    {S : Finset (Option (ZMod q))}
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod q) x y = 1)
    (hs : 4 ≤ S.card) (c : ℝ) :
    wordEnergy I D E S c =
      tracePart (ZMod q) I + diagonalPart I D E S c + cliqueFrameBilinearTail I D E S c -
        anchorError E S c := by
  have h := operator_split I D E hp hc hs c
  rw [chartOpEnergy_split hp hc hs] at h
  exact eq_sub_iff_add_eq.mpr (by linarith only [h])

def degreeZeroLimit (a : Replay) (_p : Mega9OuterParams)
    (tr : StrictConvergentPrimeCliqueTraces a H) (I : ChebMat 4) (D : ChebMat 3)
    (E : ChebMat 5) : ℝ :=
  I.coeff 0 0 0 * tr.m 0 +
    (I.coeff 0 1 1 * ((tr.m 2 + 3 * tr.m 8) / 4) +
    D.coeff 0 0 0 * (3 * (tr.m 2 - tr.m 8) / 4) +
    E.coeff 0 0 0 * ((1 - (a.q.c : ℝ) ^ 2 + 3 * tr.m 1) / 4))

def residualStaticBudget (a : Replay) (p : Mega9OuterParams)
    (tr : StrictConvergentPrimeCliqueTraces a H) (I : ChebMat 4) (D : ChebMat 3)
    (E : ChebMat 5) : ℝ :=
  maxStaticSourceRHS p tr - degreeZeroLimit a p tr I D E

theorem degreeZero_tendsto (p : Mega9OuterParams) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      tracePart (ZMod (tr.seq.p k)) I + diagonalPart I D E (tr.seq.S k) a.q.c)
      atTop (𝓝 (degreeZeroLimit a p tr I D E)) := by
  rw [degreeZeroLimit, show tr.m 0 = 1 by rfl, mul_one]
  exact (tracePart_tendsto tr I).add
    ((((quartet_diagonal_tendsto tr).const_mul (I.coeff 0 1 1)).add
      ((deviation_diagonal_tendsto tr).const_mul (D.coeff 0 0 0))).add
      ((extChebMode_zero_zero_zero_tendsto tr).const_mul (E.coeff 0 0 0)))

def TailBound (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : StrictConvergentPrimeCliqueTraces a H) : Prop :=
  ∀ ε > 0, ∃ (I : ChebMat 4) (D : ChebMat 3) (E : ChebMat 5),
    I.IsSymm ∧ D.IsSymm ∧ E.IsSymm ∧
    IsChebUpperEnvelope (combinedInteriorMat p) I ∧
    IsChebUpperEnvelope (combinedDeviationMat p) D ∧
    IsChebUpperEnvelope (combinedExteriorMat p) E ∧
    ∀ᶠ k in atTop,
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      cliqueFrameBilinearTail I D E (tr.seq.S k) a.q.c ≤ residualStaticBudget a p tr I D E + ε

theorem tailBound_iff_transfer :
    TailBound a p H tr ↔ CliquePolyWordTransferBound a p H tr := by
  constructor <;> intro h ε hε <;>
    obtain ⟨I, D, E, si, sd, se, hi, hd, he, hu⟩ := h (ε / 2) (half_pos hε) <;>
    refine ⟨I, D, E, si, sd, se, hi, hd, he, ?_⟩
  all_goals
    have ht := (degreeZero_tendsto tr I D E p).sub (anchorError_tendsto tr E a.q.c)
    rw [sub_zero] at ht
    let b := degreeZeroLimit a p tr I D E
    have hn : Set.Ioo (b - ε / 2) (b + ε / 2) ∈ 𝓝 b := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hu, ht.eventually hn] with k hk herr
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    dsimp only [residualStaticBudget, b] at hk herr ⊢
    have hw := word_split I D E (tr.seq.mod_four k) (tr.seq.clique k) (four tr k) a.q.c
    linarith only [hk, hw, herr.1, herr.2]

def LowIntervalTailBound : Prop :=
  ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H),
    H ∈ Set.Icc 0 (161 / 100000) →
    TailBound FinalAssembly.low finalLow H tr

def MidIntervalTailBound : Prop :=
  ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H),
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    TailBound FinalAssembly.mid finalMid H tr

def HighIntervalTailBound : Prop :=
  ∀ {Hr : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high Hr),
    6 / 1000 ≤ Hr →
    TailBound FinalAssembly.high finalHigh Hr tr

theorem three_interval_iff_maxStatic :
    LowIntervalTailBound ∧ MidIntervalTailBound ∧ HighIntervalTailBound ↔
      FinalMaxStaticChartPolyWordInput := by
  rw [← finalCliquePolyWordTransferInput_iff_maxStatic]
  constructor
  · rintro ⟨hl, hm, hh⟩
    exact ⟨fun t ht => (tailBound_iff_transfer t).mp (hl t ht),
      fun t ht => (tailBound_iff_transfer t).mp (hm t ht),
      fun t ht => (tailBound_iff_transfer t).mp (hh t ht)⟩
  · intro h
    exact ⟨fun t ht => (tailBound_iff_transfer t).mpr (h.low t ht),
      fun t ht => (tailBound_iff_transfer t).mpr (h.mid t ht),
      fun t ht => (tailBound_iff_transfer t).mpr (h.high t ht)⟩

theorem three_interval_iff_not_limitingCliqueLaw :
    LowIntervalTailBound ∧ MidIntervalTailBound ∧ HighIntervalTailBound ↔
      (∀ H : ℝ, ¬ LimitingCliqueLaw (59395 / 100000) H) ∧
      (∀ H : ℝ, 6 / 1000 ≤ H → ¬ LimitingCliqueLaw (59380 / 100000) H) :=
  three_interval_iff_maxStatic.trans finalMaxStaticChartPolyWordInput_iff_not_limitingCliqueLaw

theorem main_of_three_interval_tail_bounds (hl : LowIntervalTailBound)
    (hm : MidIntervalTailBound) (hh : HighIntervalTailBound) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_maxStaticChartPolyWordInput (three_interval_iff_maxStatic.mp ⟨hl, hm, hh⟩)

theorem table1_cascade_of_three_interval_tail_bounds (hl : LowIntervalTailBound)
    (hm : MidIntervalTailBound) (hh : HighIntervalTailBound) :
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
  table1_cascade_of_maxStaticChartPolyWordInput (three_interval_iff_maxStatic.mp ⟨hl, hm, hh⟩)

theorem row12_of_three_interval_tail_bounds (hl : LowIntervalTailBound)
    (hm : MidIntervalTailBound) (hh : HighIntervalTailBound) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_maxStaticChartPolyWordInput (three_interval_iff_maxStatic.mp ⟨hl, hm, hh⟩)

end Paley.Higher.FinalLowMidHighConcreteEnvelopePush

end
