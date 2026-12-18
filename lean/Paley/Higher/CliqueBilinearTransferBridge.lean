/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.StaticChartPolyWordMaximization

/-!
# Clique bilinear transfer

The transfer compares three finite sums with the maximized source.
The interior and deviation entries retain the projected vectors of each triple.
The exterior entries use the clique frame with explicit interior subtractions.
The anchor and coincidence errors vanish separately.

The two-point trace separates the first centered diagonal into its quartet and
deviation parts. The degree-one source still includes mixed bilinear averages.
The comparison remains a hypothesis throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalCliqueBilinearTransferBridge

open Paley.Higher.FinalStaticChartPolyWordMaximization
open Paley.Higher.FinalChartOpenWordBridge
open Filter Finset Matrix Polynomial Topology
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

section Words

variable (S : Finset (Option K))

def frame (W : PolyWord) : ℝ :=
  normTrace (Spectral.cliqueFrame S * chartWordMat K 0 0 W.toChartWord)

def exteriorFrame (W : PolyWord) : ℝ :=
  (((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) / (S.card : ℝ) ^ 2) * frame S W

def anchored (W : Option K × Option K × Option K → PolyWord) : ℝ :=
  ((S.card : ℝ)⁻¹) ^ 3 * ∑ T ∈ Spectral.orderedTriples S,
    Spectral.cliqueChartVec S T ⬝ᵥ chartWordMat K 0 0 (W T).toChartWord *ᵥ
      Spectral.cliqueChartVec S T

def lastInterior (m : ℕ) : ℝ :=
  ((S.card : ℝ)⁻¹) ^ 3 * ∑ T ∈ (Spectral.orderedTriples S).attach,
    let v := chartIntProj S T.property *ᵥ
      ((Spectral.localX K * Spectral.localX K) *ᵥ Spectral.cliqueChartVec S T.val)
    v ⬝ᵥ chartCheb K (m + 1) *ᵥ v

def highInterior (c : ℝ) (m : ℕ) (r s : Fin 3) : ℝ :=
  anchored S fun T => .mul (extWHiIntDiagWord K S c T r)
    (.mul (.cheb (m + 1)) (extWHiIntDiagWord K S c T s))

def zeroRow (c : ℝ) (m : ℕ) : Fin 5 → ℝ :=
  Fin.cases (exteriorFrame S (extZeroZeroModeWord K S m))
    (Fin.lastCases (exteriorFrame S (extZeroFourModeWord K S m))
      fun r => anchored S fun T => extZeroWHiModeWord K S c T m r)

def lastRow (c : ℝ) (m : ℕ) : Fin 4 → ℝ :=
  Fin.lastCases (exteriorFrame S (extFourFourMainWord m) - lastInterior S m)
    fun r => anchored S fun T => extFourWHiModeWord K S c T m r

def exteriorWord (c : ℝ) (m : ℕ) : Fin 5 → Fin 5 → ℝ :=
  Fin.cases (zeroRow S c m) fun i =>
    Fin.cases (zeroRow S c m i.succ) <|
      Fin.lastCases (lastRow S c m) (fun r =>
        Fin.lastCases (lastRow S c m r.castSucc)
          fun s => exteriorFrame S (extXConjWord c m r s) - highInterior S c m r s) i

def projectedWord {d : ℕ}
    (v : ∀ T ∈ Spectral.orderedTriples S, Fin d → Spectral.localSet K → ℝ)
    (m : ℕ) (i j : Fin d) : ℝ :=
  ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
    ∑ T ∈ (Spectral.orderedTriples S).attach,
      v T.val T.property i ⬝ᵥ
        chartWordMat K 0 0 (PolyWord.cheb (m + 1)).toChartWord *ᵥ v T.val T.property j

def interiorWord (c : ℝ) (m : ℕ) (i j : Fin 4) : ℝ :=
  if i = 0 ∧ j = 0 then frame S (.cheb (m + 1))
  else projectedWord S (fun _ h => intChartVec S c h) m i j

def deviationWord (c : ℝ) :=
  projectedWord S (fun _ h => devChartVec S c h)

variable {S}
variable (hq : Fintype.card K % 4 = 1)
  (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hs : 4 ≤ S.card)

include hq hc hs in
private theorem nine : 9 ≤ Fintype.card K := by
  have ht := card_orderedTriples_real (show 3 ≤ S.card by omega)
  have h4 : (4 : ℝ) ≤ S.card := by exact_mod_cast hs
  have hp : 0 < ((Spectral.orderedTriples S).card : ℝ) := by
    rw [ht]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  obtain ⟨T, hT⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hp)
  have h := Finset.card_le_univ (chartSupp S T)
  rw [card_chartSupp hq hc hT, Fintype.card_coe] at h
  have := Spectral.four_mul_card_localSet hq
  omega

include hq hc hs in
theorem exteriorFrame_eq (W : PolyWord) :
    exteriorFrame S W = anchored S (fun _ => W) := by
  rw [exteriorFrame, frame, normTrace_cliqueFrame_mul_eq hq (nine hq hc hs),
    anchored, inv_card_cubed_eq_fac_mul_inv_orderedTriples hs, mul_assoc]

include hq in
private theorem ordinary (m : ℕ) (f g : Spectral.localSet K → ℝ) :
    ((localEmb K)ᵀ *ᵥ f) ⬝ᵥ evalOpenPath K hq [.ordinary (m + 1)] *ᵥ
        ((localEmb K)ᵀ *ᵥ g) =
      f ⬝ᵥ chartWordMat K 0 0 (PolyWord.cheb (m + 1)).toChartWord *ᵥ g := by
  rw [dotProduct_evalOpenPath_ordinary_eq hq m]
  simp only [PolyWord.toChartWord, chartWordMat_chebVertexWord, chartCheb, diagF,
    dotProduct, Matrix.mulVec_diagonal, chebUHalf, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun x _ => by ring

include hq hc hs

theorem quartet_eq (c : ℝ) (m : ℕ) (i j : Fin 4) :
    quartetChebMode S c m i j = interiorWord S c m i j := by
  unfold interiorWord
  split
  · next h =>
      rw [h.1, h.2, quartetChebMode_zero_zero_eq_evalOpenPath hq hc hs, frame,
        normTrace_cliqueFrame_mul_eq hq (nine hq hc hs)]
      simp_rw [ordinary hq]
  · rw [quartetChebMode_eq_evalOpenPath hq hc hs, projectedWord]
    simp_rw [ordinary hq]

theorem deviation_eq (c : ℝ) (m : ℕ) (i j : Fin 3) :
    deviationChebMode S c m i j = deviationWord S c m i j := by
  rw [deviationChebMode_eq_evalOpenPath hq hc hs, deviationWord, projectedWord]
  simp_rw [ordinary hq]

theorem positive_eq (c : ℝ) (m : ℕ) (i j : Fin 4) :
    extChebMode S c m i.succ j.succ = exteriorWord S c m i.succ j.succ := by
  refine Fin.lastCases ?_ (fun r => ?_) i <;> refine Fin.lastCases ?_ (fun s => ?_) j
  · simp only [exteriorWord, Fin.cases_succ, Fin.lastCases_last, lastRow]
    change extChebMode S c m 4 4 = _
    rw [extChebMode_four_four_eq_polyWord_sub_int hq hc hs 0 0 c m,
      exteriorFrame_eq hq hc hs, anchored, lastInterior,
      ← Finset.sum_attach (s := Spectral.orderedTriples S), Finset.sum_sub_distrib, mul_sub]
  · simp only [exteriorWord, Fin.cases_succ, Fin.lastCases_last, lastRow,
      Fin.lastCases_castSucc]
    exact extChebMode_four_wHi_eq_polyWord hq hc hs 0 0 c m s
  · simp only [exteriorWord, Fin.cases_succ, Fin.lastCases_castSucc, Fin.lastCases_last,
      lastRow]
    exact extChebMode_wHi_four_eq_polyWord hq hc hs 0 0 c m r
  · simp only [exteriorWord, Fin.cases_succ, Fin.lastCases_castSucc]
    rw [extChebMode_wHi_wHi_eq_X_conj_sub_diag hq hc hs 0 0 c m r s,
      exteriorFrame_eq hq hc hs, highInterior, anchored, anchored,
      Finset.sum_sub_distrib, mul_sub]

def bilinear (S : Finset (Option K)) (T : Option K × Option K × Option K)
    (W : PolyWord) : ℝ :=
  Spectral.cliqueChartVec S T ⬝ᵥ
    chartWordMat K 0 0 W.toChartWord *ᵥ Spectral.cliqueChartVec S T

theorem interior_border_zero (c : ℝ) (r : Fin 3) :
    interiorWord S c 0 0 r.succ = frame S (vertexPolyWord c r) := by
  rw [← quartet_eq hq hc hs, quartetChebMode_zero_zero_succ hs, frame,
    normTrace_cliqueFrame_mul_eq hq (nine hq hc hs)]
  congr 1
  exact sum_congr rfl fun _ hT => cliqueTripleVec_eq_polyWord hq hc hs 0 0 c hT r

theorem interior_border (c : ℝ) (m : ℕ) (r : Fin 3) :
    interiorWord S c m 0 r.succ =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ * ∑ T ∈ Spectral.orderedTriples S,
        bilinear S T (vertexPolyWord c r) * bilinear S T (.cheb (m + 1)) := by
  rw [← quartet_eq hq hc hs, quartetChebMode_zero_succ_eq_evalOpenPath hq hc hs]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  rw [cliqueTripleVec_eq_polyWord hq hc hs 0 0 c hT r, ordinary hq]
  rfl

/-- A product of three bilinear forms on the same triple, with its deviation removed. -/
theorem interior_body (c : ℝ) (m : ℕ) (r s : Fin 3) :
    interiorWord S c m r.succ s.succ =
      ((Spectral.orderedTriples S).card : ℝ)⁻¹ *
        (∑ T ∈ Spectral.orderedTriples S,
          bilinear S T (vertexPolyWord c r) * bilinear S T (vertexPolyWord c s) *
            bilinear S T (.cheb (m + 1))) - deviationWord S c m r s := by
  rw [eq_sub_iff_add_eq, ← quartet_eq hq hc hs, ← deviation_eq hq hc hs,
    quartetChebMode_add_dev_eq_evalOpenPath hq hc hs]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  rw [cliqueTripleVec_eq_polyWord hq hc hs 0 0 c hT r,
    cliqueTripleVec_eq_polyWord hq hc hs 0 0 c hT s, ordinary hq]
  rfl

end Words

section Bounds

variable {q : ℕ} [Fact q.Prime] {S : Finset (Option (ZMod q))}
  (hp : q % 4 = 1) (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod q) x y = 1)
  (hs : 4 ≤ S.card)

def anchorCost (c : ℝ) (m : ℕ) (n : ℝ) : ℝ :=
  ((m : ℝ) + 1) * ((3 + 2 * cliqueM c) / Real.sqrt n + 21 / (4 * n))

include hp hc hs in
theorem exterior_error (c : ℝ) (m : ℕ) (i j : Fin 5) :
    |extChebMode S c m i j - exteriorWord S c m i j| ≤ anchorCost c m S.card := by
  have hq : Fintype.card (ZMod q) % 4 = 1 := by simpa [ZMod.card]
  have hm := cliqueM_nonneg c
  have hz : ∀ b, |extChebMode S c m 0 b - zeroRow S c m b| ≤ anchorCost c m S.card := by
    intro b
    refine Fin.cases ?_ (fun t => ?_) b
    · simp only [zeroRow, Fin.cases_zero, exteriorFrame_eq hq hc hs]
      refine (abs_extChebMode_zero_zero_sub_polyWord_le hp hc hs 0 0 c m).trans ?_
      unfold anchorCost
      gcongr
      linarith
    · refine Fin.lastCases ?_ (fun r => ?_) t
      · simp only [zeroRow, Fin.cases_succ, Fin.lastCases_last, exteriorFrame_eq hq hc hs]
        refine (abs_extChebMode_zero_four_sub_polyWord_le hp hc hs 0 0 c m).trans ?_
        unfold anchorCost
        rw [mul_comm (3 / 2 : ℝ), mul_div_assoc]
        gcongr
        exact le_add_of_le_of_nonneg (by gcongr; linarith) (by positivity)
      · simp only [zeroRow, Fin.cases_succ, Fin.lastCases_castSucc]
        refine (abs_extChebMode_zero_wHi_sub_polyWord_le hp hc hs 0 0 c m r).trans ?_
        unfold anchorCost
        rw [mul_comm (3 / 2 : ℝ), mul_assoc, mul_div_assoc]
        gcongr
        exact le_add_of_le_of_nonneg (by gcongr; linarith) (by positivity)
  refine Fin.cases (hz j) (fun r => ?_) i
  refine Fin.cases ?_ (fun s => ?_) j
  · rw [extChebMode_symm]
    exact hz r.succ
  · rw [positive_eq hq hc hs, sub_self, abs_zero]
    unfold anchorCost
    positivity

def contract {d : ℕ} (C : ChebMat d) (f : ℕ → Fin d → Fin d → ℝ) : ℝ :=
  ∑ m ∈ range (C.deg + 1), ∑ i, ∑ j, C.coeff m i j * f m i j

def budget {d : ℕ} (C : ChebMat d) (B : ℝ) : ℝ :=
  ∑ m ∈ range (C.deg + 1), ∑ i, ∑ j, |C.coeff m i j| * (((m : ℝ) + 1) * B)

theorem abs_contract_le {d : ℕ} (C : ChebMat d) {f : ℕ → Fin d → Fin d → ℝ}
    {B : ℝ} (h : ∀ m i j, |f m i j| ≤ ((m : ℝ) + 1) * B) :
    |contract C f| ≤ budget C B := by
  unfold contract budget
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m _ => ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h m i j) (abs_nonneg _)

variable (I : ChebMat 4) (D : ChebMat 3) (E : ChebMat 5)

def wordEnergy (S : Finset (Option K)) (c : ℝ) : ℝ :=
  contract I (interiorWord S c) + contract D (deviationWord S c) +
    contract E (exteriorWord S c)

def anchorError (S : Finset (Option K)) (c : ℝ) : ℝ :=
  contract E (fun m i j => extChebMode S c m i j - exteriorWord S c m i j)

include hp hc hs

theorem chartOpEnergy_split (β₀ β₁ c : ℝ) :
    chartOpEnergy β₀ β₁ I D E S c =
      wordEnergy I D E S c + anchorError E S c - extCoincEnergy E S := by
  have hq : Fintype.card (ZMod q) % 4 = 1 := by simpa [ZMod.card]
  rw [eq_sub_iff_add_eq, ← chebChartEnergy_eq_chartOpEnergy_add hq hc hs,
    chebChartEnergy_eq_blocks, interiorChebEnergy_eq_modes, deviationChebEnergy_eq_modes,
    exteriorChebEnergy_eq_modes]
  simp only [wordEnergy, anchorError, contract, quartet_eq hq hc hs, deviation_eq hq hc hs,
    mul_sub, sum_sub_distrib]
  ring

theorem abs_chartOpEnergy_le (β₀ β₁ c : ℝ) :
    |chartOpEnergy β₀ β₁ I D E S c| ≤
      budget I ((1 + cliqueM c) ^ 2) + budget D (4 * cliqueM c ^ 2) +
        budget E ((1 + cliqueM c) ^ 2) + 3 * chebZeroZeroNorm E / 4 := by
  have hq : Fintype.card (ZMod q) % 4 = 1 := by simpa [ZMod.card]
  rw [eq_sub_of_add_eq (chebChartEnergy_eq_chartOpEnergy_add hq hc hs β₀ β₁ I D E c).symm,
    chebChartEnergy_eq_blocks, interiorChebEnergy_eq_modes, deviationChebEnergy_eq_modes,
    exteriorChebEnergy_eq_modes]
  refine (abs_sub ..).trans (add_le_add ?_ ((abs_extCoincEnergy_le hp hs E).trans ?_))
  · exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add (abs_contract_le I (abs_quartetChebMode_le hp hs c))
        (abs_contract_le D (abs_deviationChebMode_le hp hs c))))
      (abs_contract_le E (abs_extChebMode_le hp hc hs c)))
  · have := chebZeroZeroNorm_nonneg E
    gcongr
    exact_mod_cast hs

end Bounds

variable (tr : StrictConvergentPrimeCliqueTraces a H)

private theorem four (k : ℕ) : 4 ≤ (tr.seq.S k).card := by
  have := tr.seq.card_ge_five k
  omega

theorem anchor_tendsto (c : ℝ) (m : ℕ) (i j : Fin 5) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      extChebMode (tr.seq.S k) c m i j - exteriorWord (tr.seq.S k) c m i j)
      atTop (𝓝 0) := by
  have hn := tr.seq.card_real_tendsto
  have hx := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn)
  have hy := tendsto_inv_atTop_zero.comp hn
  have h := ((hx.const_mul (3 + 2 * cliqueM c)).add (hy.const_mul (21 / 4 : ℝ))).const_mul
    ((m : ℝ) + 1)
  simp only [mul_zero, add_zero] at h
  refine squeeze_zero_norm (a := fun k => anchorCost c m (tr.seq.S k).card) (fun k => ?_)
    (h.congr fun k => by simp [anchorCost, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm])
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  rw [Real.norm_eq_abs]
  exact exterior_error (tr.seq.mod_four k) (tr.seq.clique k) (four tr k) c m i j

theorem anchorError_tendsto (E : ChebMat 5) (c : ℝ) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      anchorError E (tr.seq.S k) c) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (range (E.deg + 1)) fun m _ =>
    tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
      (anchor_tendsto tr c m i j).const_mul (E.coeff m i j)
  simp only [mul_zero, sum_const_zero] at h
  exact h

private lemma mega9Lift_zero (y : Fin 3 → ℝ) : mega9Lift y 0 = 1 := rfl

theorem quartet_one_tendsto :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      quartetChebMode (tr.seq.S k) a.q.c 1 0 0)
      atTop (𝓝 ((a.q.c : ℝ) + tr.m 1 / a.q.c)) := by
  refine (quartetMean_tendsto tr.toConvergent.ext tr.c_pos).congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  change quartetMean (tr.seq.S k) (Quartet.quartetV (ZMod (tr.seq.p k))) = _
  simp only [quartetChebMode, chebUHalf_one, mega9Lift_zero, mul_one, quartetWeight,
    quartetVal, ← Finset.mul_sum, quartetMean, div_eq_inv_mul]
  congr 1
  exact (Finset.sum_coe_sort _ _).symm

theorem quartet_two_tendsto :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      quartetChebMode (tr.seq.S k) a.q.c 2 0 0)
      atTop (𝓝 (tr.m 56 + 2 * tr.m 1 + (a.q.c : ℝ) ^ 2 - 1)) := by
  have hv : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      quartetMeanSq (tr.seq.S k)) atTop (𝓝 (tr.v 0)) := tendsto_pi_nhds.mp tr.raw_tendsto 0
  have he : tr.m 56 + 2 * tr.m 1 + (a.q.c : ℝ) ^ 2 = tr.v 0 := by
    change tr.v 0 - 2 * tr.v 1 - (a.q.c : ℝ) ^ 2 + 2 * tr.v 1 + _ = _
    ring
  rw [he]
  refine (hv.sub_const 1).congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  simp only [quartetChebMode, chebUHalf_two, mega9Lift_zero, mul_one, mul_sub,
    sum_sub_distrib, quartetWeight_sum (four tr k)]
  simp only [quartetMeanSq, expect_eq_sum_div_card, div_eq_inv_mul, quartetWeight,
    quartetVal, ← Finset.mul_sum]
  congr 2
  exact (Finset.sum_coe_sort _ _).symm

def CliquePolyWordTransferBound (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : StrictConvergentPrimeCliqueTraces a H) : Prop :=
  ∀ ε > 0,
    ∃ (C_I : ChebMat 4) (C_D : ChebMat 3) (C_E : ChebMat 5),
      C_I.IsSymm ∧ C_D.IsSymm ∧ C_E.IsSymm ∧
      IsChebUpperEnvelope (combinedInteriorMat p) C_I ∧
      IsChebUpperEnvelope (combinedDeviationMat p) C_D ∧
      IsChebUpperEnvelope (combinedExteriorMat p) C_E ∧
      ∀ᶠ k in atTop,
        have : Fact (tr.seq.p k).Prime := tr.seq.prime k
        wordEnergy C_I C_D C_E (tr.seq.S k) (a.q.c : ℝ) ≤
          maxStaticSourceRHS p tr + ε

theorem transfer_iff_combined :
    CliquePolyWordTransferBound a p H tr ↔ CombinedChartPolyWordBound a p H tr := by
  constructor
  · intro h ε hε
    obtain ⟨I, D, E, si, sd, se, hi, hd, he, hu⟩ := h (ε / 2) (half_pos hε)
    refine ⟨I, D, E, si, sd, se, hi, hd, he, ?_⟩
    have ht := (anchorError_tendsto tr E a.q.c).sub (extCoincEnergy_tendsto_zero tr E)
    rw [sub_zero] at ht
    filter_upwards [hu, ht.eventually (gt_mem_nhds (half_pos hε))] with k hk herr
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    dsimp only at hk herr ⊢
    rw [chartOpEnergy_split (tr.seq.mod_four k) (tr.seq.clique k) (four tr k)]
    linarith only [hk, herr]
  · intro h ε hε
    obtain ⟨I, D, E, si, sd, se, hi, hd, he, hu⟩ := h (ε / 2) (half_pos hε)
    refine ⟨I, D, E, si, sd, se, hi, hd, he, ?_⟩
    have ht := (extCoincEnergy_tendsto_zero tr E).sub (anchorError_tendsto tr E a.q.c)
    rw [sub_zero] at ht
    filter_upwards [hu, ht.eventually (gt_mem_nhds (half_pos hε))] with k hk herr
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    dsimp only at hk herr ⊢
    rw [chartOpEnergy_split (tr.seq.mod_four k) (tr.seq.clique k) (four tr k)] at hk
    linarith only [hk, herr]

theorem transfer_iff_maxStatic :
    CliquePolyWordTransferBound a p H tr ↔ MaxStaticChartPolyWordBound a p H tr :=
  (transfer_iff_combined tr).trans (maxStaticChartPolyWordBound_iff_combined tr).symm

structure FinalCliquePolyWordTransferInput : Prop where
  low : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H),
    H ∈ Set.Icc 0 (161 / 100000) →
    CliquePolyWordTransferBound FinalAssembly.low finalLow H tr
  mid : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H),
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    CliquePolyWordTransferBound FinalAssembly.mid finalMid H tr
  high : ∀ {Hr : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high Hr),
    6 / 1000 ≤ Hr →
    CliquePolyWordTransferBound FinalAssembly.high finalHigh Hr tr

theorem finalCliquePolyWordTransferInput_iff_maxStatic :
    FinalCliquePolyWordTransferInput ↔ FinalMaxStaticChartPolyWordInput := by
  constructor
  · intro h
    exact ⟨fun t ht => (transfer_iff_maxStatic t).mp (h.low t ht),
      fun t ht => (transfer_iff_maxStatic t).mp (h.mid t ht),
      fun t ht => (transfer_iff_maxStatic t).mp (h.high t ht)⟩
  · intro h
    exact ⟨fun t ht => (transfer_iff_maxStatic t).mpr (h.low t ht),
      fun t ht => (transfer_iff_maxStatic t).mpr (h.mid t ht),
      fun t ht => (transfer_iff_maxStatic t).mpr (h.high t ht)⟩

theorem transfer_iff_not_limitingCliqueLaw :
    FinalCliquePolyWordTransferInput ↔
      (∀ H : ℝ, ¬ LimitingCliqueLaw (59395 / 100000) H) ∧
      (∀ H : ℝ, 6 / 1000 ≤ H → ¬ LimitingCliqueLaw (59380 / 100000) H) :=
  finalCliquePolyWordTransferInput_iff_maxStatic.trans
    finalMaxStaticChartPolyWordInput_iff_not_limitingCliqueLaw

theorem cliqueBound_c59395_of_transfer (h : FinalCliquePolyWordTransferInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_maxStaticChartPolyWordInput
    (finalCliquePolyWordTransferInput_iff_maxStatic.mp h)

theorem main_of_transfer (h : FinalCliquePolyWordTransferInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_maxStaticChartPolyWordInput
    (finalCliquePolyWordTransferInput_iff_maxStatic.mp h)

theorem table1_cascade_of_transfer (h : FinalCliquePolyWordTransferInput) :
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
  table1_cascade_of_maxStaticChartPolyWordInput
    (finalCliquePolyWordTransferInput_iff_maxStatic.mp h)

theorem row12_of_transfer (h : FinalCliquePolyWordTransferInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_maxStaticChartPolyWordInput
    (finalCliquePolyWordTransferInput_iff_maxStatic.mp h)

section Low

variable {S : Finset (Option K)}

private theorem mean_face (hs : 4 ≤ S.card) (c : ℝ) (r : Fin 3) :
    quartetChebMode S c 0 0 r.succ =
      ∑ q : quartetIndex S, quartetWeight S q * vertexPolyVec c (quartetVal q) r := by
  rw [quartetChebMode_zero_zero_succ hs, ← sum_quartet_of_triple hs
    (fun x y z => cliqueTripleVec S c x y z r)]
  have h := sum_quartet_lagrange_eq_zero hs c r 0
  simp only [mega9Lift_zero, mul_one, mul_sub, sum_sub_distrib] at h
  exact (sub_eq_zero.mp h).symm

private theorem centered (hs : 4 ≤ S.card) (c : ℝ) :
    quartetChebMode S c 0 0 1 = quartetChebMode S c 1 0 0 - c := by
  erw [mean_face hs c 0]
  have h := quartetWeight_sum hs
  simp only [quartetChebMode, mega9Lift_zero, mul_one, chebUHalf_one]
  change ∑ q : quartetIndex S, quartetWeight S q * (quartetVal q - c) = _
  rw [show (∑ q : quartetIndex S, quartetWeight S q * (quartetVal q - c)) =
      (∑ q : quartetIndex S, quartetWeight S q * quartetVal q) -
        (∑ q : quartetIndex S, quartetWeight S q) * c by
          simp only [mul_sub, sum_sub_distrib, sum_mul], h, one_mul]

theorem quartet_centered_tendsto :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      quartetChebMode (tr.seq.S k) a.q.c 0 0 1)
      atTop (𝓝 (tr.m 1 / a.q.c)) := by
  have h := (quartet_one_tendsto tr).sub_const (a.q.c : ℝ)
  rw [add_sub_cancel_left] at h
  exact h.congr fun k => by
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    exact (centered (four tr k) _).symm

theorem quartet_quadratic_tendsto :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      quartetChebMode (tr.seq.S k) a.q.c 0 0 2)
      atTop (𝓝 (tr.m 56 + 2 * tr.m 1 + (a.q.c : ℝ) ^ 2 - 1)) := by
  refine (quartet_two_tendsto tr).congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  erw [mean_face (four tr k) _ 1]
  simp only [quartetChebMode, chebUHalf_two, mega9Lift_zero, mul_one]
  rfl

private theorem centered_product (hs : 4 ≤ S.card) (c : ℝ) :
    (∑ q : quartetIndex S, quartetWeight S q *
      ((quartetVal q - c) * quadZ₁ (cliqueTripleVec S c) q 0)) =
    ∑ q : quartetIndex S, quartetWeight S q * (quadZ₁ (cliqueTripleVec S c) q 0) ^ 2 := by
  have h := sum_quartet_lagrange_eq_zero hs c 0 1
  change ∑ q : quartetIndex S, quartetWeight S q *
    (quartetVal q - c - quadZ₁ (cliqueTripleVec S c) q 0) *
      quadZ₁ (cliqueTripleVec S c) q 0 = 0 at h
  simp only [mul_sub, sub_mul, sum_sub_distrib, mul_assoc] at h
  simpa only [sq, sub_mul, mul_sub, sum_sub_distrib] using sub_eq_zero.mp h

theorem quartet_linear_cross_tendsto :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      quartetChebMode (tr.seq.S k) a.q.c 1 0 1)
      atTop (𝓝 (tr.m 2 + tr.m 1)) := by
  let c := (a.q.c : ℝ)
  have h := (cliqueChart_tendsto tr).add ((quartet_centered_tendsto tr).mul_const c)
  rw [div_mul_cancel₀ _ tr.c_pos.ne'] at h
  refine h.congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  erw [← centered_product (four tr k), quartetChebMode_zero_succ_eq_tripleAvg (four tr k) _ 1 0,
    ← sum_quartet_val_mul_triple (four tr k) (chebUHalf 1)
      (fun x y z => cliqueTripleVec (tr.seq.S k) c x y z 0),
    quartetChebMode_zero_zero_succ (four tr k) _ 0,
    ← sum_quartet_of_triple (four tr k) (fun x y z => cliqueTripleVec (tr.seq.S k) c x y z 0),
    sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [chebUHalf_one]
  simp only [quadZ₁, tripleFace, Matrix.cons_val_zero]
  dsimp [c]
  ring

theorem exterior_centered_tendsto :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      extChebMode (tr.seq.S k) a.q.c 0 0 1)
      atTop (𝓝 ((1 - (a.q.c : ℝ) ^ 2) / 4 * (tr.m 1 / a.q.c) +
        3 * (a.q.c : ℝ) / 4 * tr.m 2)) := by
  let c := (a.q.c : ℝ)
  have h := (ext_w0_mul_wHi_sub_interior_tendsto_zero tr 0).add
    (((quartet_centered_tendsto tr).const_mul ((1 - c ^ 2) / 4)).add
      ((cliqueChart_tendsto tr).const_mul (3 * c / 4)))
  rw [zero_add] at h
  refine h.congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  dsimp only [c]
  erw [mean_face (four tr k) _ 0, centered_product (four tr k), sub_add_cancel]
  simp only [extChebMode, chebUHalf_zero, one_mul]
  rfl

end Low

section Pair

variable {S : Finset (Option K)}

private def face (S : Finset (Option K)) (c : ℝ) (i j x : Option K) :=
  tripleAvg S (fun t => t - c) i j x

private theorem pair_face (c : ℝ) {i j : S} (hij : i ≠ j) :
    ∑ x ∈ (S.erase i).erase j, face S c i j x =
      ((S.card : ℝ) - 3)⁻¹ * pairSum S c i j := by
  rw [pairSum_eq S c hij, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold face tripleAvg
  rw [← sum_filter, show ((S.erase i).erase j).filter (fun y => x ≠ y) =
    ((S.erase i).erase j).erase x by ext; simp [and_comm, ne_comm]]

omit [Field K] [Fintype K] in
private theorem off_diag (A : Finset (Option K)) (s : Option K → ℝ) :
    ∑ t ∈ orderedPairs A, s t.1 ^ 2 =
      ((A.card : ℝ) - 1) * ∑ x ∈ A, s x ^ 2 := by
  rw [orderedPairs, sum_filter, sum_product, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter, show A.filter (fun y => x ≠ y) = A.erase x by
    ext y; simp [ne_comm, and_comm]]
  dsimp only
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hx,
    Nat.cast_sub (card_pos.mpr ⟨x, hx⟩), Nat.cast_one]

omit [Field K] [Fintype K] in
private theorem pair_group (S : Finset (Option K)) (f : Option K → Option K → Option K → ℝ)
    (g : ℝ → ℝ → ℝ) :
    ∑ q : quartetIndex S, g (f q.val.2.2.1 q.val.2.2.2 q.val.2.1)
      (f q.val.2.2.1 q.val.2.2.2 q.val.1) =
    ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ t ∈ orderedPairs ((S.erase i).erase j),
      g (f i j t.1) (f i j t.2) := by
  simp_rw [← sum_orderedTriples_sigma _ (fun j t => g (f _ j t.1) (f _ j t.2))]
  rw [← sum_orderedQuadruples_sigma S (fun i t => g (f i t.1 t.2.1) (f i t.1 t.2.2))]
  rw [Finset.sum_coe_sort (Quartet.orderedQuadruples S)
    (fun q => g (f q.2.2.1 q.2.2.2 q.2.1) (f q.2.2.1 q.2.2.2 q.1))]
  refine sum_bij' (fun q _ => (q.2.2.1, q.2.2.2, q.2.1, q.1))
    (fun q _ => (q.2.2.2, q.2.2.1, q.1, q.2.1)) ?_ ?_ (by intros; rfl)
      (by intros; rfl) (by intros; rfl)
  all_goals
    intro q hq
    simp only [Quartet.orderedQuadruples, mem_filter, mem_product] at hq ⊢
    grind

private def crossFace (S : Finset (Option K)) (c : ℝ) :=
  ∑ q : quartetIndex S, quartetWeight S q *
    (quadZ₁ (cliqueTripleVec S c) q 0 * quadZ₂ (cliqueTripleVec S c) q 0)

private theorem pair_modes (S : Finset (Option K)) (c : ℝ) :
    3 * quartetChebMode S c 0 1 1 - deviationChebMode S c 0 0 0 = 3 * crossFace S c := by
  let p := { finalLow with
    P0 := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
    P1 := 0 }
  have he (t : ℝ) (x y : Fin 3 → ℝ) : mega9Pair p t x y = x 0 * y 0 := by
    simp [mega9Pair, mega9P, p, dotProduct, mulVec, Fin.sum_univ_succ]
  have h := sum_quartet_pair_eq p S (cliqueTripleVec_symm S c)
  simp only [he] at h
  simp only [quartetChebMode, deviationChebMode, chebUHalf_zero, one_mul]
  exact h

private theorem sum_face_pairs (hs : 4 ≤ S.card) (c : ℝ) :
    let n := (S.card : ℝ)
    (∑ q : quartetIndex S,
      (quadZ₁ (cliqueTripleVec S c) q 0 * quadZ₂ (cliqueTripleVec S c) q 0 +
        (n - 3)⁻¹ * (quadZ₁ (cliqueTripleVec S c) q 0) ^ 2)) =
      ∑ i : S, ∑ j : S, ((n - 3)⁻¹ * pairSum S c i j) ^ 2 := by
  intro n
  have hn : (4 : ℝ) ≤ n := by unfold n; exact_mod_cast hs
  have h3 : n - 3 ≠ 0 := by linarith
  have hf (x y z : Option K) : cliqueTripleVec S c x y z 0 = face S c y z x := by
    rw [← (cliqueTripleVec_symm S c).1 x y z, ← (cliqueTripleVec_symm S c).2 y x z]
    rfl
  change (∑ q : quartetIndex S,
    (cliqueTripleVec S c q.val.2.1 q.val.2.2.1 q.val.2.2.2 0 *
      cliqueTripleVec S c q.val.1 q.val.2.2.1 q.val.2.2.2 0 +
      (n - 3)⁻¹ * (cliqueTripleVec S c q.val.2.1 q.val.2.2.1 q.val.2.2.2 0) ^ 2)) = _
  simp_rw [hf]
  rw [pair_group S (face S c) (fun x y => x * y + (n - 3)⁻¹ * x ^ 2),
    ← Finset.sum_coe_sort S]
  refine sum_congr rfl fun i _ => ?_
  rw [show S.erase i.val = S.filter (fun y => y ≠ i.val) by ext; simp [and_comm],
    sum_filter, ← Finset.sum_coe_sort S]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp [pairSum_self]
  have hji : j.val ≠ i.val := fun he => h (Subtype.ext he.symm)
  rw [ite_eq_left hji, sum_add_distrib, sum_orderedPairs_mul _ (face S c i j),
    ← mul_sum, off_diag _ (face S c i j),
    show S.filter (fun y => y ≠ i.val) = S.erase i.val by ext; simp [and_comm], pair_face c h]
  have he : (((S.erase i).erase j).card : ℝ) - 1 = n - 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hji, j.property⟩), card_erase_of_mem i.property,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    unfold n
    ring
  rw [he, ← mul_assoc, inv_mul_cancel₀ h3, one_mul, sub_add_cancel]

private theorem crossFace_eq (hs : 4 ≤ S.card) (c : ℝ) :
    let n := (S.card : ℝ)
    crossFace S c = shareMoment (quartetFun S c) 2 /
      (collisionFactor n * (1 - 3 * n⁻¹) ^ 2) -
      (n - 3)⁻¹ * ∑ q : quartetIndex S,
        quartetWeight S q * (quadZ₁ (cliqueTripleVec S c) q 0) ^ 2 := by
  intro n
  have hn : (4 : ℝ) ≤ n := by unfold n; exact_mod_cast hs
  have h0 : n ≠ 0 := by linarith
  have h3 : n - 3 ≠ 0 := by linarith
  have hne := card_pos.mp (show 0 < S.card by omega)
  rw [eq_sub_iff_add_eq, shareMoment_two_quartetFun hne, condMoment_01_quartetFun hne,
    crossFace]
  simp only [quartetWeight, ← mul_sum, card_orderedQuadruples_eq]
  rw [mul_left_comm (n - 3)⁻¹, ← mul_add, mul_sum, ← sum_add_distrib,
    sum_face_pairs hs c]
  simp only [mul_pow, ← mul_sum]
  change (fall4 n)⁻¹ * (((n - 3)⁻¹) ^ 2 * _) =
    (n ^ 2)⁻¹ * (((n ^ 2)⁻¹) ^ 2 * _) / _
  rw [show 1 - 3 * n⁻¹ = (n - 3) / n by field_simp, collisionFactor]
  have hf : fall4 n ≠ 0 := by
    unfold fall4
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h0 (by linarith)) (by linarith)) h3
  field_simp

private theorem crossFace_tendsto :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      crossFace (tr.seq.S k) a.q.c) atTop (𝓝 (tr.m 8)) := by
  have hx : Tendsto (fun k => ((tr.seq.S k).card : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tr.seq.card_real_tendsto
  have hy : Tendsto (fun k => (((tr.seq.S k).card : ℝ) - 3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-3 : ℝ) tr.seq.card_real_tendsto)
  have hd := (collisionFactor_tendsto tr.toConvergent.ext).mul
    (((hx.const_mul 3).const_sub 1).pow 2)
  simp only [mul_zero, sub_zero, one_pow, mul_one] at hd
  have h := ((shareMoment_two_tendsto tr.toConvergent.ext tr.c_pos).div hd one_ne_zero).sub
    (hy.mul (cliqueChart_tendsto tr))
  rw [div_one, zero_mul, sub_zero] at h
  refine h.congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  exact (crossFace_eq (four tr k) _).symm

theorem quartet_diagonal_tendsto :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      quartetChebMode (tr.seq.S k) a.q.c 0 1 1) atTop (𝓝 ((tr.m 2 + 3 * tr.m 8) / 4)) := by
  refine (((quartetChebMode_zero_one_one_add_dev_zero_tendsto tr).add
    ((crossFace_tendsto tr).const_mul 3)).div_const 4).congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  dsimp only
  linarith only [pair_modes (tr.seq.S k) a.q.c]

theorem deviation_diagonal_tendsto :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      deviationChebMode (tr.seq.S k) a.q.c 0 0 0) atTop (𝓝 (3 * (tr.m 2 - tr.m 8) / 4)) := by
  have h := (quartetChebMode_zero_one_one_add_dev_zero_tendsto tr).sub
    (quartet_diagonal_tendsto tr)
  rw [show tr.m 2 - (tr.m 2 + 3 * tr.m 8) / 4 = 3 * (tr.m 2 - tr.m 8) / 4 by ring] at h
  exact h.congr fun _ => add_sub_cancel_left _ _

end Pair

/-- The first diagonal pair accounts for the two-point trace in the source. -/
def rhsDiagonal (p : Mega9OuterParams) (S : Finset (Option K)) (c : ℝ) : ℝ :=
  (rhsChebI p).coeff 0 1 1 * interiorWord S c 0 1 1 +
    (rhsChebD p).coeff 0 0 0 * deviationWord S c 0 0 0

theorem rhsDiagonal_tendsto (p : Mega9OuterParams) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      rhsDiagonal p (tr.seq.S k) a.q.c) atTop (𝓝 (3 * p.P0 0 0 * tr.m 8)) := by
  have h := ((quartet_diagonal_tendsto tr).const_mul ((rhsChebI p).coeff 0 1 1)).add
    ((deviation_diagonal_tendsto tr).const_mul ((rhsChebD p).coeff 0 0 0))
  have hi : (rhsChebI p).coeff 0 1 1 = 3 * p.P0 0 0 := by
    change (symmSquare ((3 : ℝ) • p.P0 - feeBlock3 p)) 0 0 = _
    simp [symmSquare, feeBlock3]
    ring
  have hd : (rhsChebD p).coeff 0 0 0 = -p.P0 0 0 := by
    simp [rhsChebD, symmSquare, feeBlock3]
    ring
  have he : (rhsChebI p).coeff 0 1 1 * ((tr.m 2 + 3 * tr.m 8) / 4) +
      (rhsChebD p).coeff 0 0 0 * (3 * (tr.m 2 - tr.m 8) / 4) = 3 * p.P0 0 0 * tr.m 8 := by
    rw [hi, hd]
    ring
  rw [he] at h
  refine h.congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  have hq : Fintype.card (ZMod (tr.seq.p k)) % 4 = 1 := by
    simpa [ZMod.card] using tr.seq.mod_four k
  dsimp only [rhsDiagonal]
  rw [quartet_eq hq (tr.seq.clique k) (four tr k), deviation_eq hq (tr.seq.clique k) (four tr k)]

def degreeCost {d : ℕ} (C : ChebMat d) (f : ℕ → Fin d → Fin d → ℝ) (m : ℕ) :=
  ∑ i, ∑ j, C.coeff m i j * f m i j

/-- All degree-zero and degree-one source terms, including the exchange border. -/
theorem rhs_low (p : Mega9OuterParams) (I : ℕ → Fin 4 → Fin 4 → ℝ)
    (D : ℕ → Fin 3 → Fin 3 → ℝ) (E : ℕ → Fin 5 → Fin 5 → ℝ) :
    degreeCost (rhsChebI p) I 0 + degreeCost (rhsChebI p) I 1 +
      degreeCost (rhsChebD p) D 0 + degreeCost (rhsChebD p) D 1 +
      degreeCost (rhsChebE p) E 0 + degreeCost (rhsChebE p) E 1 =
    (∑ i, ∑ j, symmSquare ((3 : ℝ) • p.P0 - feeBlock3 p) i j * I 0 i.succ j.succ) +
    (∑ i, ∑ j, symmSquare ((3 : ℝ) • p.P1) i j * I 1 i.succ j.succ) +
    (∑ i, ∑ j, symmSquare (-p.P0 - feeBlock3 p) i j * D 0 i j) +
    (∑ i, ∑ j, symmSquare (-p.P1) i j * D 1 i j) +
    ∑ i, ∑ j, border5 0 (p.exchange 0) (p.exchangeLast 0) i j * E 1 i j := by
  have hl (M : Square 3) (m : ℕ) :
      (∑ i, ∑ j, lift3to4 M i j * I m i j) = ∑ i, ∑ j, M i j * I m i.succ j.succ := by
    rw [Fin.sum_univ_succ]
    simp only [lift3to4, Matrix.of_apply, Fin.cases_zero, zero_mul, sum_const_zero, zero_add,
      Fin.cases_succ]
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp
  simp only [degreeCost, rhsChebI, rhsChebD, rhsChebE, hl, Matrix.zero_apply, zero_mul,
    sum_const_zero, add_zero]

theorem shifted_transfer_iff :
    CliquePolyWordTransferBound a p H tr ↔
    ∀ ε > 0, ∃ (I : ChebMat 4) (D : ChebMat 3) (E : ChebMat 5),
      I.IsSymm ∧ D.IsSymm ∧ E.IsSymm ∧
      IsChebUpperEnvelope (mega9InteriorMat p) I ∧
      IsChebUpperEnvelope (mega9DeviationMat p) D ∧
      IsChebUpperEnvelope (mega9ExteriorMat p) E ∧
      ∀ᶠ k in atTop,
        have : Fact (tr.seq.p k).Prime := tr.seq.prime k
        wordEnergy (chebMatAdd I (rhsChebI p)) (chebMatAdd D (rhsChebD p))
          (chebMatAdd E (rhsChebE p)) (tr.seq.S k) a.q.c -
          rhsDiagonal p (tr.seq.S k) a.q.c ≤
            maxStaticSourceRHS p tr - 3 * p.P0 0 0 * tr.m 8 + ε := by
  rw [transfer_iff_maxStatic]
  constructor <;> intro h ε hε <;>
    obtain ⟨I, D, E, si, sd, se, hi, hd, he, hu⟩ := h (ε / 2) (half_pos hε) <;>
    refine ⟨I, D, E, si, sd, se, hi, hd, he, ?_⟩
  all_goals
    let F := chebMatAdd E (rhsChebE p)
    have ht := ((rhsDiagonal_tendsto tr p).add (anchorError_tendsto tr F a.q.c)).sub
      (extCoincEnergy_tendsto_zero tr F)
    rw [add_zero, sub_zero] at ht
    filter_upwards [hu, (Metric.tendsto_nhds.mp ht _ (half_pos hε))] with k hk herr
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    rw [Real.dist_eq, abs_lt] at herr
    dsimp only [F] at hk herr ⊢
    first
    | rw [chartOpEnergy_split (tr.seq.mod_four k) (tr.seq.clique k) (four tr k)] at hk
    | rw [chartOpEnergy_split (tr.seq.mod_four k) (tr.seq.clique k) (four tr k)]
    linarith only [hk, herr.1, herr.2]

open Paley.FreeProb.Row5DetAndAltOpenPaths
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics

/-- The remainder is tested against the same clique frame as the open combination. -/
theorem frame_openCombo (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) (W : PolyWord) :
    ∃ (L : OpenCombo) (R : Matrix Kˣ Kˣ ℝ),
      ComboBound (fun _ => True) L (W.weight 0 0) W.cplx ∧ RemBound R (W.rem 0 0) ∧
      frame S W = normTrace (Spectral.cliqueFrame S * localRestrict (evalCombo K hq L)) +
        normTrace (Spectral.cliqueFrame S * localRestrict R) := by
  obtain ⟨L, hL, hb, _⟩ := PolyWord.exists_localOpenLift 0 0 hq W
  refine ⟨L, _, hb, hL.1, ?_⟩
  rw [← normTrace_add', ← Matrix.mul_add]
  have he (M N : Matrix Kˣ Kˣ ℝ) :
      localRestrict M + localRestrict (N - M) = localRestrict N := by
    simp only [localRestrict, Matrix.mul_sub, Matrix.sub_mul, add_sub_cancel]
  rw [he, localRestrict_localTorusExt, frame]

/-- Both mixed rows use this formula, with left word the anchor or the square of the edge. -/
theorem mixed_split (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hs : 4 ≤ S.card)
    (A : PolyWord) (c : ℝ) (m : ℕ) (r : Fin 3) :
    anchored S (fun T => .mul A (.mul (.cheb (m + 1)) (extWHiOpWord K S c T r))) =
      exteriorFrame S (.mul A (.mul (.cheb (m + 1)) (.mul .edge (vertexPolyWord c r)))) -
      anchored S (fun T => .mul A (.mul (.cheb (m + 1)) (extWHiIntDiagWord K S c T r))) := by
  rw [exteriorFrame_eq hq hc hs, anchored, anchored, anchored, ← mul_sub,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun T _ => ?_
  rw [← dotProduct_sub, ← Matrix.sub_mulVec]
  simp only [extWHiOpWord, extWHiIntDiagWord, PolyWord.toChartWord, map_mul, map_add,
    chartWordMat_pwSmul, chartWordMat_algebraMap, neg_smul, ← Matrix.mul_sub]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg, smul_mul_assoc, one_mul, mul_smul]

theorem abs_exteriorWord_le {q : ℕ} [Fact q.Prime] (hp : q % 4 = 1)
    {S : Finset (Option (ZMod q))}
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod q) x y = 1)
    (hs : 4 ≤ S.card) (c : ℝ) (m : ℕ) (i j : Fin 5) :
    |exteriorWord S c m i j| ≤
      ((m : ℝ) + 1) * ((1 + cliqueM c) ^ 2 + (3 + 2 * cliqueM c) + 21 / 4) := by
  have hn : (4 : ℝ) ≤ S.card := by exact_mod_cast hs
  have h1 : 1 ≤ Real.sqrt (S.card : ℝ) := by
    exact Real.one_le_sqrt.mpr (by linarith)
  have hm := cliqueM_nonneg c
  have h := exterior_error hp hc hs c m i j
  have hb := abs_extChebMode_le hp hc hs c m i j
  have he : anchorCost c m S.card ≤ ((m : ℝ) + 1) * ((3 + 2 * cliqueM c) + 21 / 4) := by
    unfold anchorCost
    gcongr
    · exact div_le_self (by positivity) h1
    · linarith
  have ha := abs_sub (extChebMode S c m i j) (extChebMode S c m i j - exteriorWord S c m i j)
  rw [sub_sub_cancel] at ha
  linarith only [ha, hb, h, he]

theorem abs_wordEnergy_le {q : ℕ} [Fact q.Prime] (hp : q % 4 = 1)
    {S : Finset (Option (ZMod q))}
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod q) x y = 1)
    (hs : 4 ≤ S.card) (I : ChebMat 4) (D : ChebMat 3) (E : ChebMat 5) (c : ℝ) :
    |wordEnergy I D E S c| ≤
      budget I ((1 + cliqueM c) ^ 2) + budget D (4 * cliqueM c ^ 2) +
        budget E ((1 + cliqueM c) ^ 2 + (3 + 2 * cliqueM c) + 21 / 4) := by
  have hq : Fintype.card (ZMod q) % 4 = 1 := by simpa [ZMod.card]
  unfold wordEnergy
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add (abs_contract_le I ?_) (abs_contract_le D ?_)))
    (abs_contract_le E (abs_exteriorWord_le hp hc hs c)))
  · intro m i j
    rw [← quartet_eq hq hc hs]
    exact abs_quartetChebMode_le hp hs c m i j
  · intro m i j
    rw [← deviation_eq hq hc hs]
    exact abs_deviationChebMode_le hp hs c m i j

theorem quartet_symm (S : Finset (Option K)) (c : ℝ) (m : ℕ) (i j : Fin 4) :
    quartetChebMode S c m i j = quartetChebMode S c m j i := by
  unfold quartetChebMode
  exact sum_congr rfl fun q _ => by ring

theorem quartet_constant_tendsto :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      quartetChebMode (tr.seq.S k) a.q.c 0 0 0) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  exact (quartetChebMode_zero_zero_zero (four tr k) _).symm

theorem exteriorWord_tendsto {m : ℕ} {i j : Fin 5} {b : ℝ}
    (h : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      extChebMode (tr.seq.S k) a.q.c m i j) atTop (𝓝 b)) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      exteriorWord (tr.seq.S k) a.q.c m i j) atTop (𝓝 b) := by
  have ht := h.sub (anchor_tendsto tr a.q.c m i j)
  rw [sub_zero] at ht
  exact ht.congr fun _ => sub_sub_cancel _ _

theorem anchor_frame_limits :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      exteriorWord (tr.seq.S k) a.q.c 0 0 0)
      atTop (𝓝 ((1 - (a.q.c : ℝ) ^ 2 + 3 * tr.m 1) / 4)) ∧
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      exteriorWord (tr.seq.S k) a.q.c 1 0 0) atTop (𝓝 (tr.m 57)) :=
  ⟨exteriorWord_tendsto tr (extChebMode_zero_zero_zero_tendsto tr),
    exteriorWord_tendsto tr (extChebMode_one_zero_zero_tendsto tr)⟩

end Paley.Higher.FinalCliqueBilinearTransferBridge

end
