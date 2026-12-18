/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ChartCoreAndRoundingBridge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Limiting chart estimate for `0.59395`: what `ConvergentPrimeCliqueTraces` already fixes

`FinalChartCoreAndRoundingBridge.FinalCompactChartCoreInput` reduces `Paley.main` at `0.59395`
to `CompactChartState a p H tr`: a `ChartCore a p H` whose moment vector `m` agrees with the
extracted trace vector `tr.m` on the twenty-eight `coreSlots`, together with the scalar
inequality `residualRounding a m l`.
This file removes from that interface every field that `tr` and the law of the mean variable
already determine, and records what is left as `LimitingChartEstimate`.

## What is proved here

* **Anchored extraction (`exists_anchoredTraces`).**
 `ConvergentPrimeCliqueTraces` records `m 1 = H` and `m 56 = ∫ (v 0 - c)² dν`, but not the
 relation `c (∫ v 0 dν - c) = H` between `H` and its own limit law `ν`.
 Rerunning the compactness extraction keeps this relation (`Anchored tr`): every
 `LimitingCliqueLaw (a.q.c) H` yields an anchored bundle.
* **Support of the limit law (`traces_ae_mem_Icc`).**
 For every bundle `tr`, the law `tr.ν` is supported on `[-2, 2]^5`, because it is a weak limit
 of empirical five-face laws of prime-field cliques.
* **Canonical moment vector (`chartMoments`).**
 `chartMoments tr res` equals `tr.m` on `coreSlots`, `res` on `residualSlots`, and `0` on the
 cancelled slots `{5, 6}` and the temporary slots `58..63`.
 So `matchCore` holds by construction.
* **Fields of `ChartCore` that are now derived (`LimitingChartEstimate.toChartCore`).**
 Suppose the mean variable `t` of the chart has law `μ.map t = tr.ν.map (· 0)` (field `law`).
 Then, using `p.c = a.q.c` (`finalLow_c_eq`, `finalMid_c_eq`, `finalHigh_c_eq`):
 - `atH` from `tr.atH`;
 - `mean`, that is `c ∫ (t - c) dμ = m 1`, from `law` and `Anchored tr`;
 - `second`, that is `∫ (t - c)² dμ = m 56`, from `law` and `tr.atDelta`;
 - `ht` (`t ∈ [-2, 2]` almost everywhere), `iMean` and `iSecond` from `law` and the support of
 `tr.ν`.
 The fields `chart` and `hW` are restated against `tr.m 2` and `tr.m 57`.
* **Residual slots and rounding (`sourceCost_chartMoments`, `upper_of_coreMargin`).**
 `sourceCost` at `chartMoments tr res` and `l` splits exactly as `sourceCost` at
 `chartMoments tr 0` and `0`, plus `residualPart a res l`, the residual pairing that
 `residualRounding` bounds.
 Under the live box bounds `|res i| ≤ 4` and `|l j| ≤ 4`, the residual pairing is at least
 `-residualRoundingRHS a`, which is below `2.26 × 10⁻⁹` in absolute value on all three intervals.
 So an estimate at the zero residual with that margin gives `upper` for every boxed residual.
 The box bounds hold trivially for `res = 0` and `l = 0` (`zero_short_boxes`,
 `zero_long_boxes`).
* **Reduction.**
 `LimitingChartEstimate.toCompactChartState` gives a `CompactChartState`.
 `FinalLimitingChartInput` therefore implies `FinalCompactChartCoreInput`, hence `Paley.main` at
 `0.59395` (`main_of_limitingChartEstimate`), `paleyCliqueConst < 0.59395`
 (`cliqueBound_c59395_of_limitingChartEstimate`), the seventeen coarser bounds of Table 1, Rows
 6–22 (`table1_cascade_of_limitingChartEstimate`), and Row 12, `5 / 8`
 (`row12_of_limitingChartEstimate`).

## What remains open

`FinalLimitingChartInput` is a hypothesis, and nothing here proves it.
On each interval it asks for a chart realization of the anchored limit: the exterior law `ν`,
the deviation law `κ`, the root vectors, the identities `star`, `pair` and `chart`
(`∫ z₁ 0² dμ = tr.m 2`), the inequality `hW` (`tr.m 57 ≤ ∫ s w₀² dν`), the integrability
conditions, and above all the signed and tree source estimate `upper` at the concrete vector
`chartMoments tr res`.
This is where `thm:open`, `lem:marginal` and `lem:chart` of the paper enter.
The finite-field chart-trace estimates of `Paley.FreeProb.ChartToOpenPathComparison` concern
traces at a single finite field; this file does not connect them to the limiting inequality
`upper`, and does not import that module.

Two observations about the interface itself.
First, `CompactChartState` does not tie the twenty-eight residual coordinates or the long vector
`l` to any finite-field limit, so `res = 0` and `l = 0` are admissible and the box hypotheses can
always be met; the whole burden sits in `upper` at the chosen vector.
Second, `upper_of_coreMargin` shows that the choice matters by at most `residualRoundingRHS a`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalOpenPathChartBridge

open Filter Finset Matrix MeasureTheory Topology
open Paley.Spectral Paley.Tree Paley.Higher.Exterior
open Paley.Higher.FinalChartCoreAndRoundingBridge
open Paley.Higher.FinalBoxBoundsAndExteriorReduction
open Paley.Higher.FinalConcreteBoxes Paley.Higher.FinalExteriorDischarge
open Paley.Higher.FinalResidualBridge Paley.Higher.FinalSlotIdentification
open Paley.Higher.FinalCliqueChartBridge Paley.Higher.FinalAssembly
open Paley.Higher.SignedChainBridge Paley.FreeProb Paley.FreeProb.FiveFaceCliqueBridge
open scoped BigOperators

/-! ## Section 1: Anchored traces and the support of the limit law -/

section Anchored

/-- A trace bundle is anchored when its parameter `H` is the fourth-moment excess
`c (∫ v 0 dν - c)` of its own limit law `ν`. -/
def Anchored {a : Replay} {H : ℝ} (tr : ConvergentPrimeCliqueTraces a H) : Prop :=
  (a.q.c : ℝ) * ((∫ v, v 0 ∂(tr.ν : Measure (Fin 5 → ℝ))) - a.q.c) = H

/-- **Anchored sequential compactness.** Every `LimitingCliqueLaw (a.q.c) H` yields a
`ConvergentPrimeCliqueTraces a H` bundle whose limit law `ν` satisfies `c (∫ v 0 dν - c) = H`.
This is the extraction of `exists_convergentPrimeCliqueTraces`, keeping the anchor. -/
theorem exists_anchoredTraces (a : Replay) {H : ℝ}
    (hlim : LimitingCliqueLaw (a.q.c : ℝ) H) :
    ∃ tr : ConvergentPrimeCliqueTraces a H, Anchored tr := by
  obtain ⟨seq0, ν, hp0, hratio0, hν0, hH0⟩ := hlim.exists_seq
  let K0 : ℕ → Type := fun k => ZMod (seq0.p k)
  let _ : ∀ k, Field (K0 k) := fun k => by have := seq0.prime k; infer_instance
  let _ : ∀ k, Fintype (K0 k) := fun k => by have := seq0.prime k; infer_instance
  let _ : ∀ k, DecidableEq (K0 k) := fun k => by have := seq0.prime k; infer_instance
  let δ0 : ℕ → ℝ := fun k => canonCutoff (seq0.S k)
  have hq0 : ∀ k, Fintype.card (K0 k) % 4 = 1 := fun k => by
    have := seq0.prime k; simpa [K0, ZMod.card] using seq0.mod_four k
  have hn0 : ∀ k, 2 ≤ (seq0.S k).card := fun k => by have := seq0.card_ge_five k; omega
  have hcl0 : ∀ k, ∀ x ∈ seq0.S k, ∀ y ∈ seq0.S k, x ≠ y → projConfR (K0 k) x y = 1 :=
    fun k => by have := seq0.prime k; exact seq0.clique k
  have hx0 : Tendsto (fun k => ((seq0.S k).card : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp seq0.card_real_tendsto
  have hr0 : Tendsto (fun k => ((seq0.S k).card : ℝ) / Real.sqrt (Fintype.card (K0 k)))
      atTop (𝓝 (a.q.c : ℝ)) := by
    refine hratio0.congr fun k => ?_
    have := seq0.prime k; simp [K0, ZMod.card]
  have hqm0 : ∀ᶠ k in atTop, quartetMeanSq (seq0.S k) ≤ 4 :=
    Eventually.of_forall fun k => by
      have := seq0.prime k
      exact quartetMeanSq_le_four_prime (seq0.mod_four k) (seq0.S k)
  obtain ⟨B, _, hB_ev⟩ :=
    rawTraceVec_eventually_bounded seq0.S δ0 hlim.pos hq0 hn0 hcl0 hx0 hr0 hqm0
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB_ev
  let box : Set (Fin 27 → ℝ) := Set.univ.pi fun _ => Set.Icc (-B) B
  have hcomp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ k : ℕ, rawTraceVec (seq0.S (k + N)) (δ0 (k + N)) ∈ box := fun k j _ =>
    abs_le.mp (hN (k + N) (Nat.le_add_left N k) j)
  obtain ⟨v, _, τ, hτ, hv_sub⟩ := hcomp.isSeqCompact hmem
  let σ : ℕ → ℕ := fun k => τ k + N
  have hσ : StrictMono σ := fun i j hij => Nat.add_lt_add_right (hτ hij) N
  let seq := subseqPrimeCliqueSeq seq0 σ hσ
  let K : ℕ → Type := fun k => ZMod (seq.p k)
  let _ : ∀ k, Field (K k) := fun k => by have := seq.prime k; infer_instance
  let _ : ∀ k, Fintype (K k) := fun k => by have := seq.prime k; infer_instance
  let _ : ∀ k, DecidableEq (K k) := fun k => by have := seq.prime k; infer_instance
  let δ : ℕ → ℝ := fun k => canonCutoff (seq.S k)
  have hq : ∀ k, Fintype.card (K k) % 4 = 1 := fun k => hq0 (σ k)
  have hn : ∀ k, 2 ≤ (seq.S k).card := fun k => hn0 (σ k)
  have hcl : ∀ k, ∀ x ∈ seq.S k, ∀ y ∈ seq.S k, x ≠ y → projConfR (K k) x y = 1 :=
    fun k => hcl0 (σ k)
  have hx : Tendsto (fun k => ((seq.S k).card : ℝ)⁻¹) atTop (𝓝 0) := hx0.comp hσ.tendsto_atTop
  have hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
      atTop (𝓝 (a.q.c : ℝ)) := hratio0.comp hσ.tendsto_atTop
  have hr : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (Fintype.card (K k)))
      atTop (𝓝 (a.q.c : ℝ)) := hr0.comp hσ.tendsto_atTop
  have hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν) := hν0.comp hσ.tendsto_atTop
  obtain ⟨hdp, hd, hcut⟩ := canonCutoff_props seq.S hn hx
  have hv : Tendsto (fun k => rawTraceVec (seq.S k) (δ k)) atTop (𝓝 v) := hv_sub
  let e := exteriorTraceLimitsOfRawTraceVec a seq.S δ hq hn hcl hx hr hd hdp hcut hv
  obtain ⟨hBT, hg, hBG, hT3⟩ :=
    tighterTraces_of_rawTraceVec_tendsto a seq.S δ hq hn hcl hx hr hd hdp hcut hv
  have hv1 : v 1 = H := by
    have h1 := tendsto_moment_two_of_weak_limit seq hlim.pos hratio hν
    have h2 : Tendsto (fun k => rawTraceVec (seq.S k) (δ k) 1) atTop (𝓝 (v 1)) :=
      tendsto_pi_nhds.mp hv 1
    exact (tendsto_nhds_unique h2 h1).trans hH0.symm
  have hv0 : v 0 = (∫ x, (x 0 - (a.q.c : ℝ)) ^ 2 ∂(ν : Measure (Fin 5 → ℝ))) +
      2 * H + (a.q.c : ℝ) ^ 2 := by
    have h1 := tendsto_quartetMeanSq_of_weak_limit (c := (a.q.c : ℝ)) seq hν
    rw [← hH0] at h1
    have h2 : Tendsto (fun k => rawTraceVec (seq.S k) (δ k) 0) atTop (𝓝 (v 0)) :=
      tendsto_pi_nhds.mp hv 0
    exact tendsto_nhds_unique h2 h1
  refine ⟨⟨seq, ν, momentOfRawTraces (a.q.c : ℝ) v, e, hp0.comp hσ.tendsto_atTop, hratio, hν,
    rfl, ?_, ?_, hBT, hg, hBG, hT3⟩, hH0.symm⟩
  · simpa [momentOfRawTraces] using hv1
  · change v 0 - 2 * v 1 - (a.q.c : ℝ) ^ 2 = _
    rw [hv0, hv1]; ring

/-- The limit law of every trace bundle is supported on `[-2, 2]^5`. -/
theorem traces_ae_mem_Icc {a : Replay} {H : ℝ} (tr : ConvergentPrimeCliqueTraces a H) :
    ∀ᵐ v ∂(tr.ν : Measure (Fin 5 → ℝ)), ∀ i : Fin 5, v i ∈ Set.Icc (-2 : ℝ) 2 :=
  limit_fiveFace_support tr.seq ((tr.seq.weaklyConvergesTo_iff_tendsto tr.ν).mpr tr.hν)

/-- The first coordinate of the limit law is integrable. -/
theorem traces_integrable_coord {a : Replay} {H : ℝ} (tr : ConvergentPrimeCliqueTraces a H) :
    Integrable (fun v : Fin 5 → ℝ => v 0) (tr.ν : Measure (Fin 5 → ℝ)) := by
  refine Integrable.of_bound (continuous_apply 0).aestronglyMeasurable 2 ?_
  filter_upwards [traces_ae_mem_Icc tr] with v hv
  rw [Real.norm_eq_abs, abs_le]
  exact hv 0

end Anchored

/-! ## Section 2: The canonical moment vector and the residual split of `sourceCost` -/

section Moments

/-- The moment vector of a chart over `tr`: `tr.m` on `coreSlots`, `res` on `residualSlots`, and
`0` on the cancelled slots `{5, 6}` and the temporary slots `58..63`. -/
def chartMoments {a : Replay} {H : ℝ} (tr : ConvergentPrimeCliqueTraces a H)
    (res : Fin 64 → ℝ) : Fin 64 → ℝ := fun i =>
  if i.val ∈ coreSlots then tr.m i else if i.val ∈ residualSlots then res i else 0

/-- The residual pairing that `residualRounding` bounds. -/
def residualPart (a : Replay) (res : Fin 64 → ℝ) (l : Fin 25 → ℝ) : ℝ :=
  (∑ i ∈ residualFinset, (a.source.val i : ℝ) * res i) + dot a.long l

variable {a : Replay} {H : ℝ} (tr : ConvergentPrimeCliqueTraces a H) (res : Fin 64 → ℝ)

theorem not_mem_residualSlots_of_core {k : ℕ} (hk : k ∈ coreSlots) : k ∉ residualSlots :=
  Finset.disjoint_left.mp slot_partition.2.2.2.1 hk

theorem chartMoments_core (i : Fin 64) (hi : i.val ∈ coreSlots) :
    chartMoments tr res i = tr.m i := by
  simp only [chartMoments, hi, ↓reduceIte]

theorem chartMoments_residual (i : Fin 64) (hi : i ∈ residualFinset) :
    chartMoments tr res i = res i := by
  have hr : i.val ∈ residualSlots := (Finset.mem_filter.mp hi).2
  have hc : i.val ∉ coreSlots := fun hc => not_mem_residualSlots_of_core hc hr
  simp only [chartMoments, hc, hr, ↓reduceIte]

/-- `chartMoments` is the zero-residual vector plus `res` on `residualSlots`. -/
theorem chartMoments_eq_add (i : Fin 64) :
    chartMoments tr res i =
      chartMoments tr 0 i + if i.val ∈ residualSlots then res i else 0 := by
  by_cases hc : i.val ∈ coreSlots
  · simp [chartMoments, hc, not_mem_residualSlots_of_core hc]
  · by_cases hr : i.val ∈ residualSlots <;> simp [chartMoments, hc, hr]

theorem chartMoments_of_not_residual (i : Fin 64) (hi : i.val ∉ residualSlots) :
    chartMoments tr res i = chartMoments tr 0 i := by
  simp only [chartMoments_eq_add tr res i, hi, ↓reduceIte, add_zero]

/-- **Exact residual split of `sourceCost`.** At `chartMoments tr res` and `l`, `sourceCost` is
its value at the zero residual plus the residual pairing `residualPart a res l`. -/
theorem sourceCost_chartMoments (p : Mega9OuterParams) (l : Fin 25 → ℝ) (I P E W : ℝ) :
    sourceCost a p (chartMoments tr res) l I P E W =
      sourceCost a p (chartMoments tr 0) 0 I P E W + residualPart a res l := by
  have hval : value a.source (chartMoments tr res) =
      value a.source (chartMoments tr 0) + ∑ i ∈ residualFinset, (a.source.val i : ℝ) * res i := by
    simp only [value, dot]
    simp_rw [chartMoments_eq_add tr res, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [residualFinset, Finset.sum_filter]
  have hns (k : Fin 64) (hk : k.val ∉ residualSlots) :
      chartMoments tr res k = chartMoments tr 0 k := chartMoments_of_not_residual tr res k hk
  have h1 := hns 1 (by decide)
  have h3 := hns 3 (by decide)
  have hpaths : a.paths (chartMoments tr res) = a.paths (chartMoments tr 0) := by
    simp only [Replay.paths, hns 4 (by decide), hns 5 (by decide), hns 6 (by decide)]
  have hl0 : dot a.long (0 : Fin 25 → ℝ) = 0 := by simp [dot]
  simp only [sourceCost, residualPart, hval, hpaths, h1, h3, hl0]
  ring

/-- `residualRounding` at `chartMoments tr res` only sees `res`. -/
theorem residualRounding_chartMoments_iff (l : Fin 25 → ℝ) :
    residualRounding a (chartMoments tr res) l ↔ residualRounding a res l := by
  have hsum : (∑ i ∈ residualFinset, (a.source.val i : ℝ) * chartMoments tr res i) =
      ∑ i ∈ residualFinset, (a.source.val i : ℝ) * res i :=
    Finset.sum_congr rfl fun i hi => by rw [chartMoments_residual tr res i hi]
  simp only [residualRounding, hsum]

/-- Under the live box bounds, the residual pairing is at least `-residualRoundingRHS a`. -/
theorem neg_rhs_le_residualPart {l : Fin 25 → ℝ}
    (hshort : ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res i| ≤ 4)
    (hlong : ∀ j : Fin 25, a.long j ≠ 0 → |l j| ≤ 4) :
    -(residualRoundingRHS a : ℝ) ≤ residualPart a res l := by
  have h : residualRounding a (-res) (-l) :=
    residualRounding_of_live_boxes
      (fun i hi hs => by rw [Pi.neg_apply, abs_neg]; exact hshort i hi hs)
      (fun j hj => by rw [Pi.neg_apply, abs_neg]; exact hlong j hj)
  rw [residualRounding, ← residualRoundingRHS_cast] at h
  have hneg : (∑ i ∈ residualFinset, (a.source.val i : ℝ) * (-res) i) + dot a.long (-l) =
      -residualPart a res l := by
    simp only [residualPart, dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_add]
  linarith only [h, hneg]

/-- **Margin form of `upper`.** An estimate at the zero residual with margin
`residualRoundingRHS a` gives the same estimate at every residual obeying the live box bounds. -/
theorem upper_of_coreMargin (p : Mega9OuterParams) {l : Fin 25 → ℝ} {I P E W L X : ℝ}
    (hcore : L + (residualRoundingRHS a : ℝ) ≤ sourceCost a p (chartMoments tr 0) 0 I P E W + X)
    (hshort : ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res i| ≤ 4)
    (hlong : ∀ j : Fin 25, a.long j ≠ 0 → |l j| ≤ 4) :
    L ≤ sourceCost a p (chartMoments tr res) l I P E W + X := by
  rw [sourceCost_chartMoments]
  linarith only [hcore, neg_rhs_le_residualPart res hshort hlong]

theorem zero_short_boxes : ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |(0 : Fin 64 → ℝ) i| ≤ 4 :=
  fun _ _ _ => by simp

theorem zero_long_boxes : ∀ j : Fin 25, a.long j ≠ 0 → |(0 : Fin 25 → ℝ) j| ≤ 4 :=
  fun _ _ => by simp

end Moments

/-! ## Section 3: The limiting chart estimate -/

section Estimate

/-- **The limiting chart estimate over a trace bundle `tr`.**
These are the fields of `ChartCore` that `tr` and the law of `t` do not determine.
The mean variable `t` has the law of the first coordinate of `tr.ν` (`law`), which fixes `mean`,
`second`, `ht`, `iMean` and `iSecond`.
The moment vector is `chartMoments tr res`, so `atH` and the matching on `coreSlots` are
automatic, and `res` and `l` obey the live box bounds, which give `residualRounding`. -/
structure LimitingChartEstimate (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : ConvergentPrimeCliqueTraces a H) where
  Ω : Type
  Γ : Type
  Λ : Type
  ι : Type
  [measI : MeasurableSpace Ω]
  [measE : MeasurableSpace Γ]
  [measD : MeasurableSpace Λ]
  [finite : Fintype ι]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  ν : Measure Γ
  κ : Measure Λ
  t : Ω → ℝ
  s : Γ → ℝ
  r : Λ → ℝ
  y : Ω → Fin 3 → ℝ
  z₁ : Ω → Fin 3 → ℝ
  z₂ : Ω → Fin 3 → ℝ
  w : Γ → Fin 5 → ℝ
  d : Λ → Fin 3 → ℝ
  x : ι → Fin 5 → ℝ
  v : ι → Fin 5 → ℝ
  res : Fin 64 → ℝ
  l : Fin 25 → ℝ
  tMeas : AEMeasurable t μ
  law : μ.map t = (tr.ν : Measure (Fin 5 → ℝ)).map fun u => u 0
  chart : (∫ i, z₁ i 0 ^ 2 ∂μ) = tr.m 2
  hW : tr.m 57 ≤ ∫ j, s j * (w j 0) ^ 2 ∂ν
  hs : ∀ᵐ j ∂ν, s j ∈ Set.Icc (-2 : ℝ) 2
  hu : ∀ᵐ k ∂κ, r k ∈ Set.Icc (-2 : ℝ) 2
  ii : Integrable (fun i => mega9Energy p (t i) (mega9W p.c (t i) *ᵥ mega9Lift (y i))) μ
  ie : Integrable (fun j => mega9Energy p (s j) (mega9WE *ᵥ w j)) ν
  idv : Integrable (fun k => mega9Energy p (r k) (mega9Wd p.c (r k) *ᵥ d k)) κ
  ik : Integrable (fun i => mega9StarForm p (t i) (mega9Lift (y i))) μ
  ip : Integrable (fun i => mega9Pair p (t i) (y i) (y i)) μ
  ikd : Integrable (fun k => mega9StarForm p (r k) (mega9Iota *ᵥ d k)) κ
  ipd : Integrable (fun k => mega9Pair p (r k) (d k) (d k)) κ
  ike : Integrable (fun j => w j ⬝ᵥ mega9KE p (s j) *ᵥ w j) ν
  iChart : Integrable (fun i => z₁ i 0 ^ 2) μ
  iW : Integrable (fun j => s j * (w j 0) ^ 2) ν
  iInside : Integrable (fun i => mega9StarForm (uncharged p) (t i) (mega9Lift (z₁ i))) μ
  iOutside : Integrable (fun j => w j ⬝ᵥ mega9KE (uncharged p) (s j) *ᵥ w j) ν
  star : (∫ i, mega9StarForm p (t i) (mega9Lift (y i)) ∂μ) +
      (∫ k, mega9StarForm p (r k) (mega9Iota *ᵥ d k) ∂κ) =
      ∫ i, mega9StarForm p (t i) (mega9Lift (z₁ i)) ∂μ
  pair : 3 * (∫ i, mega9Pair p (t i) (y i) (y i) ∂μ) -
      (∫ k, mega9Pair p (r k) (d k) (d k) ∂κ) = 3 * ∫ i, mega9Pair p (t i) (z₁ i) (z₂ i) ∂μ
  upper : (∫ i, mega9Energy p (t i) (mega9W p.c (t i) *ᵥ mega9Lift (y i)) ∂μ) +
      (∫ k, mega9Energy p (r k) (mega9Wd p.c (r k) *ᵥ d k) ∂κ) +
      (∫ j, mega9Energy p (s j) (mega9WE *ᵥ w j) ∂ν) ≤
      sourceCost a p (chartMoments tr res) l
        (∫ i, mega9StarForm (uncharged p) (t i) (mega9Lift (z₁ i)) ∂μ)
        (∫ i, mega9Pair p (t i) (z₁ i) (z₂ i) ∂μ)
        (∫ j, w j ⬝ᵥ mega9KE (uncharged p) (s j) *ᵥ w j ∂ν)
        (∫ j, s j * (w j 0) ^ 2 ∂ν) +
        ∑ i, (2 * (x i ⬝ᵥ mega9ZV p *ᵥ v i) -
          (x i ⬝ᵥ p.xi *ᵥ x i + 3 * (v i ⬝ᵥ p.rho *ᵥ v i)))
  short : ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res i| ≤ 4
  long : ∀ j : Fin 25, a.long j ≠ 0 → |l j| ≤ 4

namespace LimitingChartEstimate

attribute [instance] LimitingChartEstimate.measI LimitingChartEstimate.prob

variable {a : Replay} {p : Mega9OuterParams} {H : ℝ} {tr : ConvergentPrimeCliqueTraces a H}
  (E : LimitingChartEstimate a p H tr)

/-- Integrals of continuous functions of `t` are integrals against the first coordinate of
`tr.ν`. -/
theorem integral_comp_t (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ i, f (E.t i) ∂E.μ = ∫ u, f (u 0) ∂(tr.ν : Measure (Fin 5 → ℝ)) := by
  rw [← integral_map E.tMeas hf.aestronglyMeasurable, E.law,
    integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable]

/-- `t ∈ [-2, 2]` almost everywhere, from `law` and the support of `tr.ν`. -/
theorem ht : ∀ᵐ i ∂E.μ, E.t i ∈ Set.Icc (-2 : ℝ) 2 := by
  have h1 : ∀ᵐ u ∂((tr.ν : Measure (Fin 5 → ℝ)).map fun u => u 0), u ∈ Set.Icc (-2 : ℝ) 2 :=
    (ae_map_iff (measurable_pi_apply 0).aemeasurable measurableSet_Icc).mpr
      ((traces_ae_mem_Icc tr).mono fun u hu => hu 0)
  rw [← E.law] at h1
  exact (ae_map_iff E.tMeas measurableSet_Icc).mp h1

theorem abs_t_sub_le (c : ℝ) : ∀ᵐ i ∂E.μ, |E.t i - c| ≤ 2 + |c| := by
  filter_upwards [E.ht] with i hi
  have h1 := le_abs_self c
  have h2 := neg_abs_le c
  rw [abs_le]
  constructor <;> linarith [hi.1, hi.2]

theorem iMean (c : ℝ) : Integrable (fun i => E.t i - c) E.μ := by
  refine Integrable.of_bound (E.tMeas.aestronglyMeasurable.sub aestronglyMeasurable_const)
    (2 + |c|) ?_
  filter_upwards [E.abs_t_sub_le c] with i hi
  rwa [Real.norm_eq_abs]

theorem iSecond (c : ℝ) : Integrable (fun i => (E.t i - c) ^ 2) E.μ := by
  refine Integrable.of_bound
    ((E.tMeas.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2) ((2 + |c|) ^ 2) ?_
  filter_upwards [E.abs_t_sub_le c] with i hi
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hi 2

/-- `mean`, from `law` and the anchor. -/
theorem mean_eq (hanchor : Anchored tr) :
    (a.q.c : ℝ) * (∫ i, E.t i - a.q.c ∂E.μ) = H := by
  have h := E.integral_comp_t (fun u => u - (a.q.c : ℝ)) (continuous_id.sub continuous_const)
  rw [h, integral_sub (traces_integrable_coord tr) (integrable_const _), integral_const,
    probReal_univ, one_smul]
  exact hanchor

/-- `second`, from `law` and `tr.atDelta`. -/
theorem second_eq : (∫ i, (E.t i - a.q.c) ^ 2 ∂E.μ) = tr.m 56 := by
  have h := E.integral_comp_t (fun u => (u - (a.q.c : ℝ)) ^ 2) (by fun_prop)
  rw [h, tr.atDelta]

/-- **The derived `ChartCore`.** -/
def toChartCore (hpc : p.c = a.q.c) (hanchor : Anchored tr) : ChartCore a p H :=
  { E with
    m := chartMoments tr E.res
    atH := by rw [chartMoments_core tr E.res 1 (by decide)]; exact tr.atH
    mean := by
      rw [chartMoments_core tr E.res 1 (by decide), tr.atH, hpc]; exact E.mean_eq hanchor
    second := by rw [chartMoments_core tr E.res 56 (by decide), hpc]; exact E.second_eq
    chart := by rw [chartMoments_core tr E.res 2 (by decide)]; exact E.chart
    hW := by rw [chartMoments_core tr E.res 57 (by decide)]; exact E.hW
    ht := E.ht
    iMean := E.iMean p.c
    iSecond := E.iSecond p.c }

/-- **The derived `CompactChartState`.** `matchCore` holds by construction of `chartMoments`, and
`residualRounding` follows from the live box bounds. -/
def toCompactChartState (hpc : p.c = a.q.c) (hanchor : Anchored tr) :
    CompactChartState a p H tr :=
  { E.toChartCore hpc hanchor with
    matchCore := fun i hi => chartMoments_core tr E.res i hi
    rounding := (residualRounding_chartMoments_iff tr E.res E.l).mpr
      (residualRounding_of_live_boxes E.short E.long) }

end LimitingChartEstimate

theorem finalLow_c_eq : finalLow.c = (FinalAssembly.low.q.c : ℝ) := by
  rw [low_c]; norm_num [finalLow, finalLowScalars]

theorem finalMid_c_eq : finalMid.c = (FinalAssembly.mid.q.c : ℝ) := by
  rw [mid_c]; norm_num [finalMid, finalMidScalars]

theorem finalHigh_c_eq : finalHigh.c = (FinalAssembly.high.q.c : ℝ) := by
  rw [high_c]; norm_num [finalHigh, finalHighScalars]

end Estimate

/-! ## Section 4: Reduction of `Paley.main` to the limiting chart estimate -/

section Reduction

/-- **Limiting chart input for `0.59395`.** On each interval, every `LimitingCliqueLaw` has an
anchored trace bundle carrying a `LimitingChartEstimate`. -/
structure FinalLimitingChartInput : Prop where
  low : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc 0 (161 / 100000) →
    ∃ tr : ConvergentPrimeCliqueTraces FinalAssembly.low H,
      Anchored tr ∧ Nonempty (LimitingChartEstimate FinalAssembly.low finalLow H tr)
  mid : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    ∃ tr : ConvergentPrimeCliqueTraces FinalAssembly.mid H,
      Anchored tr ∧ Nonempty (LimitingChartEstimate FinalAssembly.mid finalMid H tr)
  high : ∀ {Hr : ℝ}, LimitingCliqueLaw (2969 / 5000) Hr →
    6 / 1000 ≤ Hr →
    ∃ tr : ConvergentPrimeCliqueTraces FinalAssembly.high Hr,
      Anchored tr ∧ Nonempty (LimitingChartEstimate FinalAssembly.high finalHigh Hr tr)

/-- The input holds as soon as every anchored trace bundle carries a limiting chart estimate,
because anchored bundles exist (`exists_anchoredTraces`). -/
theorem FinalLimitingChartInput.of_forall_anchored
    (hlow : ∀ {H : ℝ} (tr : ConvergentPrimeCliqueTraces FinalAssembly.low H), Anchored tr →
      H ∈ Set.Icc 0 (161 / 100000) →
      Nonempty (LimitingChartEstimate FinalAssembly.low finalLow H tr))
    (hmid : ∀ {H : ℝ} (tr : ConvergentPrimeCliqueTraces FinalAssembly.mid H), Anchored tr →
      H ∈ Set.Icc (161 / 100000) (6 / 1000) →
      Nonempty (LimitingChartEstimate FinalAssembly.mid finalMid H tr))
    (hhigh : ∀ {Hr : ℝ} (tr : ConvergentPrimeCliqueTraces FinalAssembly.high Hr), Anchored tr →
      6 / 1000 ≤ Hr →
      Nonempty (LimitingChartEstimate FinalAssembly.high finalHigh Hr tr)) :
    FinalLimitingChartInput where
  low {H} hlim hH := by
    have hlim' : LimitingCliqueLaw (FinalAssembly.low.q.c : ℝ) H := by
      rwa [low_c, show (59395 / 100000 : ℝ) = 11879 / 20000 by norm_num]
    obtain ⟨tr, htr⟩ := exists_anchoredTraces FinalAssembly.low hlim'
    exact ⟨tr, htr, hlow tr htr hH⟩
  mid {H} hlim hH := by
    have hlim' : LimitingCliqueLaw (FinalAssembly.mid.q.c : ℝ) H := by
      rwa [mid_c, show (59395 / 100000 : ℝ) = 11879 / 20000 by norm_num]
    obtain ⟨tr, htr⟩ := exists_anchoredTraces FinalAssembly.mid hlim'
    exact ⟨tr, htr, hmid tr htr hH⟩
  high {Hr} hlim hH := by
    have hlim' : LimitingCliqueLaw (FinalAssembly.high.q.c : ℝ) Hr := by
      rwa [high_c, show (59380 / 100000 : ℝ) = 2969 / 5000 by norm_num]
    obtain ⟨tr, htr⟩ := exists_anchoredTraces FinalAssembly.high hlim'
    exact ⟨tr, htr, hhigh tr htr hH⟩

/-- `FinalLimitingChartInput` implies `FinalCompactChartCoreInput`. -/
theorem FinalLimitingChartInput.toCompactInput (h : FinalLimitingChartInput) :
    FinalCompactChartCoreInput where
  low hlim hH := by
    obtain ⟨tr, htr, ⟨E⟩⟩ := h.low hlim hH
    exact ⟨tr, ⟨E.toCompactChartState finalLow_c_eq htr⟩⟩
  mid hlim hH := by
    obtain ⟨tr, htr, ⟨E⟩⟩ := h.mid hlim hH
    exact ⟨tr, ⟨E.toCompactChartState finalMid_c_eq htr⟩⟩
  high hlim hH := by
    obtain ⟨tr, htr, ⟨E⟩⟩ := h.high hlim hH
    exact ⟨tr, ⟨E.toCompactChartState finalHigh_c_eq htr⟩⟩

/-- `paleyCliqueConst < 0.59395` from `FinalLimitingChartInput`. -/
theorem cliqueBound_c59395_of_limitingChartEstimate (h : FinalLimitingChartInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_compactChartCore h.toCompactInput

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from
`FinalLimitingChartInput`. -/
theorem main_of_limitingChartEstimate (h : FinalLimitingChartInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_compactChartCore h.toCompactInput

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from `FinalLimitingChartInput`. -/
theorem table1_cascade_of_limitingChartEstimate (h : FinalLimitingChartInput) :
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
  table1_cascade_of_compactChartCore h.toCompactInput

/-- Row 12 (`5 / 8`) from `FinalLimitingChartInput`. -/
theorem row12_of_limitingChartEstimate (h : FinalLimitingChartInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_compactChartCore h.toCompactInput

end Reduction

end Paley.Higher.FinalOpenPathChartBridge

end
