/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.StrictCompactnessRepair
public import Paley.Higher.OpenPathChartBridge

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-field spectral measure limit bridge and strict limiting chart unification for `0.59395`

This module completes two reductions on top of `FinalStrictCompactnessRepair` and
`FinalOpenPathChartBridge`:

## 1. Unifying strict trace bundles and limiting chart estimates

Every `tr : StrictConvergentPrimeCliqueTraces a H` already carries `tr.mean_anchor`, so
`Anchored tr.toConvergent` holds immediately (`StrictConvergentPrimeCliqueTraces.anchored`).
Defining `StrictLimitingChartEstimate a p H tr` as `LimitingChartEstimate a p H tr.toConvergent`
removes the separate anchor obligation from `LimitingChartEstimate.toCompactChartState`, and
`FinalStrictLimitingChartInput` quantifies only over strict trace bundles.
It implies `FinalStrictCompactChartCoreInput` and hence the frozen `Paley.main` statement at
`0.59395` (`main_of_strictLimitingChartEstimate`), `paleyCliqueConst < 0.59395`, Table 1 Rows
6–22, and Row 12 (`5 / 8`).

## 2. Eliminating abstract measure spaces via finite-field spectral sequences

`LimitingChartEstimate` asks for abstract measure spaces `(Ω, Γ, Λ, μ, ν, κ)` together with
twelve `Integrable` obligations and support and marginal-law proofs.
`FiniteFieldChartSequence a p H tr` replaces that entire measure-theoretic interface with a
purely finite-dimensional sequence of weighted discrete spectral data on `[-2, 2]`:

* interior discrete data `(I k, α k, t k, y k, z₁ k, z₂ k)` with probability weights `α k`,
 eigenvalues `t k i ∈ [-2, 2]` whose empirical distribution converges weakly to the first
 coordinate of `tr.ν`, and uniformly pointwise bounded vectors `|y k i c|, |z₁ k i c|, |z₂ k i c|
 ≤ M`;
* exterior discrete data `(J k, β k, s k, w k)` with nonnegative weights `β k`, `s k j ∈ [-2, 2]`,
 and only a uniform weighted `L²` bound `∑ β k j * ‖w k j‖₂² ≤ BE` (no pointwise bound needed);
* deviation discrete data `(L k, γ k, r k, d k)` with nonnegative weights `γ k`, `r k l ∈ [-2, 2]`,
 and only a uniform weighted `L²` bound `∑ γ k l * ‖d k l‖₂² ≤ BD` (no pointwise bound needed);
* optional second-root vectors `(ι k, x k, v k)` at each step (discharged unconditionally via
 `mega9_dissenting_block_bound`), boxed residuals `(res k, l k)`, and asymptotic `o(1)` forms of
 `chart`, `hW`, `star`, `pair`, and `upper`.

For any `p : Mega9OuterParams` whose matrix polynomial `p.V` is positive definite on `[-1, 1]`
and whose dissenting block `mega9DissentingBlock p` is positive definite (both already certified
for `finalLow`, `finalMid`, and `finalHigh`), every `FiniteFieldChartSequence a p H tr` yields a
`StrictLimitingChartEstimate a p H tr` (`FiniteFieldChartSequence.toStrictLimitingChartEstimate`).
The proof packs interior data on the compact box `[-2, 2] × [-M, M]⁹`, homogenizes the degree-2
exterior and deviation quadratic forms onto `[-2, 2] × [-1, 1]⁵` and `[-2, 2] × [-1, 1]³`,
extracts a common Prokhorov weak limit together with compact limits of total masses and masked
residuals, and discharges all twelve `Integrable` fields automatically from continuity on compact
boxes.

## 3. End-to-end reduction and what remains open

`FinalFiniteFieldChartInput` quantifies only over strict trace bundles on the three intervals
`low`, `mid`, `high` and asks for a `FiniteFieldChartSequence`.
It implies `FinalStrictLimitingChartInput`, hence `Paley.main` at `0.59395`
(`main_of_finiteFieldChartSequence`), `paleyCliqueConst < 0.59395`, Table 1 Rows 6–22, and
Row 12.

`FinalFiniteFieldChartInput` itself remains an unproved arithmetic and spectral hypothesis:
discharging it still requires constructing the finite-field chart vectors `y k, z₁ k, z₂ k,
w k, d k` on the Paley graphs `G_{tr.seq.p k}` and proving their finite-field `chart`, `hW`,
`star`, `pair`, and `upper` estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalFiniteFieldSpectralLimitBridge

open Filter Finset Matrix MeasureTheory Topology
open Paley.Spectral Paley.Tree Paley.Higher.Exterior
open Paley.Higher.FinalStrictCompactnessRepair
open Paley.Higher.FinalOpenPathChartBridge
open Paley.Higher.FinalChartCoreAndRoundingBridge
open Paley.Higher.FinalBoxBoundsAndExteriorReduction
open Paley.Higher.FinalConcreteBoxes Paley.Higher.FinalExteriorDischarge
open Paley.Higher.FinalResidualBridge Paley.Higher.FinalSlotIdentification
open Paley.Higher.FinalCliqueChartBridge Paley.Higher.FinalAssembly
open Paley.Higher.SignedChainBridge Paley.FreeProb Paley.FreeProb.FiveFaceCliqueBridge
open scoped BigOperators

/-! ## Section 1: Strict limiting chart unification -/

section StrictUnification

/-- Every strict trace bundle is automatically anchored, directly from `mean_anchor`. -/
theorem StrictConvergentPrimeCliqueTraces.anchored {a : Replay} {H : ℝ}
    (tr : StrictConvergentPrimeCliqueTraces a H) : Anchored tr.toConvergent :=
  tr.mean_anchor.symm

/-- A limiting chart estimate over a strict trace bundle `tr`. -/
abbrev StrictLimitingChartEstimate (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : StrictConvergentPrimeCliqueTraces a H) :=
  LimitingChartEstimate a p H tr.toConvergent

namespace StrictLimitingChartEstimate

variable {a : Replay} {p : Mega9OuterParams} {H : ℝ}
  {tr : StrictConvergentPrimeCliqueTraces a H}

/-- The derived `ChartCore` of a `StrictLimitingChartEstimate`, discharging `Anchored` via
`StrictConvergentPrimeCliqueTraces.anchored`. -/
def toChartCore (E : StrictLimitingChartEstimate a p H tr) (hpc : p.c = a.q.c) :
    ChartCore a p H :=
  LimitingChartEstimate.toChartCore E hpc (StrictConvergentPrimeCliqueTraces.anchored tr)

/-- The derived `CompactChartState` of a `StrictLimitingChartEstimate`, discharging `Anchored`
via `StrictConvergentPrimeCliqueTraces.anchored`. -/
def toCompactChartState (E : StrictLimitingChartEstimate a p H tr) (hpc : p.c = a.q.c) :
    CompactChartState a p H tr.toConvergent :=
  LimitingChartEstimate.toCompactChartState E hpc (StrictConvergentPrimeCliqueTraces.anchored tr)

end StrictLimitingChartEstimate

/-- Strict limiting chart input for `0.59395`, quantifying only over strict trace bundles on the
three intervals. -/
structure FinalStrictLimitingChartInput : Prop where
  low : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H),
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (StrictLimitingChartEstimate FinalAssembly.low finalLow H tr)
  mid : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H),
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty (StrictLimitingChartEstimate FinalAssembly.mid finalMid H tr)
  high : ∀ {Hr : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high Hr),
    6 / 1000 ≤ Hr →
    Nonempty (StrictLimitingChartEstimate FinalAssembly.high finalHigh Hr tr)

/-- `FinalStrictLimitingChartInput` implies `FinalStrictCompactChartCoreInput`. -/
theorem FinalStrictLimitingChartInput.toStrictCompactChartCoreInput
    (h : FinalStrictLimitingChartInput) : FinalStrictCompactChartCoreInput where
  low tr hH := by
    obtain ⟨E⟩ := h.low tr hH
    exact ⟨StrictLimitingChartEstimate.toCompactChartState E finalLow_c_eq⟩
  mid tr hH := by
    obtain ⟨E⟩ := h.mid tr hH
    exact ⟨StrictLimitingChartEstimate.toCompactChartState E finalMid_c_eq⟩
  high tr hH := by
    obtain ⟨E⟩ := h.high tr hH
    exact ⟨StrictLimitingChartEstimate.toCompactChartState E finalHigh_c_eq⟩

/-- `FinalStrictLimitingChartInput` implies `FinalLimitingChartInput`. -/
theorem FinalStrictLimitingChartInput.toLimitingChartInput
    (h : FinalStrictLimitingChartInput) : FinalLimitingChartInput where
  low {H} hlim hH := by
    have hlim' : LimitingCliqueLaw (FinalAssembly.low.q.c : ℝ) H := by
      rwa [low_c, show (59395 / 100000 : ℝ) = 11879 / 20000 by norm_num]
    obtain ⟨tr⟩ := exists_strictConvergentPrimeCliqueTraces FinalAssembly.low hlim'
    exact ⟨tr.toConvergent, StrictConvergentPrimeCliqueTraces.anchored tr, h.low tr hH⟩
  mid {H} hlim hH := by
    have hlim' : LimitingCliqueLaw (FinalAssembly.mid.q.c : ℝ) H := by
      rwa [mid_c, show (59395 / 100000 : ℝ) = 11879 / 20000 by norm_num]
    obtain ⟨tr⟩ := exists_strictConvergentPrimeCliqueTraces FinalAssembly.mid hlim'
    exact ⟨tr.toConvergent, StrictConvergentPrimeCliqueTraces.anchored tr, h.mid tr hH⟩
  high {Hr} hlim hH := by
    have hlim' : LimitingCliqueLaw (FinalAssembly.high.q.c : ℝ) Hr := by
      rwa [high_c, show (59380 / 100000 : ℝ) = 2969 / 5000 by norm_num]
    obtain ⟨tr⟩ := exists_strictConvergentPrimeCliqueTraces FinalAssembly.high hlim'
    exact ⟨tr.toConvergent, StrictConvergentPrimeCliqueTraces.anchored tr, h.high tr hH⟩

/-- `paleyCliqueConst < 0.59395` from `FinalStrictLimitingChartInput`. -/
theorem cliqueBound_c59395_of_strictLimitingChartEstimate
    (h : FinalStrictLimitingChartInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_strictCompactChartCore h.toStrictCompactChartCoreInput

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from
`FinalStrictLimitingChartInput`. -/
theorem main_of_strictLimitingChartEstimate (h : FinalStrictLimitingChartInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_strictCompactChartCore h.toStrictCompactChartCoreInput

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from `FinalStrictLimitingChartInput`. -/
theorem table1_cascade_of_strictLimitingChartEstimate
    (h : FinalStrictLimitingChartInput) :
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
  table1_cascade_of_strictCompactChartCore h.toStrictCompactChartCoreInput

/-- Row 12 (`5 / 8`) from `FinalStrictLimitingChartInput`. -/
theorem row12_of_strictLimitingChartEstimate (h : FinalStrictLimitingChartInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_strictCompactChartCore h.toStrictCompactChartCoreInput

end StrictUnification

/-! ## Section 2: Compact spectral boxes, Prokhorov limits, and homogenization -/

section SpectralCompactness

/-- Squared Euclidean norm of a finite-dimensional real vector. -/
def sqNorm {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ a : Fin d, (v a) ^ 2

theorem sqNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Euclidean norm of a finite-dimensional real vector. -/
private def euclNorm {d : ℕ} (v : Fin d → ℝ) : ℝ := Real.sqrt (sqNorm v)

private lemma euclNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ euclNorm v :=
  Real.sqrt_nonneg _

private lemma euclNorm_sq {d : ℕ} (v : Fin d → ℝ) : euclNorm v ^ 2 = sqNorm v :=
  Real.sq_sqrt (sqNorm_nonneg v)

/-- Unit normalization of a vector, sending `0` to `0`. -/
private def unitVec {d : ℕ} (v : Fin d → ℝ) : Fin d → ℝ :=
  fun a => if euclNorm v = 0 then 0 else v a / euclNorm v

private lemma abs_unitVec_le_one {d : ℕ} (v : Fin d → ℝ) (a : Fin d) : |unitVec v a| ≤ 1 := by
  unfold unitVec
  split_ifs with h0
  · simp
  · have hpos : 0 < euclNorm v := lt_of_le_of_ne (euclNorm_nonneg v) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    have hle : (v a) ^ 2 ≤ sqNorm v :=
      Finset.single_le_sum (f := fun b : Fin d => (v b) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    rw [← euclNorm_sq v] at hle
    exact (abs_le.mpr ⟨by nlinarith [sq_nonneg (v a + euclNorm v)],
      by nlinarith [sq_nonneg (v a - euclNorm v)]⟩)

private lemma smul_unitVec_eq {d : ℕ} (v : Fin d → ℝ) : euclNorm v • unitVec v = v := by
  ext a
  simp only [Pi.smul_apply, smul_eq_mul, unitVec]
  split_ifs with h0
  · rw [h0, zero_mul]
    have hsq : sqNorm v = 0 := by rw [← euclNorm_sq v, h0]; ring
    have hle : (v a) ^ 2 ≤ 0 := by
      rw [← hsq]
      exact Finset.single_le_sum (f := fun b : Fin d => (v b) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have hzero : (v a) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    exact (sq_eq_zero_iff.mp hzero).symm
  · exact mul_div_cancel₀ (v a) h0

/-- The compact spectral box `[-2, 2] × [-M, M]^d`. -/
private def specBox (d : ℕ) (M : ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  Set.Icc (-2 : ℝ) 2 ×ˢ Set.univ.pi fun _ => Set.Icc (-M) M

private lemma isCompact_specBox (d : ℕ) (M : ℝ) : IsCompact (specBox d M) :=
  isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)

private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private lemma clampIcc_continuous (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) : clampIcc a b x = x := by
  simp only [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private def clampBox (d : ℕ) (M : ℝ) (q : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  (clampIcc (-2) 2 q.1, fun i => clampIcc (-M) M (q.2 i))

private lemma clampBox_continuous (d : ℕ) (M : ℝ) : Continuous (clampBox d M) :=
  ((clampIcc_continuous (-2) 2).comp continuous_fst).prodMk
    (continuous_pi fun i => (clampIcc_continuous (-M) M).comp
      ((continuous_apply i).comp continuous_snd))

private lemma clampBox_mem {d : ℕ} {M : ℝ} (hM : 0 ≤ M) (q : ℝ × (Fin d → ℝ)) :
    clampBox d M q ∈ specBox d M :=
  ⟨clampIcc_mem (by norm_num) q.1, fun i _ => clampIcc_mem (by linarith) (q.2 i)⟩

private lemma clampBox_eq_self {d : ℕ} {M : ℝ} {q : ℝ × (Fin d → ℝ)} (hq : q ∈ specBox d M) :
    clampBox d M q = q :=
  Prod.ext (clampIcc_eq_self hq.1) (funext fun i => clampIcc_eq_self (hq.2 i (Set.mem_univ i)))

private def extendOnSpecBox {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (φ : ℝ × (Fin d → ℝ) → ℝ) (hφ : ContinuousOn φ (specBox d M)) :
    BoundedContinuousFunction (ℝ × (Fin d → ℝ)) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun q => φ (clampBox d M q))
    (hφ.comp_continuous (clampBox_continuous d M) (clampBox_mem hM))
    ((isCompact_specBox d M).exists_bound_of_continuousOn hφ).choose
    (fun q => ((isCompact_specBox d M).exists_bound_of_continuousOn hφ).choose_spec
      (clampBox d M q) (clampBox_mem hM q))

private lemma extendOnSpecBox_ae_eq {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {μ : Measure (ℝ × (Fin d → ℝ))} (hs : ∀ᵐ q ∂μ, q ∈ specBox d M)
    (φ : ℝ × (Fin d → ℝ) → ℝ) (hφ : ContinuousOn φ (specBox d M)) :
    (fun q => extendOnSpecBox hM φ hφ q) =ᵐ[μ] φ := by
  filter_upwards [hs] with q hq
  change φ (clampBox d M q) = φ q
  rw [clampBox_eq_self hq]

private lemma integral_extendOnSpecBox_eq {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {μ : Measure (ℝ × (Fin d → ℝ))} (hs : ∀ᵐ q ∂μ, q ∈ specBox d M)
    (φ : ℝ × (Fin d → ℝ) → ℝ) (hφ : ContinuousOn φ (specBox d M)) :
    ∫ q, extendOnSpecBox hM φ hφ q ∂μ = ∫ q, φ q ∂μ :=
  integral_congr_ae (extendOnSpecBox_ae_eq hM hs φ hφ)

private lemma integrable_of_continuousOn_specBox {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {μ : Measure (ℝ × (Fin d → ℝ))} [IsFiniteMeasure μ]
    (hs : ∀ᵐ q ∂μ, q ∈ specBox d M)
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : ContinuousOn φ (specBox d M)) :
    Integrable φ μ := by
  let g := extendOnSpecBox hM φ hφ
  have hg : Integrable g μ := by
    refine Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖ ?_
    exact Eventually.of_forall fun q => g.norm_coe_le_norm q
  exact hg.congr (extendOnSpecBox_ae_eq hM hs φ hφ)

private lemma tendsto_integral_specBox {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {μs : ℕ → ProbabilityMeasure (ℝ × (Fin d → ℝ))}
    {μ : ProbabilityMeasure (ℝ × (Fin d → ℝ))}
    (htend : Tendsto μs atTop (𝓝 μ))
    (hs : ∀ k, ∀ᵐ q ∂(μs k : Measure (ℝ × (Fin d → ℝ))), q ∈ specBox d M)
    (hμ : ∀ᵐ q ∂(μ : Measure (ℝ × (Fin d → ℝ))), q ∈ specBox d M)
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : ContinuousOn φ (specBox d M)) :
    Tendsto (fun k => ∫ q, φ q ∂(μs k : Measure (ℝ × (Fin d → ℝ)))) atTop
      (𝓝 (∫ q, φ q ∂(μ : Measure (ℝ × (Fin d → ℝ))))) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend)
    (extendOnSpecBox hM φ hφ)
  rw [integral_extendOnSpecBox_eq hM hμ φ hφ] at h
  exact h.congr fun k => integral_extendOnSpecBox_eq hM (hs k) φ hφ

/-- Prokhorov weak-limit extraction for probability measures supported on a compact subset of a
Polish space. -/
private lemma exists_weakLimit_of_compact_support {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {K : Set X} (hK : IsCompact K)
    (μs : ℕ → ProbabilityMeasure X) (hsupp : ∀ k, ∀ᵐ x ∂(μs k : Measure X), x ∈ K) :
    ∃ (σ : ℕ → ℕ) (μ : ProbabilityMeasure X),
      StrictMono σ ∧
      Tendsto (fun k => μs (σ k)) atTop (𝓝 μ) ∧
      (∀ᵐ x ∂(μ : Measure X), x ∈ K) := by
  let T : Set (ProbabilityMeasure X) := {μ | ∀ _ : ℕ, μ Kᶜ ≤ 0}
  have hcomp : IsCompact T :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ : ℕ => (0 : NNReal))
      (K := fun _ : ℕ => K)
      tendsto_const_nhds
      (fun _ => hK)
      (Or.inr fun _ _ _ => Set.Subset.rfl)
  have hmem : ∀ k : ℕ, μs k ∈ T := fun k _ => by
    refine le_of_eq ((ProbabilityMeasure.null_iff_toMeasure_null _ _).mpr ?_)
    exact ae_iff.mp (hsupp k)
  obtain ⟨μ, hμT, σ, hσ, htend⟩ := hcomp.isSeqCompact hmem
  have hμ_supp : ∀ᵐ x ∂(μ : Measure X), x ∈ K := by
    have hzero : (μ : Measure X) Kᶜ = 0 :=
      (ProbabilityMeasure.null_iff_toMeasure_null μ Kᶜ).mp (le_antisymm (hμT 0) bot_le)
    exact ae_iff.mpr hzero
  exact ⟨σ, μ, hσ, htend, hμ_supp⟩

/-- Weighted finite discrete measure on `X`. -/
private def discreteMeasure {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (pts : ι → X) : Measure X :=
  ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (pts i)

private lemma isProbabilityMeasure_discreteMeasure {X : Type*} [MeasurableSpace X]
    {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (pts : ι → X) : IsProbabilityMeasure (discreteMeasure w pts) := by
  constructor
  have h1 : (discreteMeasure w pts) Set.univ = ∑ i, ENNReal.ofReal (w i) := by
    simp [discreteMeasure]
  rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one]

private lemma discreteMeasure_ae_mem {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {ι : Type*} [Fintype ι] {K : Set X} (w : ι → ℝ) {pts : ι → X} (hpts : ∀ i, pts i ∈ K) :
    ∀ᵐ x ∂(discreteMeasure w pts), x ∈ K := by
  rw [ae_iff]
  change (discreteMeasure w pts) Kᶜ = 0
  have h1 : (discreteMeasure w pts) Kᶜ =
      ∑ i, ENNReal.ofReal (w i) * Measure.dirac (pts i) Kᶜ := by
    simp [discreteMeasure]
  rw [h1]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hzero : Measure.dirac (pts i) Kᶜ = 0 := by
    refine le_antisymm ?_ zero_le
    calc Measure.dirac (pts i) Kᶜ
        ≤ Measure.dirac (pts i) {pts i}ᶜ :=
          measure_mono fun y hy hyeq => hy (hyeq ▸ hpts i)
      _ = 0 := by rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
  rw [hzero, mul_zero]

private lemma integral_discreteMeasure {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (pts : ι → X) (f : X → ℝ) :
    ∫ x, f x ∂(discreteMeasure w pts) = ∑ i, w i * f (pts i) := by
  unfold discreteMeasure
  rw [integral_finsetSum_measure fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul, integral_dirac]

/-- Homogenized probability measure on `[-2, 2] × [-1, 1]^d` for weighted vectors. -/
private def homogProb {d : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : ι → ℝ) (v : ι → Fin d → ℝ) :
    ProbabilityMeasure (ℝ × (Fin d → ℝ)) :=
  if hM : (∑ i, w i * sqNorm (v i)) = 0 then
    ⟨Measure.dirac ((0 : ℝ), (0 : Fin d → ℝ)), Measure.dirac.isProbabilityMeasure⟩
  else
    have hMpos : 0 < ∑ i, w i * sqNorm (v i) := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sqNorm_nonneg _)) (Ne.symm hM)
    have hwnn : ∀ i, 0 ≤ w i * sqNorm (v i) / ∑ j, w j * sqNorm (v j) := fun i =>
      div_nonneg (mul_nonneg (hw i) (sqNorm_nonneg _)) hMpos.le
    have hwsum : ∑ i, w i * sqNorm (v i) / ∑ j, w j * sqNorm (v j) = 1 := by
      rw [← Finset.sum_div, div_self hM]
    ⟨discreteMeasure (fun i => w i * sqNorm (v i) / ∑ j, w j * sqNorm (v j))
        (fun i => (s i, unitVec (v i))),
      isProbabilityMeasure_discreteMeasure hwnn hwsum _⟩

private lemma homogProb_ae_mem_specBox {d : ℕ} {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {s : ι → ℝ} (hs : ∀ i, s i ∈ Set.Icc (-2 : ℝ) 2)
    (v : ι → Fin d → ℝ) :
    ∀ᵐ q ∂(homogProb w hw s v : Measure (ℝ × (Fin d → ℝ))), q ∈ specBox d 1 := by
  by_cases hM : (∑ i, w i * sqNorm (v i)) = 0
  · simp only [homogProb, hM, ↓reduceDIte, ProbabilityMeasure.coe_mk]
    rw [ae_iff]
    have h0 : ((0 : ℝ), (0 : Fin d → ℝ)) ∈ specBox d 1 :=
      ⟨by norm_num, fun _ _ => by norm_num⟩
    change Measure.dirac ((0 : ℝ), (0 : Fin d → ℝ)) (specBox d 1)ᶜ = 0
    refine le_antisymm ?_ zero_le
    calc Measure.dirac ((0 : ℝ), (0 : Fin d → ℝ)) (specBox d 1)ᶜ
        ≤ Measure.dirac ((0 : ℝ), (0 : Fin d → ℝ)) {((0 : ℝ), (0 : Fin d → ℝ))}ᶜ :=
          measure_mono fun y hy hyeq => hy (hyeq ▸ h0)
      _ = 0 := by rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
  · simp only [homogProb, hM, ↓reduceDIte, ProbabilityMeasure.coe_mk]
    refine discreteMeasure_ae_mem _ fun i => ⟨hs i, fun a _ => abs_le.mp (abs_unitVec_le_one _ a)⟩

private lemma mass_mul_integral_homogProb {d : ℕ} {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (s : ι → ℝ) (v : ι → Fin d → ℝ)
    (Q : ℝ × (Fin d → ℝ) → ℝ)
    (hQ : ∀ (t c : ℝ) (u : Fin d → ℝ), Q (t, c • u) = c ^ 2 * Q (t, u)) :
    (∑ i, w i * sqNorm (v i)) *
        ∫ q, Q q ∂(homogProb w hw s v : Measure (ℝ × (Fin d → ℝ))) =
      ∑ i, w i * Q (s i, v i) := by
  have hstep : ∀ i, w i * Q (s i, v i) = (w i * sqNorm (v i)) * Q (s i, unitVec (v i)) := by
    intro i
    conv_lhs => rw [← smul_unitVec_eq (v i)]
    rw [hQ, euclNorm_sq, mul_assoc]
  simp_rw [hstep]
  by_cases hM : (∑ i, w i * sqNorm (v i)) = 0
  · simp only [homogProb, hM, ↓reduceDIte, zero_mul]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hle : w i * sqNorm (v i) ≤ ∑ j, w j * sqNorm (v j) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (sqNorm_nonneg _)) (Finset.mem_univ i)
    have hzero : w i * sqNorm (v i) = 0 :=
      le_antisymm (hM ▸ hle) (mul_nonneg (hw i) (sqNorm_nonneg _))
    rw [hzero, zero_mul]
  · simp only [homogProb, hM, ↓reduceDIte, ProbabilityMeasure.coe_mk]
    have hMpos : 0 < ∑ i, w i * sqNorm (v i) := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sqNorm_nonneg _)) (Ne.symm hM)
    have hwnn : ∀ i, 0 ≤ w i * sqNorm (v i) / ∑ j, w j * sqNorm (v j) := fun i =>
      div_nonneg (mul_nonneg (hw i) (sqNorm_nonneg _)) hMpos.le
    rw [integral_discreteMeasure hwnn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hM]

/-- Two probability measures on `ℝ` with equal integrals on all bounded continuous functions
coincide. -/
private lemma probMeasure_eq_of_forall_integral_bcf_eq (μ₁ μ₂ : ProbabilityMeasure ℝ)
    (h : ∀ f : BoundedContinuousFunction ℝ ℝ,
      ∫ x, f x ∂(μ₁ : Measure ℝ) = ∫ x, f x ∂(μ₂ : Measure ℝ)) :
    (μ₁ : Measure ℝ) = (μ₂ : Measure ℝ) := by
  have ht2 : Tendsto (fun _ : ℕ => μ₁) atTop (𝓝 μ₂) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => by
      simp [h f]
  have heq : μ₁ = μ₂ := tendsto_nhds_unique tendsto_const_nhds ht2
  exact congrArg (fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ)) heq

end SpectralCompactness

/-! ## Section 3: Continuity and homogeneity of the mega9 chart integrands -/

section Mega9Continuity

/-- Pack three `Fin 3 → ℝ` vectors into `Fin 9 → ℝ`. -/
private def packInt (y z₁ z₂ : Fin 3 → ℝ) : Fin 9 → ℝ := fun i =>
  if h1 : i.val < 3 then y ⟨i.val, h1⟩
  else if h2 : i.val < 6 then z₁ ⟨i.val - 3, by omega⟩
  else z₂ ⟨i.val - 6, by omega⟩

private def intY (u : Fin 9 → ℝ) : Fin 3 → ℝ := fun i => u ⟨i.val, by omega⟩
private def intZ1 (u : Fin 9 → ℝ) : Fin 3 → ℝ := fun i => u ⟨i.val + 3, by omega⟩
private def intZ2 (u : Fin 9 → ℝ) : Fin 3 → ℝ := fun i => u ⟨i.val + 6, by omega⟩

private lemma intY_packInt (y z₁ z₂ : Fin 3 → ℝ) : intY (packInt y z₁ z₂) = y := by
  ext i; fin_cases i <;> rfl

private lemma intZ1_packInt (y z₁ z₂ : Fin 3 → ℝ) : intZ1 (packInt y z₁ z₂) = z₁ := by
  ext i; fin_cases i <;> rfl

private lemma intZ2_packInt (y z₁ z₂ : Fin 3 → ℝ) : intZ2 (packInt y z₁ z₂) = z₂ := by
  ext i; fin_cases i <;> rfl

private lemma packInt_abs_le {M : ℝ} {y z₁ z₂ : Fin 3 → ℝ}
    (hy : ∀ c, |y c| ≤ M) (hz₁ : ∀ c, |z₁ c| ≤ M) (hz₂ : ∀ c, |z₂ c| ≤ M) (i : Fin 9) :
    |packInt y z₁ z₂ i| ≤ M := by
  unfold packInt
  split_ifs with h1 h2
  · exact hy _
  · exact hz₁ _
  · exact hz₂ _

theorem finalLow_V_posDef : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (finalLow.V s).PosDef :=
  finalLow_vertex_bounds.1

theorem finalMid_V_posDef : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (finalMid.V s).PosDef :=
  finalMid_vertex_bounds.1

theorem finalHigh_V_posDef : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (finalHigh.V s).PosDef :=
  fun s hs => (finalHigh_interior_posDef s hs).submatrix Sum.inl_injective

private lemma continuous_mega9Energy_mat {p : Mega9OuterParams}
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef) :
    Continuous (fun t : Set.Icc (-2 : ℝ) 2 =>
      p.R - p.H - p.R * (p.V ((t : ℝ) / 2))⁻¹ * p.R) := by
  have hinv : Continuous (fun t : Set.Icc (-2 : ℝ) 2 => (p.V ((t : ℝ) / 2))⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have ht : (t : ℝ) / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor <;> linarith [t.property.1, t.property.2]
    have hdet : (p.V ((t : ℝ) / 2)).det ≠ 0 := (hV _ ht).det_pos.ne'
    exact (continuousAt_matrix_inv (p.V ((t : ℝ) / 2)) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet)).comp
      (f := fun z : Set.Icc (-2 : ℝ) 2 => p.V ((z : ℝ) / 2)) (x := t)
      ((p.continuous.comp (continuous_subtypeVal.div_const 2)).continuousAt)
  exact continuous_const.sub ((continuous_const.matrix_mul hinv).matrix_mul continuous_const)

private lemma continuousOn_quad {X : Type*} [TopologicalSpace X] {K : Set X} {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) ℝ} {u v : X → Fin n → ℝ}
    (hA : ∀ i j, ContinuousOn (fun x => A x i j) K)
    (hu : ∀ i, ContinuousOn (fun x => u x i) K)
    (hv : ∀ j, ContinuousOn (fun x => v x j) K) :
    ContinuousOn (fun x => u x ⬝ᵥ A x *ᵥ v x) K := by
  have heq : (fun x => u x ⬝ᵥ A x *ᵥ v x) =
      fun x => ∑ i : Fin n, u x i * ∑ j : Fin n, A x i j * v x j := by
    funext x; simp [dotProduct, Matrix.mulVec]
  rw [heq]
  exact continuousOn_finsetSum Finset.univ fun i _ =>
    (hu i).mul (continuousOn_finsetSum Finset.univ fun j _ => (hA i j).mul (hv j))

private lemma continuousOn_mega9Energy {X : Type*} [TopologicalSpace X] {K : Set X}
    {p : Mega9OuterParams} (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef)
    {t : X → ℝ} {v : X → Fin 9 → ℝ}
    (ht : ContinuousOn t K) (hmem : ∀ x ∈ K, t x ∈ Set.Icc (-2 : ℝ) 2)
    (hv : ∀ i : Fin 9, ContinuousOn (fun x => v x i) K) :
    ContinuousOn (fun x => mega9Energy p (t x) (v x)) K := by
  refine continuousOn_quad (fun i j => ?_) hv hv
  have hc : ContinuousOn
      (fun s => (p.R - p.H - p.R * (p.V (s / 2))⁻¹ * p.R) i j) (Set.Icc (-2 : ℝ) 2) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_mega9Energy_mat hV).matrix_elem i j)
  exact hc.comp ht hmem

private lemma continuous_mega9W_elem (c : ℝ) (i : Fin 9) (j : Fin 4) :
    Continuous (fun t : ℝ => mega9W c t i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [mega9W, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
      Matrix.empty_val'] <;>
    fun_prop

private lemma continuous_mega9Wd_elem (c : ℝ) (i : Fin 9) (j : Fin 3) :
    Continuous (fun t : ℝ => mega9Wd c t i j) := by
  unfold mega9Wd
  by_cases h : i = 8 ∧ j = 0
  · simp only [of_apply, h, and_self, ↓reduceIte]
    exact continuous_const
  · simp only [of_apply, h, ↓reduceIte]
    exact continuous_mega9W_elem c i j.succ

private lemma continuous_mega9KStar_elem (p : Mega9OuterParams) (i j : Fin 4) :
    Continuous (fun t : ℝ => mega9KStar p t i j) := by
  have hF : Continuous (fun t => mega9F p t) := by unfold mega9F; fun_prop
  have hK : Continuous (fun t => mega9K p t) := by
    unfold mega9K
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    fun_prop
  have hFee : Continuous (fun t => mega9Fee p t i j) := by
    unfold mega9Fee
    fin_cases i <;> fin_cases j <;>
      simp only [of_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, and_self, and_false, false_and, or_self, or_false,
        or_true, ↓reduceIte] <;>
      fun_prop
  have hG : Continuous (fun t =>
      (!![t - p.c, t ^ 2 - 1, t ^ 3 - 2 * t;
          -1, 0, 0; 0, -1, 0; 0, 0, -1] * p.L) i j) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
        Matrix.empty_val'] <;>
      fun_prop
  have hGt : Continuous (fun t =>
      (!![t - p.c, t ^ 2 - 1, t ^ 3 - 2 * t;
          -1, 0, 0; 0, -1, 0; 0, 0, -1] * p.L)ᵀ i j) := by
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
        Matrix.empty_val'] <;>
      fun_prop
  unfold mega9KStar
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact (((((hK.mul continuous_const).add hG).add hGt).add
    ((continuous_const.mul (continuous_id.sub continuous_const)).mul continuous_const)).sub
    hFee).add ((continuous_const.mul hF).mul continuous_const)

private lemma continuous_mega9P_elem (p : Mega9OuterParams) (i j : Fin 3) :
    Continuous (fun t : ℝ => mega9P p t i j) := by
  unfold mega9P
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private lemma continuous_mega9KE_elem (p : Mega9OuterParams) (i j : Fin 5) :
    Continuous (fun t : ℝ => mega9KE p t i j) := by
  have hF : Continuous (fun t => mega9F p t) := by unfold mega9F; fun_prop
  unfold mega9KE mega9Border
  fin_cases i <;> fin_cases j <;>
    simp only [of_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    fun_prop

private lemma continuous_mulVec_elem {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {A : X → Matrix (Fin m) (Fin n) ℝ} {v : X → Fin n → ℝ}
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (hv : ∀ j, Continuous (fun x => v x j)) (i : Fin m) :
    Continuous (fun x => (A x *ᵥ v x) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum Finset.univ fun j _ => (hA i j).mul (hv j)

private lemma continuous_intY_elem (i : Fin 3) :
    Continuous (fun q : ℝ × (Fin 9 → ℝ) => intY q.2 i) :=
  (continuous_apply _).comp continuous_snd

private lemma continuous_intZ1_elem (i : Fin 3) :
    Continuous (fun q : ℝ × (Fin 9 → ℝ) => intZ1 q.2 i) :=
  (continuous_apply _).comp continuous_snd

private lemma continuous_intZ2_elem (i : Fin 3) :
    Continuous (fun q : ℝ × (Fin 9 → ℝ) => intZ2 q.2 i) :=
  (continuous_apply _).comp continuous_snd

private lemma continuous_mega9Lift_elem {X : Type*} [TopologicalSpace X] {u : X → Fin 3 → ℝ}
    (hu : ∀ i, Continuous (fun x => u x i)) (j : Fin 4) :
    Continuous (fun x => mega9Lift (u x) j) := by
  fin_cases j
  · exact continuous_const
  · exact hu 0
  · exact hu 1
  · exact hu 2

private lemma continuousOn_intEnergy {p : Mega9OuterParams}
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef) (M : ℝ) :
    ContinuousOn (fun q : ℝ × (Fin 9 → ℝ) =>
      mega9Energy p q.1 (mega9W p.c q.1 *ᵥ mega9Lift (intY q.2))) (specBox 9 M) := by
  refine continuousOn_mega9Energy hV continuous_fst.continuousOn (fun _ hq => hq.1) fun i => ?_
  exact (continuous_mulVec_elem
    (fun a b => (continuous_mega9W_elem p.c a b).comp continuous_fst)
    (continuous_mega9Lift_elem continuous_intY_elem) i).continuousOn

private lemma continuousOn_extEnergy {p : Mega9OuterParams}
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef) :
    ContinuousOn (fun q : ℝ × (Fin 5 → ℝ) =>
      mega9Energy p q.1 (mega9WE *ᵥ q.2)) (specBox 5 1) := by
  refine continuousOn_mega9Energy hV continuous_fst.continuousOn (fun _ hq => hq.1) fun i => ?_
  exact (continuous_mulVec_elem (A := fun _ : ℝ × (Fin 5 → ℝ) => mega9WE)
    (fun _ _ => continuous_const)
    (fun j => (continuous_apply j).comp continuous_snd) i).continuousOn

private lemma continuousOn_devEnergy {p : Mega9OuterParams}
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef) :
    ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) =>
      mega9Energy p q.1 (mega9Wd p.c q.1 *ᵥ q.2)) (specBox 3 1) := by
  refine continuousOn_mega9Energy hV continuous_fst.continuousOn (fun _ hq => hq.1) fun i => ?_
  exact (continuous_mulVec_elem
    (fun a b => (continuous_mega9Wd_elem p.c a b).comp continuous_fst)
    (fun j => (continuous_apply j).comp continuous_snd) i).continuousOn

private lemma continuousOn_intStar {p : Mega9OuterParams} (M : ℝ)
    {u : (ℝ × (Fin 9 → ℝ)) → Fin 3 → ℝ} (hu : ∀ i, Continuous (fun q => u q i)) :
    ContinuousOn (fun q : ℝ × (Fin 9 → ℝ) =>
      mega9StarForm p q.1 (mega9Lift (u q))) (specBox 9 M) :=
  continuousOn_quad
    (fun i j => ((continuous_mega9KStar_elem p i j).comp continuous_fst).continuousOn)
    (fun i => (continuous_mega9Lift_elem hu i).continuousOn)
    (fun j => (continuous_mega9Lift_elem hu j).continuousOn)

private lemma continuousOn_intPair {p : Mega9OuterParams} (M : ℝ)
    {u v : (ℝ × (Fin 9 → ℝ)) → Fin 3 → ℝ}
    (hu : ∀ i, Continuous (fun q => u q i)) (hv : ∀ j, Continuous (fun q => v q j)) :
    ContinuousOn (fun q : ℝ × (Fin 9 → ℝ) =>
      mega9Pair p q.1 (u q) (v q)) (specBox 9 M) :=
  continuousOn_quad
    (fun i j => ((continuous_mega9P_elem p i j).comp continuous_fst).continuousOn)
    (fun i => (hu i).continuousOn)
    (fun j => (hv j).continuousOn)

private lemma continuousOn_devStar (p : Mega9OuterParams) :
    ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) =>
      mega9StarForm p q.1 (mega9Iota *ᵥ q.2)) (specBox 3 1) :=
  continuousOn_quad
    (fun i j => ((continuous_mega9KStar_elem p i j).comp continuous_fst).continuousOn)
    (fun i => (continuous_mulVec_elem (A := fun _ : ℝ × (Fin 3 → ℝ) => mega9Iota)
      (fun _ _ => continuous_const)
      (fun j => (continuous_apply j).comp continuous_snd) i).continuousOn)
    (fun j => (continuous_mulVec_elem (A := fun _ : ℝ × (Fin 3 → ℝ) => mega9Iota)
      (fun _ _ => continuous_const)
      (fun k => (continuous_apply k).comp continuous_snd) j).continuousOn)

private lemma continuousOn_devPair (p : Mega9OuterParams) :
    ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) =>
      mega9Pair p q.1 q.2 q.2) (specBox 3 1) :=
  continuousOn_quad
    (fun i j => ((continuous_mega9P_elem p i j).comp continuous_fst).continuousOn)
    (fun i => ((continuous_apply i).comp continuous_snd).continuousOn)
    (fun j => ((continuous_apply j).comp continuous_snd).continuousOn)

private lemma continuousOn_extKE (p : Mega9OuterParams) :
    ContinuousOn (fun q : ℝ × (Fin 5 → ℝ) =>
      q.2 ⬝ᵥ mega9KE p q.1 *ᵥ q.2) (specBox 5 1) :=
  continuousOn_quad
    (fun i j => ((continuous_mega9KE_elem p i j).comp continuous_fst).continuousOn)
    (fun i => ((continuous_apply i).comp continuous_snd).continuousOn)
    (fun j => ((continuous_apply j).comp continuous_snd).continuousOn)

private lemma continuousOn_extW :
    ContinuousOn (fun q : ℝ × (Fin 5 → ℝ) => q.1 * (q.2 0) ^ 2) (specBox 5 1) :=
  continuous_fst.continuousOn.mul (((continuous_apply 0).comp continuous_snd).continuousOn.pow 2)

private lemma continuousOn_intChart (M : ℝ) :
    ContinuousOn (fun q : ℝ × (Fin 9 → ℝ) => (intZ1 q.2 0) ^ 2) (specBox 9 M) :=
  ((continuous_intZ1_elem 0).pow 2).continuousOn

private lemma quad_smul {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (u : Fin n → ℝ) :
    (B *ᵥ (c • u)) ⬝ᵥ A *ᵥ (B *ᵥ (c • u)) = c ^ 2 * ((B *ᵥ u) ⬝ᵥ A *ᵥ (B *ᵥ u)) := by
  rw [mulVec_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

private lemma quad_id_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (u : Fin n → ℝ) :
    (c • u) ⬝ᵥ A *ᵥ (c • u) = c ^ 2 * (u ⬝ᵥ A *ᵥ u) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

private lemma extW_smul (t c : ℝ) (u : Fin 5 → ℝ) :
    t * ((c • u) 0) ^ 2 = c ^ 2 * (t * (u 0) ^ 2) := by
  simp only [Pi.smul_apply, smul_eq_mul]; ring

end Mega9Continuity

/-! ## Section 4: Finite-field spectral sequences and limit extraction -/

section FiniteFieldBridge

/-- Mask a residual vector outside the active residual coordinates. -/
private def maskRes (a : Replay) (res : Fin 64 → ℝ) : Fin 64 → ℝ := fun i =>
  if i ∈ residualFinset ∧ a.source.val i ≠ 0 then res i else 0

/-- Mask a long vector outside the active long coordinates. -/
private def maskLong (a : Replay) (l : Fin 25 → ℝ) : Fin 25 → ℝ := fun j =>
  if a.long j ≠ 0 then l j else 0

private lemma residualPart_mask (a : Replay) (res : Fin 64 → ℝ) (l : Fin 25 → ℝ) :
    residualPart a (maskRes a res) (maskLong a l) = residualPart a res l := by
  unfold residualPart dot
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    by_cases h0 : a.source.val i = 0
    · simp [h0]
    · simp [maskRes, hi, h0]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : a.long j = 0
    · simp [h0]
    · simp [maskLong, h0]

private lemma sourceCost_mask {a : Replay} {H : ℝ} (tr : ConvergentPrimeCliqueTraces a H)
    (p : Mega9OuterParams) (res : Fin 64 → ℝ) (l : Fin 25 → ℝ) (I P E W : ℝ) :
    sourceCost a p (chartMoments tr (maskRes a res)) (maskLong a l) I P E W =
      sourceCost a p (chartMoments tr res) l I P E W := by
  rw [sourceCost_chartMoments tr (maskRes a res), sourceCost_chartMoments tr res, residualPart_mask]

private lemma maskRes_abs_le {a : Replay} {res : Fin 64 → ℝ}
    (hshort : ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res i| ≤ 4) (i : Fin 64) :
    |maskRes a res i| ≤ 4 := by
  unfold maskRes
  split_ifs with h
  · exact hshort i h.1 h.2
  · norm_num

private lemma maskLong_abs_le {a : Replay} {l : Fin 25 → ℝ}
    (hlong : ∀ j : Fin 25, a.long j ≠ 0 → |l j| ≤ 4) (j : Fin 25) :
    |maskLong a l j| ≤ 4 := by
  unfold maskLong
  split_ifs with h
  · exact hlong j h
  · norm_num

/-- **Purely finite-dimensional finite-field chart sequence over a strict trace bundle `tr`.**
Contains no abstract measure spaces, no `Integrable` obligations, and no `AEMeasurable` fields:
only finite weighted sums over discrete spectral points in `[-2, 2]`, uniform pointwise bounds
on the interior vectors, uniform weighted `L²` bounds on the exterior and deviation vectors,
boxed residuals, and asymptotic `o(1)` identities as `k → ∞`. -/
structure FiniteFieldChartSequence (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : StrictConvergentPrimeCliqueTraces a H) where
  I : ℕ → Type
  J : ℕ → Type
  L : ℕ → Type
  ι : ℕ → Type
  [finI : ∀ k, Fintype (I k)]
  [finJ : ∀ k, Fintype (J k)]
  [finL : ∀ k, Fintype (L k)]
  [finRoot : ∀ k, Fintype (ι k)]
  α : ∀ k, I k → ℝ
  t : ∀ k, I k → ℝ
  y : ∀ k, I k → Fin 3 → ℝ
  z₁ : ∀ k, I k → Fin 3 → ℝ
  z₂ : ∀ k, I k → Fin 3 → ℝ
  β : ∀ k, J k → ℝ
  s : ∀ k, J k → ℝ
  w : ∀ k, J k → Fin 5 → ℝ
  γ : ∀ k, L k → ℝ
  r : ∀ k, L k → ℝ
  d : ∀ k, L k → Fin 3 → ℝ
  x : ∀ k, ι k → Fin 5 → ℝ
  v : ∀ k, ι k → Fin 5 → ℝ
  res : ℕ → Fin 64 → ℝ
  l : ℕ → Fin 25 → ℝ
  M : ℝ
  BE : ℝ
  BD : ℝ
  α_nonneg : ∀ k i, 0 ≤ α k i
  α_sum : ∀ k, ∑ i, α k i = 1
  t_mem : ∀ k i, t k i ∈ Set.Icc (-2 : ℝ) 2
  M_nonneg : 0 ≤ M
  y_bound : ∀ k i c, |y k i c| ≤ M
  z₁_bound : ∀ k i c, |z₁ k i c| ≤ M
  z₂_bound : ∀ k i c, |z₂ k i c| ≤ M
  β_nonneg : ∀ k j, 0 ≤ β k j
  s_mem : ∀ k j, s k j ∈ Set.Icc (-2 : ℝ) 2
  BE_nonneg : 0 ≤ BE
  w_l2_bound : ∀ k, ∑ j, β k j * sqNorm (w k j) ≤ BE
  γ_nonneg : ∀ k l, 0 ≤ γ k l
  r_mem : ∀ k l, r k l ∈ Set.Icc (-2 : ℝ) 2
  BD_nonneg : 0 ≤ BD
  d_l2_bound : ∀ k, ∑ l, γ k l * sqNorm (d k l) ≤ BD
  t_weak : ∀ f : ℝ → ℝ, Continuous f →
    Tendsto (fun k => ∑ i, α k i * f (t k i)) atTop
      (𝓝 (∫ u, f (u 0) ∂(tr.ν : Measure (Fin 5 → ℝ))))
  chart_tendsto :
    Tendsto (fun k => ∑ i, α k i * (z₁ k i 0) ^ 2) atTop (𝓝 (tr.m 2))
  hW_liminf : ∀ ε > 0, ∀ᶠ k in atTop,
    tr.m 57 - ε ≤ ∑ j, β k j * (s k j * (w k j 0) ^ 2)
  star_tendsto :
    Tendsto (fun k =>
      (∑ i, α k i * mega9StarForm p (t k i) (mega9Lift (y k i))) +
      (∑ l, γ k l * mega9StarForm p (r k l) (mega9Iota *ᵥ d k l)) -
      (∑ i, α k i * mega9StarForm p (t k i) (mega9Lift (z₁ k i)))) atTop (𝓝 0)
  pair_tendsto :
    Tendsto (fun k =>
      3 * (∑ i, α k i * mega9Pair p (t k i) (y k i) (y k i)) -
      (∑ l, γ k l * mega9Pair p (r k l) (d k l) (d k l)) -
      3 * (∑ i, α k i * mega9Pair p (t k i) (z₁ k i) (z₂ k i))) atTop (𝓝 0)
  upper_asymp : ∀ ε > 0, ∀ᶠ k in atTop,
    (∑ i, α k i * mega9Energy p (t k i) (mega9W p.c (t k i) *ᵥ mega9Lift (y k i))) +
    (∑ l, γ k l * mega9Energy p (r k l) (mega9Wd p.c (r k l) *ᵥ d k l)) +
    (∑ j, β k j * mega9Energy p (s k j) (mega9WE *ᵥ w k j)) ≤
    sourceCost a p (chartMoments tr.toConvergent (res k)) (l k)
      (∑ i, α k i * mega9StarForm (uncharged p) (t k i) (mega9Lift (z₁ k i)))
      (∑ i, α k i * mega9Pair p (t k i) (z₁ k i) (z₂ k i))
      (∑ j, β k j * (w k j ⬝ᵥ mega9KE (uncharged p) (s k j) *ᵥ w k j))
      (∑ j, β k j * (s k j * (w k j 0) ^ 2)) +
    (∑ i, (2 * (x k i ⬝ᵥ mega9ZV p *ᵥ v k i) -
      (x k i ⬝ᵥ p.xi *ᵥ x k i + 3 * (v k i ⬝ᵥ p.rho *ᵥ v k i)))) + ε
  short : ∀ k, ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res k i| ≤ 4
  long : ∀ k, ∀ j : Fin 25, a.long j ≠ 0 → |l k j| ≤ 4

namespace FiniteFieldChartSequence

attribute [instance] FiniteFieldChartSequence.finI FiniteFieldChartSequence.finJ
  FiniteFieldChartSequence.finL FiniteFieldChartSequence.finRoot

variable {a : Replay} {p : Mega9OuterParams} {H : ℝ}
  {tr : StrictConvergentPrimeCliqueTraces a H}

private def intProb (S : FiniteFieldChartSequence a p H tr) (k : ℕ) :
    ProbabilityMeasure (ℝ × (Fin 9 → ℝ)) :=
  ⟨discreteMeasure (S.α k) (fun i => (S.t k i, packInt (S.y k i) (S.z₁ k i) (S.z₂ k i))),
    isProbabilityMeasure_discreteMeasure (S.α_nonneg k) (S.α_sum k) _⟩

private lemma intProb_ae_mem (S : FiniteFieldChartSequence a p H tr) (k : ℕ) :
    ∀ᵐ q ∂(S.intProb k : Measure (ℝ × (Fin 9 → ℝ))), q ∈ specBox 9 S.M :=
  discreteMeasure_ae_mem _ fun i => ⟨S.t_mem k i, fun c _ =>
    abs_le.mp (packInt_abs_le (S.y_bound k i) (S.z₁_bound k i) (S.z₂_bound k i) c)⟩

private def extMass (S : FiniteFieldChartSequence a p H tr) (k : ℕ) : ℝ :=
  ∑ j, S.β k j * sqNorm (S.w k j)

private def devMass (S : FiniteFieldChartSequence a p H tr) (k : ℕ) : ℝ :=
  ∑ l, S.γ k l * sqNorm (S.d k l)

private def extProb (S : FiniteFieldChartSequence a p H tr) (k : ℕ) :
    ProbabilityMeasure (ℝ × (Fin 5 → ℝ)) :=
  homogProb (S.β k) (S.β_nonneg k) (S.s k) (S.w k)

private def devProb (S : FiniteFieldChartSequence a p H tr) (k : ℕ) :
    ProbabilityMeasure (ℝ × (Fin 3 → ℝ)) :=
  homogProb (S.γ k) (S.γ_nonneg k) (S.r k) (S.d k)

private lemma extMass_mem (S : FiniteFieldChartSequence a p H tr) (k : ℕ) :
    S.extMass k ∈ Set.Icc 0 S.BE :=
  ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (S.β_nonneg k _) (sqNorm_nonneg _), S.w_l2_bound k⟩

private lemma devMass_mem (S : FiniteFieldChartSequence a p H tr) (k : ℕ) :
    S.devMass k ∈ Set.Icc 0 S.BD :=
  ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (S.γ_nonneg k _) (sqNorm_nonneg _), S.d_l2_bound k⟩

private lemma integral_intProb (S : FiniteFieldChartSequence a p H tr) (k : ℕ)
    (φ : ℝ × (Fin 9 → ℝ) → ℝ) :
    ∫ q, φ q ∂(S.intProb k : Measure (ℝ × (Fin 9 → ℝ))) =
      ∑ i, S.α k i * φ (S.t k i, packInt (S.y k i) (S.z₁ k i) (S.z₂ k i)) :=
  integral_discreteMeasure (S.α_nonneg k) _ φ

private lemma exists_joint_subseq (S : FiniteFieldChartSequence a p H tr) :
    ∃ (φ : ℕ → ℕ)
      (μ : ProbabilityMeasure (ℝ × (Fin 9 → ℝ)))
      (ν₀ : ProbabilityMeasure (ℝ × (Fin 5 → ℝ)))
      (κ₀ : ProbabilityMeasure (ℝ × (Fin 3 → ℝ)))
      (ME MD : ℝ) (resLim : Fin 64 → ℝ) (lLim : Fin 25 → ℝ),
      StrictMono φ ∧
      Tendsto (fun k => S.intProb (φ k)) atTop (𝓝 μ) ∧
      (∀ᵐ q ∂(μ : Measure (ℝ × (Fin 9 → ℝ))), q ∈ specBox 9 S.M) ∧
      Tendsto (fun k => S.extProb (φ k)) atTop (𝓝 ν₀) ∧
      (∀ᵐ q ∂(ν₀ : Measure (ℝ × (Fin 5 → ℝ))), q ∈ specBox 5 1) ∧
      Tendsto (fun k => S.devProb (φ k)) atTop (𝓝 κ₀) ∧
      (∀ᵐ q ∂(κ₀ : Measure (ℝ × (Fin 3 → ℝ))), q ∈ specBox 3 1) ∧
      0 ≤ ME ∧ Tendsto (fun k => S.extMass (φ k)) atTop (𝓝 ME) ∧
      0 ≤ MD ∧ Tendsto (fun k => S.devMass (φ k)) atTop (𝓝 MD) ∧
      (∀ i, |resLim i| ≤ 4) ∧ Tendsto (fun k => maskRes a (S.res (φ k))) atTop (𝓝 resLim) ∧
      (∀ j, |lLim j| ≤ 4) ∧ Tendsto (fun k => maskLong a (S.l (φ k))) atTop (𝓝 lLim) := by
  obtain ⟨σ₁, μ, hσ₁, hμ, hμ_supp⟩ :=
    exists_weakLimit_of_compact_support (isCompact_specBox 9 S.M) S.intProb S.intProb_ae_mem
  obtain ⟨σ₂, ν₀, hσ₂, hν₀, hν₀_supp⟩ :=
    exists_weakLimit_of_compact_support (isCompact_specBox 5 1)
      (fun k => S.extProb (σ₁ k)) (fun k => homogProb_ae_mem_specBox _ (S.s_mem _) _)
  obtain ⟨σ₃, κ₀, hσ₃, hκ₀, hκ₀_supp⟩ :=
    exists_weakLimit_of_compact_support (isCompact_specBox 3 1)
      (fun k => S.devProb (σ₁ (σ₂ k))) (fun k => homogProb_ae_mem_specBox _ (S.r_mem _) _)
  let ψ₃ : ℕ → ℕ := fun k => σ₁ (σ₂ (σ₃ k))
  have hψ₃ : StrictMono ψ₃ := hσ₁.comp (hσ₂.comp hσ₃)
  let boxM : Set ((ℝ × ℝ) × ((Fin 64 → ℝ) × (Fin 25 → ℝ))) :=
    (Set.Icc 0 S.BE ×ˢ Set.Icc 0 S.BD) ×ˢ
      ((Set.univ.pi fun _ : Fin 64 => Set.Icc (-4 : ℝ) 4) ×ˢ
        (Set.univ.pi fun _ : Fin 25 => Set.Icc (-4 : ℝ) 4))
  have hcompM : IsCompact boxM :=
    (isCompact_Icc.prod isCompact_Icc).prod
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc))
  let seqM : ℕ → (ℝ × ℝ) × ((Fin 64 → ℝ) × (Fin 25 → ℝ)) :=
    fun k => ((S.extMass (ψ₃ k), S.devMass (ψ₃ k)),
      (maskRes a (S.res (ψ₃ k)), maskLong a (S.l (ψ₃ k))))
  have hmemM : ∀ k, seqM k ∈ boxM := fun k =>
    ⟨⟨S.extMass_mem (ψ₃ k), S.devMass_mem (ψ₃ k)⟩,
      ⟨fun i _ => abs_le.mp (maskRes_abs_le (S.short (ψ₃ k)) i),
        fun j _ => abs_le.mp (maskLong_abs_le (S.long (ψ₃ k)) j)⟩⟩
  obtain ⟨⟨⟨ME, MD⟩, ⟨resLim, lLim⟩⟩, hlimM, σ₄, hσ₄, htendM⟩ := hcompM.isSeqCompact hmemM
  let φ : ℕ → ℕ := fun k => ψ₃ (σ₄ k)
  have hφ : StrictMono φ := hψ₃.comp hσ₄
  have hME_t : Tendsto (fun k => S.extMass (φ k)) atTop (𝓝 ME) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp htendM
  have hMD_t : Tendsto (fun k => S.devMass (φ k)) atTop (𝓝 MD) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp htendM
  have hres_t : Tendsto (fun k => maskRes a (S.res (φ k))) atTop (𝓝 resLim) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp htendM
  have hl_t : Tendsto (fun k => maskLong a (S.l (φ k))) atTop (𝓝 lLim) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp htendM
  exact ⟨φ, μ, ν₀, κ₀, ME, MD, resLim, lLim, hφ,
    hμ.comp (hσ₂.comp (hσ₃.comp hσ₄)).tendsto_atTop, hμ_supp,
    hν₀.comp (hσ₃.comp hσ₄).tendsto_atTop, hν₀_supp,
    hκ₀.comp hσ₄.tendsto_atTop, hκ₀_supp,
    hlimM.1.1.1, hME_t, hlimM.1.2.1, hMD_t,
    fun i => abs_le.mpr (hlimM.2.1 i (Set.mem_univ i)), hres_t,
    fun j => abs_le.mpr (hlimM.2.2 j (Set.mem_univ j)), hl_t⟩

private lemma tendsto_scaled_ext (S : FiniteFieldChartSequence a p H tr)
    {φ : ℕ → ℕ} {ν₀ : ProbabilityMeasure (ℝ × (Fin 5 → ℝ))} {ME : ℝ}
    (hME : 0 ≤ ME) (hME_t : Tendsto (fun k => S.extMass (φ k)) atTop (𝓝 ME))
    (hν₀ : Tendsto (fun k => S.extProb (φ k)) atTop (𝓝 ν₀))
    (hν₀_supp : ∀ᵐ q ∂(ν₀ : Measure (ℝ × (Fin 5 → ℝ))), q ∈ specBox 5 1)
    {Q : ℝ × (Fin 5 → ℝ) → ℝ} (hQ_cont : ContinuousOn Q (specBox 5 1))
    (hQ_hom : ∀ (t c : ℝ) (u : Fin 5 → ℝ), Q (t, c • u) = c ^ 2 * Q (t, u)) :
    Tendsto (fun k => ∑ j, S.β (φ k) j * Q (S.s (φ k) j, S.w (φ k) j)) atTop
      (𝓝 (∫ q, Q q ∂(ENNReal.ofReal ME • (ν₀ : Measure (ℝ × (Fin 5 → ℝ)))))) := by
  have h1 := hME_t.mul (tendsto_integral_specBox (by norm_num) hν₀
    (fun k => homogProb_ae_mem_specBox _ (S.s_mem _) _) hν₀_supp hQ_cont)
  have hlim : ME * ∫ q, Q q ∂(ν₀ : Measure (ℝ × (Fin 5 → ℝ))) =
      ∫ q, Q q ∂(ENNReal.ofReal ME • (ν₀ : Measure (ℝ × (Fin 5 → ℝ)))) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hME, smul_eq_mul]
  rw [hlim] at h1
  exact h1.congr fun k => mass_mul_integral_homogProb (S.β_nonneg (φ k)) _ _ Q hQ_hom

private lemma tendsto_scaled_dev (S : FiniteFieldChartSequence a p H tr)
    {φ : ℕ → ℕ} {κ₀ : ProbabilityMeasure (ℝ × (Fin 3 → ℝ))} {MD : ℝ}
    (hMD : 0 ≤ MD) (hMD_t : Tendsto (fun k => S.devMass (φ k)) atTop (𝓝 MD))
    (hκ₀ : Tendsto (fun k => S.devProb (φ k)) atTop (𝓝 κ₀))
    (hκ₀_supp : ∀ᵐ q ∂(κ₀ : Measure (ℝ × (Fin 3 → ℝ))), q ∈ specBox 3 1)
    {Q : ℝ × (Fin 3 → ℝ) → ℝ} (hQ_cont : ContinuousOn Q (specBox 3 1))
    (hQ_hom : ∀ (t c : ℝ) (u : Fin 3 → ℝ), Q (t, c • u) = c ^ 2 * Q (t, u)) :
    Tendsto (fun k => ∑ l, S.γ (φ k) l * Q (S.r (φ k) l, S.d (φ k) l)) atTop
      (𝓝 (∫ q, Q q ∂(ENNReal.ofReal MD • (κ₀ : Measure (ℝ × (Fin 3 → ℝ)))))) := by
  have h1 := hMD_t.mul (tendsto_integral_specBox (by norm_num) hκ₀
    (fun k => homogProb_ae_mem_specBox _ (S.r_mem _) _) hκ₀_supp hQ_cont)
  have hlim : MD * ∫ q, Q q ∂(κ₀ : Measure (ℝ × (Fin 3 → ℝ))) =
      ∫ q, Q q ∂(ENNReal.ofReal MD • (κ₀ : Measure (ℝ × (Fin 3 → ℝ)))) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hMD, smul_eq_mul]
  rw [hlim] at h1
  exact h1.congr fun k => mass_mul_integral_homogProb (S.γ_nonneg (φ k)) _ _ Q hQ_hom

private lemma tendsto_sourceCost {resSeq : ℕ → Fin 64 → ℝ} {lSeq : ℕ → Fin 25 → ℝ}
    {ISeq PSeq ESeq WSeq : ℕ → ℝ} {resLim : Fin 64 → ℝ} {lLim : Fin 25 → ℝ}
    {ILim PLim ELim WLim : ℝ}
    (hres : Tendsto resSeq atTop (𝓝 resLim)) (hl : Tendsto lSeq atTop (𝓝 lLim))
    (hI : Tendsto ISeq atTop (𝓝 ILim)) (hP : Tendsto PSeq atTop (𝓝 PLim))
    (hE : Tendsto ESeq atTop (𝓝 ELim)) (hW : Tendsto WSeq atTop (𝓝 WLim)) :
    Tendsto (fun k => sourceCost a p (chartMoments tr.toConvergent (resSeq k)) (lSeq k)
      (ISeq k) (PSeq k) (ESeq k) (WSeq k)) atTop
      (𝓝 (sourceCost a p (chartMoments tr.toConvergent resLim) lLim ILim PLim ELim WLim)) := by
  have hresSum : Tendsto (fun k => ∑ i ∈ residualFinset, (a.source.val i : ℝ) * resSeq k i)
      atTop (𝓝 (∑ i ∈ residualFinset, (a.source.val i : ℝ) * resLim i)) :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hres) i)
  have hlSum : Tendsto (fun k => ∑ j : Fin 25, (a.long j : ℝ) * lSeq k j)
      atTop (𝓝 (∑ j : Fin 25, (a.long j : ℝ) * lLim j)) :=
    tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hl) j)
  have hW1 : Tendsto (fun k => 2 * p.gamma * (2 * WSeq k - p.c *
      chartMoments tr.toConvergent 0 1 - chartMoments tr.toConvergent 0 3)) atTop
      (𝓝 (2 * p.gamma * (2 * WLim - p.c *
        chartMoments tr.toConvergent 0 1 - chartMoments tr.toConvergent 0 3))) :=
    tendsto_const_nhds.mul (((tendsto_const_nhds.mul hW).sub tendsto_const_nhds).sub
      tendsto_const_nhds)
  have hW2 : Tendsto (fun k => 3 * p.zeta * (WSeq k - p.c *
      chartMoments tr.toConvergent 0 1 - chartMoments tr.toConvergent 0 3)) atTop
      (𝓝 (3 * p.zeta * (WLim - p.c *
        chartMoments tr.toConvergent 0 1 - chartMoments tr.toConvergent 0 3))) :=
    tendsto_const_nhds.mul ((hW.sub tendsto_const_nhds).sub tendsto_const_nhds)
  let C0 : ℝ :=
    value a.source (chartMoments tr.toConvergent 0) + dot a.long 0 -
      a.paths (chartMoments tr.toConvergent 0) -
      6 * p.theta * (p.c ^ 3 + 2 * p.c * chartMoments tr.toConvergent 0 1 +
        chartMoments tr.toConvergent 0 3)
  have hcomb := (((((tendsto_const_nhds (x := C0)).sub hW1).sub hW2).sub hI).sub
    ((tendsto_const_nhds (x := (3 : ℝ))).mul hP)).sub hE |>.add (hresSum.add hlSum)
  rw [sourceCost_chartMoments tr.toConvergent resLim]
  refine hcomb.congr fun k => ?_
  rw [sourceCost_chartMoments tr.toConvergent (resSeq k)]
  simp only [C0, sourceCost, residualPart, dot]

private lemma law_fst_eq (S : FiniteFieldChartSequence a p H tr)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {μ : ProbabilityMeasure (ℝ × (Fin 9 → ℝ))}
    (hμ : Tendsto (fun k => S.intProb (φ k)) atTop (𝓝 μ)) :
    (μ : Measure (ℝ × (Fin 9 → ℝ))).map Prod.fst =
      (tr.ν : Measure (Fin 5 → ℝ)).map (fun u => u 0) := by
  have hprob₁ : IsProbabilityMeasure ((μ : Measure (ℝ × (Fin 9 → ℝ))).map Prod.fst) := by
    constructor
    rw [Measure.map_apply continuous_fst.measurable MeasurableSet.univ]
    simp
  have hprob₂ : IsProbabilityMeasure ((tr.ν : Measure (Fin 5 → ℝ)).map (fun u => u 0)) :=
    isProbabilityMeasure_marginal0 (tr.ν : Measure (Fin 5 → ℝ))
  refine probMeasure_eq_of_forall_integral_bcf_eq ⟨_, hprob₁⟩ ⟨_, hprob₂⟩ fun f => ?_
  change ∫ x, f x ∂((μ : Measure (ℝ × (Fin 9 → ℝ))).map Prod.fst) =
    ∫ x, f x ∂((tr.ν : Measure (Fin 5 → ℝ)).map (fun u => u 0))
  rw [integral_map continuous_fst.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (measurable_pi_apply 0).aemeasurable f.continuous.aestronglyMeasurable]
  let g : BoundedContinuousFunction (ℝ × (Fin 9 → ℝ)) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun q => f q.1)
      (f.continuous.comp continuous_fst) ‖f‖ (fun q => f.norm_coe_le_norm q.1)
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) g
  have h2 := (S.t_weak f f.continuous).comp hφ.tendsto_atTop
  have h1' : Tendsto (fun k => ∑ i, S.α (φ k) i * f (S.t (φ k) i)) atTop
      (𝓝 (∫ q, f q.1 ∂(μ : Measure (ℝ × (Fin 9 → ℝ))))) :=
    h1.congr fun k => S.integral_intProb (φ k) g
  exact tendsto_nhds_unique h1' h2

/-- **Main spectral limit bridge.** Every finite-field chart sequence `S` over a strict trace
bundle `tr` yields a `StrictLimitingChartEstimate a p H tr`, whenever `p.V` is positive definite
on `[-1, 1]` and `mega9DissentingBlock p` is positive definite. -/
theorem toStrictLimitingChartEstimate (S : FiniteFieldChartSequence a p H tr)
    (hV : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (p.V s).PosDef)
    (hBlock : (mega9DissentingBlock p).PosDef) :
    Nonempty (StrictLimitingChartEstimate a p H tr) := by
  obtain ⟨φ, μ, ν₀, κ₀, ME, MD, resLim, lLim, hφ, hμ, hμ_supp, hν₀, hν₀_supp, hκ₀, hκ₀_supp,
    hME, hME_t, hMD, hMD_t, hres_bd, hres_t, hl_bd, hl_t⟩ := S.exists_joint_subseq
  let ν : Measure (ℝ × (Fin 5 → ℝ)) := ENNReal.ofReal ME • (ν₀ : Measure (ℝ × (Fin 5 → ℝ)))
  let κ : Measure (ℝ × (Fin 3 → ℝ)) := ENNReal.ofReal MD • (κ₀ : Measure (ℝ × (Fin 3 → ℝ)))
  have hν_fin : IsFiniteMeasure ν := ⟨by
    simp only [ν, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.ofReal_lt_top⟩
  have hκ_fin : IsFiniteMeasure κ := ⟨by
    simp only [κ, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.ofReal_lt_top⟩
  have hν_supp : ∀ᵐ q ∂ν, q ∈ specBox 5 1 := by
    rw [ae_iff] at hν₀_supp ⊢
    change (ENNReal.ofReal ME • (ν₀ : Measure (ℝ × (Fin 5 → ℝ)))) {q | q ∉ specBox 5 1} = 0
    rw [smul_apply, hν₀_supp, smul_zero]
  have hκ_supp : ∀ᵐ q ∂κ, q ∈ specBox 3 1 := by
    rw [ae_iff] at hκ₀_supp ⊢
    change (ENNReal.ofReal MD • (κ₀ : Measure (ℝ × (Fin 3 → ℝ)))) {q | q ∉ specBox 3 1} = 0
    rw [smul_apply, hκ₀_supp, smul_zero]
  have hint_t : ∀ {ψ : ℝ × (Fin 9 → ℝ) → ℝ}, ContinuousOn ψ (specBox 9 S.M) →
      Tendsto (fun k => ∑ i, S.α (φ k) i *
          ψ (S.t (φ k) i, packInt (S.y (φ k) i) (S.z₁ (φ k) i) (S.z₂ (φ k) i))) atTop
        (𝓝 (∫ q, ψ q ∂(μ : Measure (ℝ × (Fin 9 → ℝ))))) := fun hψ =>
    (tendsto_integral_specBox S.M_nonneg hμ (fun k => S.intProb_ae_mem (φ k)) hμ_supp hψ).congr
      fun k => S.integral_intProb (φ k) _
  have hIE := hint_t (continuousOn_intEnergy hV S.M)
  simp only [intY_packInt] at hIE
  have hISy := hint_t (continuousOn_intStar (p := p) S.M continuous_intY_elem)
  simp only [intY_packInt] at hISy
  have hISz := hint_t (continuousOn_intStar (p := p) S.M continuous_intZ1_elem)
  simp only [intZ1_packInt] at hISz
  have hISu := hint_t (continuousOn_intStar (p := uncharged p) S.M continuous_intZ1_elem)
  simp only [intZ1_packInt] at hISu
  have hIPy := hint_t (continuousOn_intPair (p := p) S.M continuous_intY_elem continuous_intY_elem)
  simp only [intY_packInt] at hIPy
  have hIPz := hint_t (continuousOn_intPair (p := p) S.M continuous_intZ1_elem
    continuous_intZ2_elem)
  simp only [intZ1_packInt, intZ2_packInt] at hIPz
  have hChart := hint_t (continuousOn_intChart S.M)
  simp only [intZ1_packInt] at hChart
  have hEE := S.tendsto_scaled_ext hME hME_t hν₀ hν₀_supp (continuousOn_extEnergy hV)
    (fun t c u => quad_smul _ mega9WE c u)
  have hEW := S.tendsto_scaled_ext hME hME_t hν₀ hν₀_supp continuousOn_extW extW_smul
  have hEU := S.tendsto_scaled_ext hME hME_t hν₀ hν₀_supp (continuousOn_extKE (uncharged p))
    (fun t c u => quad_id_smul _ c u)
  have hDE := S.tendsto_scaled_dev hMD hMD_t hκ₀ hκ₀_supp (continuousOn_devEnergy hV)
    (fun t c u => quad_smul _ (mega9Wd p.c t) c u)
  have hDS := S.tendsto_scaled_dev hMD hMD_t hκ₀ hκ₀_supp (continuousOn_devStar p)
    (fun t c u => quad_smul _ mega9Iota c u)
  have hDP := S.tendsto_scaled_dev hMD hMD_t hκ₀ hκ₀_supp (continuousOn_devPair p)
    (fun t c u => quad_id_smul _ c u)
  refine ⟨{
    Ω := ℝ × (Fin 9 → ℝ)
    Γ := ℝ × (Fin 5 → ℝ)
    Λ := ℝ × (Fin 3 → ℝ)
    ι := PEmpty
    μ := (μ : Measure (ℝ × (Fin 9 → ℝ)))
    ν := ν
    κ := κ
    t := Prod.fst
    s := Prod.fst
    r := Prod.fst
    y := fun q => intY q.2
    z₁ := fun q => intZ1 q.2
    z₂ := fun q => intZ2 q.2
    w := Prod.snd
    d := Prod.snd
    x := PEmpty.elim
    v := PEmpty.elim
    res := resLim
    l := lLim
    tMeas := continuous_fst.aemeasurable
    law := S.law_fst_eq hφ hμ
    chart := tendsto_nhds_unique hChart (S.chart_tendsto.comp hφ.tendsto_atTop)
    hW := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev := hφ.tendsto_atTop.eventually (S.hW_liminf ε hε)
      have hle : tr.m 57 - ε ≤ ∫ q, q.1 * (q.2 0) ^ 2 ∂ν := ge_of_tendsto hEW hev
      rw [tr.toConvergent_m]
      linarith
    hs := hν_supp.mono fun _ hq => hq.1
    hu := hκ_supp.mono fun _ hq => hq.1
    ii := integrable_of_continuousOn_specBox S.M_nonneg hμ_supp (continuousOn_intEnergy hV S.M)
    ie := integrable_of_continuousOn_specBox (by norm_num) hν_supp (continuousOn_extEnergy hV)
    idv := integrable_of_continuousOn_specBox (by norm_num) hκ_supp (continuousOn_devEnergy hV)
    ik := integrable_of_continuousOn_specBox S.M_nonneg hμ_supp
      (continuousOn_intStar S.M continuous_intY_elem)
    ip := integrable_of_continuousOn_specBox S.M_nonneg hμ_supp
      (continuousOn_intPair S.M continuous_intY_elem continuous_intY_elem)
    ikd := integrable_of_continuousOn_specBox (by norm_num) hκ_supp (continuousOn_devStar p)
    ipd := integrable_of_continuousOn_specBox (by norm_num) hκ_supp (continuousOn_devPair p)
    ike := integrable_of_continuousOn_specBox (by norm_num) hν_supp (continuousOn_extKE p)
    iChart := integrable_of_continuousOn_specBox S.M_nonneg hμ_supp (continuousOn_intChart S.M)
    iW := integrable_of_continuousOn_specBox (by norm_num) hν_supp continuousOn_extW
    iInside := integrable_of_continuousOn_specBox S.M_nonneg hμ_supp
      (continuousOn_intStar (p := uncharged p) S.M continuous_intZ1_elem)
    iOutside := integrable_of_continuousOn_specBox (by norm_num) hν_supp
      (continuousOn_extKE (uncharged p))
    star := by
      have h0 := tendsto_nhds_unique ((hISy.add hDS).sub hISz)
        (S.star_tendsto.comp hφ.tendsto_atTop)
      linarith
    pair := by
      have h0 := tendsto_nhds_unique (((tendsto_const_nhds.mul hIPy).sub hDP).sub
        (tendsto_const_nhds.mul hIPz)) (S.pair_tendsto.comp hφ.tendsto_atTop)
      linarith
    upper := by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      have hLHS := (hIE.add hDE).add hEE
      have hRHS := tendsto_sourceCost (a := a) (p := p) (tr := tr) hres_t hl_t hISu hIPz hEU hEW
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev := hφ.tendsto_atTop.eventually (S.upper_asymp ε hε)
      have hle : ∀ᶠ k in atTop,
          (∑ i, S.α (φ k) i *
            mega9Energy p (S.t (φ k) i) (mega9W p.c (S.t (φ k) i) *ᵥ mega9Lift (S.y (φ k) i))) +
          (∑ l, S.γ (φ k) l *
            mega9Energy p (S.r (φ k) l) (mega9Wd p.c (S.r (φ k) l) *ᵥ S.d (φ k) l)) +
          (∑ j, S.β (φ k) j * mega9Energy p (S.s (φ k) j) (mega9WE *ᵥ S.w (φ k) j)) ≤
          sourceCost a p (chartMoments tr.toConvergent (maskRes a (S.res (φ k))))
            (maskLong a (S.l (φ k)))
            (∑ i, S.α (φ k) i *
              mega9StarForm (uncharged p) (S.t (φ k) i) (mega9Lift (S.z₁ (φ k) i)))
            (∑ i, S.α (φ k) i * mega9Pair p (S.t (φ k) i) (S.z₁ (φ k) i) (S.z₂ (φ k) i))
            (∑ j, S.β (φ k) j * (S.w (φ k) j ⬝ᵥ mega9KE (uncharged p) (S.s (φ k) j) *ᵥ S.w (φ k) j))
            (∑ j, S.β (φ k) j * (S.s (φ k) j * (S.w (φ k) j 0) ^ 2)) + ε := by
        filter_upwards [hev] with k hk
        rw [sourceCost_mask]
        have hroot : ∑ i, (2 * (S.x (φ k) i ⬝ᵥ mega9ZV p *ᵥ S.v (φ k) i) -
            (S.x (φ k) i ⬝ᵥ p.xi *ᵥ S.x (φ k) i +
              3 * (S.v (φ k) i ⬝ᵥ p.rho *ᵥ S.v (φ k) i))) ≤ 0 :=
          Finset.sum_nonpos fun i _ => by
            linarith [mega9_dissenting_block_bound hBlock (S.x (φ k) i) (S.v (φ k) i)]
        linarith
      exact le_of_tendsto_of_tendsto hLHS (hRHS.add tendsto_const_nhds) hle
    short := fun i _ _ => hres_bd i
    long := fun j _ => hl_bd j }⟩

/-- Constructor at zero residuals when the finite-field source estimate holds at
`chartMoments tr.toConvergent 0` and `l = 0` (either with or without the rounding margin). -/
def ofZeroResidual
    {I J L ι : ℕ → Type} [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
    [∀ k, Fintype (L k)] [∀ k, Fintype (ι k)]
    (α : ∀ k, I k → ℝ) (t : ∀ k, I k → ℝ) (y z₁ z₂ : ∀ k, I k → Fin 3 → ℝ)
    (β : ∀ k, J k → ℝ) (s : ∀ k, J k → ℝ) (w : ∀ k, J k → Fin 5 → ℝ)
    (γ : ∀ k, L k → ℝ) (r : ∀ k, L k → ℝ) (d : ∀ k, L k → Fin 3 → ℝ)
    (x v : ∀ k, ι k → Fin 5 → ℝ) (M BE BD : ℝ)
    (α_nonneg : ∀ k i, 0 ≤ α k i) (α_sum : ∀ k, ∑ i, α k i = 1)
    (t_mem : ∀ k i, t k i ∈ Set.Icc (-2 : ℝ) 2) (M_nonneg : 0 ≤ M)
    (y_bound : ∀ k i c, |y k i c| ≤ M) (z₁_bound : ∀ k i c, |z₁ k i c| ≤ M)
    (z₂_bound : ∀ k i c, |z₂ k i c| ≤ M)
    (β_nonneg : ∀ k j, 0 ≤ β k j) (s_mem : ∀ k j, s k j ∈ Set.Icc (-2 : ℝ) 2)
    (BE_nonneg : 0 ≤ BE) (w_l2_bound : ∀ k, ∑ j, β k j * sqNorm (w k j) ≤ BE)
    (γ_nonneg : ∀ k l, 0 ≤ γ k l) (r_mem : ∀ k l, r k l ∈ Set.Icc (-2 : ℝ) 2)
    (BD_nonneg : 0 ≤ BD) (d_l2_bound : ∀ k, ∑ l, γ k l * sqNorm (d k l) ≤ BD)
    (t_weak : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun k => ∑ i, α k i * f (t k i)) atTop
        (𝓝 (∫ u, f (u 0) ∂(tr.ν : Measure (Fin 5 → ℝ)))))
    (chart_tendsto : Tendsto (fun k => ∑ i, α k i * (z₁ k i 0) ^ 2) atTop (𝓝 (tr.m 2)))
    (hW_liminf : ∀ ε > 0, ∀ᶠ k in atTop, tr.m 57 - ε ≤ ∑ j, β k j * (s k j * (w k j 0) ^ 2))
    (star_tendsto : Tendsto (fun k =>
      (∑ i, α k i * mega9StarForm p (t k i) (mega9Lift (y k i))) +
      (∑ l, γ k l * mega9StarForm p (r k l) (mega9Iota *ᵥ d k l)) -
      (∑ i, α k i * mega9StarForm p (t k i) (mega9Lift (z₁ k i)))) atTop (𝓝 0))
    (pair_tendsto : Tendsto (fun k =>
      3 * (∑ i, α k i * mega9Pair p (t k i) (y k i) (y k i)) -
      (∑ l, γ k l * mega9Pair p (r k l) (d k l) (d k l)) -
      3 * (∑ i, α k i * mega9Pair p (t k i) (z₁ k i) (z₂ k i))) atTop (𝓝 0))
    (upper_asymp : ∀ ε > 0, ∀ᶠ k in atTop,
      (∑ i, α k i * mega9Energy p (t k i) (mega9W p.c (t k i) *ᵥ mega9Lift (y k i))) +
      (∑ l, γ k l * mega9Energy p (r k l) (mega9Wd p.c (r k l) *ᵥ d k l)) +
      (∑ j, β k j * mega9Energy p (s k j) (mega9WE *ᵥ w k j)) ≤
      sourceCost a p (chartMoments tr.toConvergent 0) 0
        (∑ i, α k i * mega9StarForm (uncharged p) (t k i) (mega9Lift (z₁ k i)))
        (∑ i, α k i * mega9Pair p (t k i) (z₁ k i) (z₂ k i))
        (∑ j, β k j * (w k j ⬝ᵥ mega9KE (uncharged p) (s k j) *ᵥ w k j))
        (∑ j, β k j * (s k j * (w k j 0) ^ 2)) +
      (∑ i, (2 * (x k i ⬝ᵥ mega9ZV p *ᵥ v k i) -
        (x k i ⬝ᵥ p.xi *ᵥ x k i + 3 * (v k i ⬝ᵥ p.rho *ᵥ v k i)))) + ε) :
    FiniteFieldChartSequence a p H tr where
  I := I
  J := J
  L := L
  ι := ι
  α := α
  t := t
  y := y
  z₁ := z₁
  z₂ := z₂
  β := β
  s := s
  w := w
  γ := γ
  r := r
  d := d
  x := x
  v := v
  res := fun _ => 0
  l := fun _ => 0
  M := M
  BE := BE
  BD := BD
  α_nonneg := α_nonneg
  α_sum := α_sum
  t_mem := t_mem
  M_nonneg := M_nonneg
  y_bound := y_bound
  z₁_bound := z₁_bound
  z₂_bound := z₂_bound
  β_nonneg := β_nonneg
  s_mem := s_mem
  BE_nonneg := BE_nonneg
  w_l2_bound := w_l2_bound
  γ_nonneg := γ_nonneg
  r_mem := r_mem
  BD_nonneg := BD_nonneg
  d_l2_bound := d_l2_bound
  t_weak := t_weak
  chart_tendsto := chart_tendsto
  hW_liminf := hW_liminf
  star_tendsto := star_tendsto
  pair_tendsto := pair_tendsto
  upper_asymp := upper_asymp
  short := fun _ => zero_short_boxes
  long := fun _ => zero_long_boxes

/-- Any finite-field source bound at zero residual with margin `residualRoundingRHS a` implies
the asymptotic `upper` bound at every sequence of residuals obeying the live box bounds. -/
theorem upper_asymp_of_coreMargin {I P E W L X : ℕ → ℝ}
    {res : ℕ → Fin 64 → ℝ} {l : ℕ → Fin 25 → ℝ}
    (hmargin : ∀ ε > 0, ∀ᶠ k in atTop,
      L k + (residualRoundingRHS a : ℝ) ≤
        sourceCost a p (chartMoments tr.toConvergent 0) 0 (I k) (P k) (E k) (W k) + X k + ε)
    (hshort : ∀ k, ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res k i| ≤ 4)
    (hlong : ∀ k, ∀ j : Fin 25, a.long j ≠ 0 → |l k j| ≤ 4) :
    ∀ ε > 0, ∀ᶠ k in atTop,
      L k ≤ sourceCost a p (chartMoments tr.toConvergent (res k)) (l k)
        (I k) (P k) (E k) (W k) + X k + ε := by
  intro ε hε
  filter_upwards [hmargin ε hε] with k hk
  have h := upper_of_coreMargin tr.toConvergent (res k) p (l := l k)
    (I := I k) (P := P k) (E := E k) (W := W k) (L := L k) (X := X k + ε)
    (by linarith) (hshort k) (hlong k)
  linarith

/-- **Non-vacuity / constant-model sanity theorem.** Any single finite-dimensional discrete model
satisfying the exact discrete spectral chart relations produces a valid `FiniteFieldChartSequence`
with automatically derived uniform bounds `M`, `BE`, and `BD`. -/
def ofConstant
    {I J L ι : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype ι]
    (α : I → ℝ) (t : I → ℝ) (y z₁ z₂ : I → Fin 3 → ℝ)
    (β : J → ℝ) (s : J → ℝ) (w : J → Fin 5 → ℝ)
    (γ : L → ℝ) (r : L → ℝ) (d : L → Fin 3 → ℝ)
    (x v : ι → Fin 5 → ℝ) (res : Fin 64 → ℝ) (l : Fin 25 → ℝ)
    (α_nonneg : ∀ i, 0 ≤ α i) (α_sum : ∑ i, α i = 1)
    (t_mem : ∀ i, t i ∈ Set.Icc (-2 : ℝ) 2)
    (β_nonneg : ∀ j, 0 ≤ β j) (s_mem : ∀ j, s j ∈ Set.Icc (-2 : ℝ) 2)
    (γ_nonneg : ∀ k, 0 ≤ γ k) (r_mem : ∀ k, r k ∈ Set.Icc (-2 : ℝ) 2)
    (t_eq : ∀ f : ℝ → ℝ, Continuous f →
      ∑ i, α i * f (t i) = ∫ u, f (u 0) ∂(tr.ν : Measure (Fin 5 → ℝ)))
    (chart_eq : ∑ i, α i * (z₁ i 0) ^ 2 = tr.m 2)
    (hW_le : tr.m 57 ≤ ∑ j, β j * (s j * (w j 0) ^ 2))
    (star_eq :
      (∑ i, α i * mega9StarForm p (t i) (mega9Lift (y i))) +
      (∑ k, γ k * mega9StarForm p (r k) (mega9Iota *ᵥ d k)) =
      ∑ i, α i * mega9StarForm p (t i) (mega9Lift (z₁ i)))
    (pair_eq :
      3 * (∑ i, α i * mega9Pair p (t i) (y i) (y i)) -
      (∑ k, γ k * mega9Pair p (r k) (d k) (d k)) =
      3 * ∑ i, α i * mega9Pair p (t i) (z₁ i) (z₂ i))
    (upper_le :
      (∑ i, α i * mega9Energy p (t i) (mega9W p.c (t i) *ᵥ mega9Lift (y i))) +
      (∑ k, γ k * mega9Energy p (r k) (mega9Wd p.c (r k) *ᵥ d k)) +
      (∑ j, β j * mega9Energy p (s j) (mega9WE *ᵥ w j)) ≤
      sourceCost a p (chartMoments tr.toConvergent res) l
        (∑ i, α i * mega9StarForm (uncharged p) (t i) (mega9Lift (z₁ i)))
        (∑ i, α i * mega9Pair p (t i) (z₁ i) (z₂ i))
        (∑ j, β j * (w j ⬝ᵥ mega9KE (uncharged p) (s j) *ᵥ w j))
        (∑ j, β j * (s j * (w j 0) ^ 2)) +
      ∑ i, (2 * (x i ⬝ᵥ mega9ZV p *ᵥ v i) -
        (x i ⬝ᵥ p.xi *ᵥ x i + 3 * (v i ⬝ᵥ p.rho *ᵥ v i))))
    (short : ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res i| ≤ 4)
    (long : ∀ j : Fin 25, a.long j ≠ 0 → |l j| ≤ 4) :
    FiniteFieldChartSequence a p H tr where
  I := fun _ => I
  J := fun _ => J
  L := fun _ => L
  ι := fun _ => ι
  α := fun _ => α
  t := fun _ => t
  y := fun _ => y
  z₁ := fun _ => z₁
  z₂ := fun _ => z₂
  β := fun _ => β
  s := fun _ => s
  w := fun _ => w
  γ := fun _ => γ
  r := fun _ => r
  d := fun _ => d
  x := fun _ => x
  v := fun _ => v
  res := fun _ => res
  l := fun _ => l
  M := ∑ i : I, ∑ c : Fin 3, (|y i c| + |z₁ i c| + |z₂ i c|)
  BE := ∑ j : J, β j * sqNorm (w j)
  BD := ∑ k : L, γ k * sqNorm (d k)
  α_nonneg := fun _ => α_nonneg
  α_sum := fun _ => α_sum
  t_mem := fun _ => t_mem
  M_nonneg := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  y_bound := fun _ i c => by
    have h1 : |y i c| ≤ |y i c| + |z₁ i c| + |z₂ i c| := by
      linarith [abs_nonneg (z₁ i c), abs_nonneg (z₂ i c)]
    have h2 : |y i c| + |z₁ i c| + |z₂ i c| ≤
        ∑ c' : Fin 3, (|y i c'| + |z₁ i c'| + |z₂ i c'|) :=
      Finset.single_le_sum (f := fun c' : Fin 3 => |y i c'| + |z₁ i c'| + |z₂ i c'|)
        (fun _ _ => by positivity) (Finset.mem_univ c)
    have h3 : (∑ c' : Fin 3, (|y i c'| + |z₁ i c'| + |z₂ i c'|)) ≤
        ∑ i' : I, ∑ c' : Fin 3, (|y i' c'| + |z₁ i' c'| + |z₂ i' c'|) :=
      Finset.single_le_sum
        (f := fun i' : I => ∑ c' : Fin 3, (|y i' c'| + |z₁ i' c'| + |z₂ i' c'|))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)
    linarith
  z₁_bound := fun _ i c => by
    have h1 : |z₁ i c| ≤ |y i c| + |z₁ i c| + |z₂ i c| := by
      linarith [abs_nonneg (y i c), abs_nonneg (z₂ i c)]
    have h2 : |y i c| + |z₁ i c| + |z₂ i c| ≤
        ∑ c' : Fin 3, (|y i c'| + |z₁ i c'| + |z₂ i c'|) :=
      Finset.single_le_sum (f := fun c' : Fin 3 => |y i c'| + |z₁ i c'| + |z₂ i c'|)
        (fun _ _ => by positivity) (Finset.mem_univ c)
    have h3 : (∑ c' : Fin 3, (|y i c'| + |z₁ i c'| + |z₂ i c'|)) ≤
        ∑ i' : I, ∑ c' : Fin 3, (|y i' c'| + |z₁ i' c'| + |z₂ i' c'|) :=
      Finset.single_le_sum
        (f := fun i' : I => ∑ c' : Fin 3, (|y i' c'| + |z₁ i' c'| + |z₂ i' c'|))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)
    linarith
  z₂_bound := fun _ i c => by
    have h1 : |z₂ i c| ≤ |y i c| + |z₁ i c| + |z₂ i c| := by
      linarith [abs_nonneg (y i c), abs_nonneg (z₁ i c)]
    have h2 : |y i c| + |z₁ i c| + |z₂ i c| ≤
        ∑ c' : Fin 3, (|y i c'| + |z₁ i c'| + |z₂ i c'|) :=
      Finset.single_le_sum (f := fun c' : Fin 3 => |y i c'| + |z₁ i c'| + |z₂ i c'|)
        (fun _ _ => by positivity) (Finset.mem_univ c)
    have h3 : (∑ c' : Fin 3, (|y i c'| + |z₁ i c'| + |z₂ i c'|)) ≤
        ∑ i' : I, ∑ c' : Fin 3, (|y i' c'| + |z₁ i' c'| + |z₂ i' c'|) :=
      Finset.single_le_sum
        (f := fun i' : I => ∑ c' : Fin 3, (|y i' c'| + |z₁ i' c'| + |z₂ i' c'|))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)
    linarith
  β_nonneg := fun _ => β_nonneg
  s_mem := fun _ => s_mem
  BE_nonneg := Finset.sum_nonneg fun j _ => mul_nonneg (β_nonneg j) (sqNorm_nonneg _)
  w_l2_bound := fun _ => le_rfl
  γ_nonneg := fun _ => γ_nonneg
  r_mem := fun _ => r_mem
  BD_nonneg := Finset.sum_nonneg fun k _ => mul_nonneg (γ_nonneg k) (sqNorm_nonneg _)
  d_l2_bound := fun _ => le_rfl
  t_weak := fun f hf => by rw [← t_eq f hf]; exact tendsto_const_nhds
  chart_tendsto := by rw [chart_eq]; exact tendsto_const_nhds
  hW_liminf := fun ε hε => Eventually.of_forall fun _ => by linarith
  star_tendsto := by
    have h0 : (∑ i, α i * mega9StarForm p (t i) (mega9Lift (y i))) +
        (∑ k, γ k * mega9StarForm p (r k) (mega9Iota *ᵥ d k)) -
        (∑ i, α i * mega9StarForm p (t i) (mega9Lift (z₁ i))) = 0 := sub_eq_zero.mpr star_eq
    rw [h0]
    exact tendsto_const_nhds
  pair_tendsto := by
    have h0 : 3 * (∑ i, α i * mega9Pair p (t i) (y i) (y i)) -
        (∑ k, γ k * mega9Pair p (r k) (d k) (d k)) -
        3 * (∑ i, α i * mega9Pair p (t i) (z₁ i) (z₂ i)) = 0 := sub_eq_zero.mpr pair_eq
    rw [h0]
    exact tendsto_const_nhds
  upper_asymp := fun ε hε => Eventually.of_forall fun _ => by linarith
  short := fun _ => short
  long := fun _ => long

end FiniteFieldChartSequence

end FiniteFieldBridge

/-! ## Section 5: Reduction of `Paley.main` to `FinalFiniteFieldChartInput` -/

section FinalFiniteFieldReduction

/-- **Finite-field chart sequence input for `0.59395`.** On each of the three intervals, every
strict trace bundle carries a `FiniteFieldChartSequence`. -/
structure FinalFiniteFieldChartInput : Prop where
  low : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H),
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (FiniteFieldChartSequence FinalAssembly.low finalLow H tr)
  mid : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H),
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty (FiniteFieldChartSequence FinalAssembly.mid finalMid H tr)
  high : ∀ {Hr : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high Hr),
    6 / 1000 ≤ Hr →
    Nonempty (FiniteFieldChartSequence FinalAssembly.high finalHigh Hr tr)

/-- `FinalFiniteFieldChartInput` implies `FinalStrictLimitingChartInput`. -/
theorem FinalFiniteFieldChartInput.toStrictLimitingChartInput
    (h : FinalFiniteFieldChartInput) : FinalStrictLimitingChartInput where
  low tr hH := by
    obtain ⟨S⟩ := h.low tr hH
    exact S.toStrictLimitingChartEstimate finalLow_V_posDef finalLow_dissentingBlock_posDef
  mid tr hH := by
    obtain ⟨S⟩ := h.mid tr hH
    exact S.toStrictLimitingChartEstimate finalMid_V_posDef finalMid_dissentingBlock_posDef
  high tr hH := by
    obtain ⟨S⟩ := h.high tr hH
    exact S.toStrictLimitingChartEstimate finalHigh_V_posDef finalHigh_dissentingBlock_posDef

/-- `FinalFiniteFieldChartInput` implies `FinalStrictCompactChartCoreInput`. -/
theorem FinalFiniteFieldChartInput.toStrictCompactChartCoreInput
    (h : FinalFiniteFieldChartInput) : FinalStrictCompactChartCoreInput :=
  h.toStrictLimitingChartInput.toStrictCompactChartCoreInput

/-- `paleyCliqueConst < 0.59395` from `FinalFiniteFieldChartInput`. -/
theorem cliqueBound_c59395_of_finiteFieldChartSequence (h : FinalFiniteFieldChartInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_strictLimitingChartEstimate h.toStrictLimitingChartInput

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from
`FinalFiniteFieldChartInput`. -/
theorem main_of_finiteFieldChartSequence (h : FinalFiniteFieldChartInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_strictLimitingChartEstimate h.toStrictLimitingChartInput

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from `FinalFiniteFieldChartInput`. -/
theorem table1_cascade_of_finiteFieldChartSequence (h : FinalFiniteFieldChartInput) :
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
  table1_cascade_of_strictLimitingChartEstimate h.toStrictLimitingChartInput

/-- Row 12 (`5 / 8`) from `FinalFiniteFieldChartInput`. -/
theorem row12_of_finiteFieldChartSequence (h : FinalFiniteFieldChartInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_strictLimitingChartEstimate h.toStrictLimitingChartInput

end FinalFiniteFieldReduction

end Paley.Higher.FinalFiniteFieldSpectralLimitBridge

end
