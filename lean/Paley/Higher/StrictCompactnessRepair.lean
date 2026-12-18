/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ChartCoreAndRoundingBridge

import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict compactness repair for `0.59395`

This file closes two findings of code review 36 on
`FinalChartCoreAndRoundingBridge`.

## Slot `13` limit bound 

`tighter_limit_bounds` gives limit bounds on the free Gram slots `4, 12, 26, 27, 36, 37`, but
not on slot `13`, which enters only through the entry `C_*(2, 2)`.
With `c = a.q.c`, the entry `gramC … 2 2` of the limiting Gram matrix is
`m 13 - c⁴ - 2 c² m 1 - c² m 7 - 2 c m 11 + c² m 9` (using `m 0 = 1`).
At every finite field `D_*(2, 2) ≤ C_*(2, 2) ≤ 1 - c_p²` (`gramDStar_22_le_CStar`,
`gramCStar_22_mem`), so in the limit
`m 27 ≤ m 13 - c⁴ - 2 c² m 1 - c² m 7 - 2 c m 11 + c² m 9 ≤ 1 - c²`
(`slot13_limit_bounds`).
`tighter_limit_bounds_with_slot13` restates every conjunct of `tighter_limit_bounds` and adds
this one.

## Strict trace bundles 

`ConvergentPrimeCliqueTraces` forgets three facts that its extraction establishes:
the primes of the extracted sequence can be taken strictly increasing; its `ext` field carries its
own index type, filter and field family, with no field tying them to `seq`; and the anchor
`H = c (∫ x 0 dν - c)` of the limit law.

`StrictConvergentPrimeCliqueTraces a H` records the extraction itself: a prime clique sequence
`seq` with `StrictMono seq.p`, a limit law `ν`, a vector `v : Fin 27 → ℝ` with
`rawTraceVec (seq.S k) (canonCutoff (seq.S k)) → v` along `atTop`, the ratio and weak limits,
`0 < c`, and the anchor `mean_anchor`.
Everything else is derived:

* `StrictConvergentPrimeCliqueTraces.m` is `momentOfRawTraces c v`, by definition;
* `StrictConvergentPrimeCliqueTraces.toConvergent` builds the `ConvergentPrimeCliqueTraces`
 bundle whose `ext` is `exteriorTraceLimitsOfRawTraceVec` applied to `seq` itself, so
 `toConvergent_ext_ι`, `toConvergent_ext_l`, `toConvergent_ext_S` and `toConvergent_ext_δ`
 hold by `rfl` (index type `ℕ`, filter `atTop`, cliques `seq.S`, cutoff `canonCutoff`);
* `v_one` (`v 1 = H`) and `v_zero` (`v 0 = ∫ (x 0 - c)² dν + 2 H + c²`) follow from the weak
 limit and the anchor;
* `limitingCliqueLaw` recovers `LimitingCliqueLaw c H` from the bundle.

`exists_strictConvergentPrimeCliqueTraces` proves, with no hypothesis beyond
`LimitingCliqueLaw (a.q.c) H`, that such a bundle exists.
The proof first passes to a subsequence with strictly increasing primes
(`Filter.strictMono_subseq_of_tendsto_atTop`), and then reruns the sequential compactness
extraction of `exists_convergentPrimeCliqueTraces` on a compact box in `ℝ²⁷`.
No ultrafilter is used.

## Reduction

`FinalStrictCompactChartCoreInput` asks, on each interval, for a `CompactChartState` only for
strict bundles, through `toConvergent`.
This is a weaker premise than the hypotheses of `FinalCompactChartCoreInput.of_forall_traces`,
which quantify over all `ConvergentPrimeCliqueTraces`
(`FinalStrictCompactChartCoreInput.of_forall`).
It implies `FinalCompactChartCoreInput` (`toCompactChartCoreInput`), hence the frozen
`Paley.main` statement at `0.59395` (`main_of_strictCompactChartCore`),
`paleyCliqueConst < 0.59395`, the seventeen coarser bounds of Table 1, Rows 6–22, and Row 12.

## What remains open

`FinalStrictCompactChartCoreInput` is a hypothesis, and nothing here proves it.
The burden is the same as for `FinalCompactChartCoreInput`: a `ChartCore` (in particular its
`upper` source estimate), matching on `coreSlots`, and `residualRounding`.
This file only gives the producer of a `CompactChartState` more information about the bundle it
receives.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalStrictCompactnessRepair

open Filter Finset Matrix MeasureTheory Topology
open Paley.Spectral Paley.Tree Paley.Higher.Exterior
open Paley.Higher.FinalChartCoreAndRoundingBridge
open Paley.Higher.FinalBoxBoundsAndExteriorReduction
open Paley.Higher.FinalConcreteBoxes Paley.Higher.FinalExteriorDischarge
open Paley.Higher.FinalResidualBridge Paley.Higher.FinalSlotIdentification
open Paley.Higher.FinalCliqueChartBridge Paley.Higher.FinalAssembly
open Paley.Higher.SignedChainBridge Paley.FreeProb Paley.FreeProb.FiveFaceCliqueBridge

/-! ## Section 1: The slot `13` limit bound -/

section SlotThirteen

/-- **Slot `13` limit bound.** The limiting entry `C_*(2, 2)`, which is
`m 13 - c⁴ - 2 c² m 1 - c² m 7 - 2 c m 11 + c² m 9`, lies between `m 27` and `1 - c²`. -/
theorem slot13_limit_bounds {a : Replay} {m : Fin 64 → ℝ} {e : ExteriorTraceLimits a m}
    (g : TighterGramLimits a m e) :
    let c := (a.q.c : ℝ)
    m 27 ≤ m 13 - c ^ 4 - 2 * c ^ 2 * m 1 - c ^ 2 * m 7 - 2 * c * m 11 + c ^ 2 * m 9 ∧
      m 13 - c ^ 4 - 2 * c ^ 2 * m 1 - c ^ 2 * m 7 - 2 * c * m 11 + c ^ 2 * m 9 ≤
        1 - c ^ 2 := by
  dsimp only
  have h1c : Tendsto (fun i => 1 - cliqueCp (e.S i) ^ 2) e.l (𝓝 (1 - (a.q.c : ℝ) ^ 2)) :=
    (e.cliqueCp_tendsto.pow 2).const_sub 1
  have hC22 : Tendsto (fun i => gramCStar univ (extBias (e.S i)) (extProjW (e.S i))
      (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) 2 2) e.l
      (𝓝 (m 13 - (a.q.c : ℝ) ^ 4 - 2 * (a.q.c : ℝ) ^ 2 * m 1 - (a.q.c : ℝ) ^ 2 * m 7 -
        2 * (a.q.c : ℝ) * m 11 + (a.q.c : ℝ) ^ 2 * m 9)) := by
    have h := g.hC 2 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    simp only [gramC, g.one, mul_one, of_apply, cons_val', cons_val_two,
      head_cons, tail_cons, empty_val', cons_val_fin_one] at h
    exact h
  have hD22 : Tendsto (fun i => gramDStar univ (extBias (e.S i)) (extProjW (e.S i))
      (condA (e.S i)) (FinalConcreteBoxes.condV (e.S i)) 2 2) e.l (𝓝 (m 27)) := by
    simpa [gramD] using g.hD 2 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  exact ⟨le_of_tendsto_of_tendsto' hD22 hC22 fun i => gramDStar_22_le_CStar (e.hq i),
    le_of_tendsto_of_tendsto' hC22 h1c fun i =>
      (gramCStar_22_mem (e.hq i) (e.hcl i) (e.nonempty i)).2⟩

/-- Every conjunct of `tighter_limit_bounds`, followed by the slot `13` bound
`m 27 ≤ C_*(2, 2) ≤ 1 - c²` of `slot13_limit_bounds`. -/
theorem tighter_limit_bounds_with_slot13 {a : Replay} {m : Fin 64 → ℝ}
    {e : ExteriorTraceLimits a m}
    (hc : 0 < (a.q.c : ℝ)) (g : TighterGramLimits a m e)
    (hBT : Tendsto (fun i => cubeTrace (e.S i)) e.l (𝓝 (m 2)))
    (hBG : Tendsto (fun i => traceBG (e.S i)) e.l (𝓝 (m 3)))
    (hT3 : Tendsto (fun i => t₃ (e.S i)) e.l (𝓝 (m 22))) :
    let c := (a.q.c : ℝ)
    (0 ≤ m 2 ∧ m 2 ≤ (1 - c ^ 2) / c ^ 2) ∧
    (m 3 ^ 2 ≤ m 8 * (1 - c ^ 2) ^ 2) ∧
    (0 ≤ m 25 ∧ m 25 ≤ m 22 ∧ m 22 ≤ m 21 ∧ m 21 ≤ 1 - c ^ 2) ∧
    (m 25 ≤ m 9 - c ^ 2 * m 7 ∧ m 22 ^ 2 ≤ m 8 * m 1 ^ 2) ∧
    (m 10 ^ 2 ≤ m 1 * m 25 ∧ |m 10| ≤ m 9) ∧
    (|m 4 - c ^ 3 - 2 * c * m 1| ≤ 1 - c ^ 2) ∧
    (|m 12 - c ^ 2 * m 1 - c ^ 2 * m 7 - c * m 10| ≤ 1 - c ^ 2) ∧
    (0 ≤ m 27 ∧ m 27 ≤ 1 - c ^ 2) ∧
    (m 26 ^ 2 ≤ m 25 * m 27 ∧ m 36 ^ 2 ≤ m 25 * m 55 ∧ |m 36| ≤ m 9 ∧
      m 37 ^ 2 ≤ m 27 * m 55) ∧
    (m 27 ≤ m 13 - c ^ 4 - 2 * c ^ 2 * m 1 - c ^ 2 * m 7 - 2 * c * m 11 + c ^ 2 * m 9 ∧
      m 13 - c ^ 4 - 2 * c ^ 2 * m 1 - c ^ 2 * m 7 - 2 * c * m 11 + c ^ 2 * m 9 ≤
        1 - c ^ 2) := by
  have h := tighter_limit_bounds hc g hBT hBG hT3
  have h13 := slot13_limit_bounds g
  dsimp only at h h13 ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, h13⟩

end SlotThirteen

/-! ## Section 2: Strict trace bundles -/

section StrictBundle

/-- A prime clique sequence with strictly increasing primes, a weak limit law `ν`, and the limit
`v` of all twenty-seven raw traces at the canonical cutoff, along `atTop` on the sequence
itself, together with the anchor `H = c (∫ x 0 dν - c)`. -/
structure StrictConvergentPrimeCliqueTraces (a : Replay) (H : ℝ) where
  seq : PrimeCliqueSeq
  ν : ProbabilityMeasure (Fin 5 → ℝ)
  v : Fin 27 → ℝ
  c_pos : 0 < (a.q.c : ℝ)
  strictMono_p : StrictMono seq.p
  hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
    (𝓝 (a.q.c : ℝ))
  hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)
  raw_tendsto : Tendsto (fun k =>
    have : Fact (seq.p k).Prime := seq.prime k
    rawTraceVec (seq.S k) (canonCutoff (seq.S k))) atTop (𝓝 v)
  mean_anchor : H = (a.q.c : ℝ) * ((∫ x, x 0 ∂(ν : Measure (Fin 5 → ℝ))) - (a.q.c : ℝ))

namespace StrictConvergentPrimeCliqueTraces

variable {a : Replay} {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces a H)

/-- The moment vector of a strict bundle: the canonical vector of its trace limits. -/
def m : Fin 64 → ℝ := momentOfRawTraces (a.q.c : ℝ) tr.v

theorem m_eq : tr.m = momentOfRawTraces (a.q.c : ℝ) tr.v := rfl

theorem hp_top : Tendsto tr.seq.p atTop atTop := tr.strictMono_p.tendsto_atTop

/-- `LimitingCliqueLaw c H` holds, witnessed by the bundle's own sequence and law. -/
theorem limitingCliqueLaw (t : StrictConvergentPrimeCliqueTraces a H) :
    LimitingCliqueLaw (a.q.c : ℝ) H :=
  ⟨t.c_pos, ⟨t.seq, t.ν, t.hp_top, t.hratio, t.hν, t.mean_anchor⟩⟩

/-- The trace limit `v 1` of `moment (seq.S k) 2` is `H`. -/
theorem v_one : tr.v 1 = H := by
  have h1 := tendsto_moment_two_of_weak_limit tr.seq tr.c_pos tr.hratio tr.hν
  have h2 := tendsto_pi_nhds.mp tr.raw_tendsto 1
  exact (tendsto_nhds_unique h2 h1).trans tr.mean_anchor.symm

/-- The trace limit `v 0` of `quartetMeanSq (seq.S k)` is `∫ (x 0 - c)² dν + 2 H + c²`. -/
theorem v_zero : tr.v 0 = (∫ x, (x 0 - (a.q.c : ℝ)) ^ 2 ∂(tr.ν : Measure (Fin 5 → ℝ))) +
    2 * H + (a.q.c : ℝ) ^ 2 := by
  have h1 := tendsto_quartetMeanSq_of_weak_limit (c := (a.q.c : ℝ)) tr.seq tr.hν
  rw [← tr.mean_anchor] at h1
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp tr.raw_tendsto 0) h1

/-- The `ConvergentPrimeCliqueTraces` bundle of a strict bundle.
Its `ext` is `exteriorTraceLimitsOfRawTraceVec` applied to `seq` along `atTop` with the canonical
cutoff, and its `m` is `momentOfRawTraces c v`. -/
def toConvergent : ConvergentPrimeCliqueTraces a H := by
  let seq := tr.seq
  let K : ℕ → Type := fun k => ZMod (seq.p k)
  let _ : ∀ k, Field (K k) := fun k => by have := seq.prime k; infer_instance
  let _ : ∀ k, Fintype (K k) := fun k => by have := seq.prime k; infer_instance
  let _ : ∀ k, DecidableEq (K k) := fun k => by have := seq.prime k; infer_instance
  let δ : ℕ → ℝ := fun k => canonCutoff (seq.S k)
  have hq : ∀ k, Fintype.card (K k) % 4 = 1 := fun k => by
    have := seq.prime k; simpa [K, ZMod.card] using seq.mod_four k
  have hn : ∀ k, 2 ≤ (seq.S k).card := fun k => by have := seq.card_ge_five k; omega
  have hcl : ∀ k, ∀ x ∈ seq.S k, ∀ y ∈ seq.S k, x ≠ y → projConfR (K k) x y = 1 :=
    fun k => by have := seq.prime k; exact seq.clique k
  have hx : Tendsto (fun k => ((seq.S k).card : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp seq.card_real_tendsto
  have hr : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (Fintype.card (K k)))
      atTop (𝓝 (a.q.c : ℝ)) := by
    refine tr.hratio.congr fun k => ?_
    have := seq.prime k; simp [K, seq, ZMod.card]
  have hcp := canonCutoff_props seq.S hn hx
  have hv : Tendsto (fun k => rawTraceVec (seq.S k) (δ k)) atTop (𝓝 tr.v) := tr.raw_tendsto
  have ht := tighterTraces_of_rawTraceVec_tendsto a seq.S δ hq hn hcl hx hr hcp.2.1 hcp.1
    hcp.2.2 hv
  refine ⟨seq, tr.ν, momentOfRawTraces (a.q.c : ℝ) tr.v,
    exteriorTraceLimitsOfRawTraceVec a seq.S δ hq hn hcl hx hr hcp.2.1 hcp.1 hcp.2.2 hv,
    tr.hp_top, tr.hratio, tr.hν, rfl, ?_, ?_, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩
  · simpa [momentOfRawTraces] using tr.v_one
  · change tr.v 0 - 2 * tr.v 1 - (a.q.c : ℝ) ^ 2 = _
    rw [tr.v_zero, tr.v_one]; ring

theorem toConvergent_seq : tr.toConvergent.seq = tr.seq := rfl

theorem toConvergent_ν : tr.toConvergent.ν = tr.ν := rfl

theorem toConvergent_m : tr.toConvergent.m = tr.m := rfl

/-- The index type of `ext` is `ℕ`, the index type of `seq`. -/
theorem toConvergent_ext_ι : tr.toConvergent.ext.ι = ℕ := rfl

/-- The filter of `ext` is `atTop` on `ℕ`. -/
theorem toConvergent_ext_l : tr.toConvergent.ext.l = (atTop : Filter ℕ) := rfl

/-- The fields of `ext` are the prime fields of `seq`. -/
theorem toConvergent_ext_K : tr.toConvergent.ext.K = fun k => ZMod (tr.seq.p k) := rfl

/-- The cliques of `ext` are the cliques of `seq`. -/
theorem toConvergent_ext_S : HEq tr.toConvergent.ext.S tr.seq.S := HEq.rfl

/-- The cutoff of `ext` is the canonical cutoff of `seq`. -/
theorem toConvergent_ext_δ :
    HEq tr.toConvergent.ext.δ (fun k => canonCutoff (tr.seq.S k)) := HEq.rfl

/-- `H` is the fourth-moment excess of the law `ν` of `toConvergent`. -/
theorem toConvergent_mean_anchor :
    H = (a.q.c : ℝ) *
      ((∫ x, x 0 ∂(tr.toConvergent.ν : Measure (Fin 5 → ℝ))) - (a.q.c : ℝ)) :=
  tr.mean_anchor

/-- The strictly increasing primes of `toConvergent`. -/
theorem toConvergent_strictMono_p : StrictMono tr.toConvergent.seq.p := tr.strictMono_p

end StrictConvergentPrimeCliqueTraces

/-- **Unconditional strict sequential compactness from `LimitingCliqueLaw`.**
Every `LimitingCliqueLaw (a.q.c) H` yields a strict bundle: a subsequence with strictly
increasing primes along which all twenty-seven raw traces converge, keeping the anchor. -/
theorem exists_strictConvergentPrimeCliqueTraces (a : Replay) {H : ℝ}
    (hlim : LimitingCliqueLaw (a.q.c : ℝ) H) :
    Nonempty (StrictConvergentPrimeCliqueTraces a H) := by
  obtain ⟨seqA, ν, hpA, hratioA, hνA, hH0⟩ := hlim.exists_seq
  obtain ⟨φ, hφ, hφp⟩ := Filter.strictMono_subseq_of_tendsto_atTop hpA
  let seq0 := subseqPrimeCliqueSeq seqA φ hφ
  have hratio0 : Tendsto (fun k => ((seq0.S k).card : ℝ) / Real.sqrt (seq0.p k : ℝ))
      atTop (𝓝 (a.q.c : ℝ)) := hratioA.comp hφ.tendsto_atTop
  have hν0 : Tendsto seq0.fiveFaceProb atTop (𝓝 ν) := hνA.comp hφ.tendsto_atTop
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
  exact ⟨{ seq := seq
           ν := ν
           v := v
           c_pos := hlim.pos
           strictMono_p := hφp.comp hσ
           hratio := hratio0.comp hσ.tendsto_atTop
           hν := hν0.comp hσ.tendsto_atTop
           raw_tendsto := hv_sub
           mean_anchor := hH0 }⟩

end StrictBundle

/-! ## Section 3: Reduction through strict bundles -/

section StrictReduction

open StrictConvergentPrimeCliqueTraces

/-- Compact-chart-core input quantified only over strict bundles: on each interval, every strict
bundle admits a matching `CompactChartState` for its `toConvergent` bundle. -/
structure FinalStrictCompactChartCoreInput : Prop where
  low : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H),
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (CompactChartState FinalAssembly.low finalLow H tr.toConvergent)
  mid : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H),
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty (CompactChartState FinalAssembly.mid finalMid H tr.toConvergent)
  high : ∀ {Hr : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high Hr),
    6 / 1000 ≤ Hr →
    Nonempty (CompactChartState FinalAssembly.high finalHigh Hr tr.toConvergent)

/-- The hypotheses of `FinalCompactChartCoreInput.of_forall_traces`, which quantify over all
`ConvergentPrimeCliqueTraces`, imply `FinalStrictCompactChartCoreInput`. -/
theorem FinalStrictCompactChartCoreInput.of_forall
    (hlow : ∀ {H : ℝ} (tr : ConvergentPrimeCliqueTraces FinalAssembly.low H),
      H ∈ Set.Icc 0 (161 / 100000) →
      Nonempty (CompactChartState FinalAssembly.low finalLow H tr))
    (hmid : ∀ {H : ℝ} (tr : ConvergentPrimeCliqueTraces FinalAssembly.mid H),
      H ∈ Set.Icc (161 / 100000) (6 / 1000) →
      Nonempty (CompactChartState FinalAssembly.mid finalMid H tr))
    (hhigh : ∀ {Hr : ℝ} (tr : ConvergentPrimeCliqueTraces FinalAssembly.high Hr),
      6 / 1000 ≤ Hr →
      Nonempty (CompactChartState FinalAssembly.high finalHigh Hr tr)) :
    FinalStrictCompactChartCoreInput where
  low tr hH := hlow tr.toConvergent hH
  mid tr hH := hmid tr.toConvergent hH
  high tr hH := hhigh tr.toConvergent hH

/-- `FinalStrictCompactChartCoreInput` implies `FinalCompactChartCoreInput`, through
`exists_strictConvergentPrimeCliqueTraces`. -/
theorem FinalStrictCompactChartCoreInput.toCompactChartCoreInput
    (h : FinalStrictCompactChartCoreInput) : FinalCompactChartCoreInput where
  low {H} hlim hH := by
    have hlim' : LimitingCliqueLaw (FinalAssembly.low.q.c : ℝ) H := by
      rwa [low_c, show (59395 / 100000 : ℝ) = 11879 / 20000 by norm_num]
    obtain ⟨tr⟩ := exists_strictConvergentPrimeCliqueTraces FinalAssembly.low hlim'
    exact ⟨tr.toConvergent, h.low tr hH⟩
  mid {H} hlim hH := by
    have hlim' : LimitingCliqueLaw (FinalAssembly.mid.q.c : ℝ) H := by
      rwa [mid_c, show (59395 / 100000 : ℝ) = 11879 / 20000 by norm_num]
    obtain ⟨tr⟩ := exists_strictConvergentPrimeCliqueTraces FinalAssembly.mid hlim'
    exact ⟨tr.toConvergent, h.mid tr hH⟩
  high {Hr} hlim hH := by
    have hlim' : LimitingCliqueLaw (FinalAssembly.high.q.c : ℝ) Hr := by
      rwa [high_c, show (59380 / 100000 : ℝ) = 2969 / 5000 by norm_num]
    obtain ⟨tr⟩ := exists_strictConvergentPrimeCliqueTraces FinalAssembly.high hlim'
    exact ⟨tr.toConvergent, h.high tr hH⟩

/-- `paleyCliqueConst < 0.59395` from `FinalStrictCompactChartCoreInput`. -/
theorem cliqueBound_c59395_of_strictCompactChartCore (h : FinalStrictCompactChartCoreInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_compactChartCore h.toCompactChartCoreInput

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from
`FinalStrictCompactChartCoreInput`. -/
theorem main_of_strictCompactChartCore (h : FinalStrictCompactChartCoreInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_compactChartCore h.toCompactChartCoreInput

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from
`FinalStrictCompactChartCoreInput`. -/
theorem table1_cascade_of_strictCompactChartCore (h : FinalStrictCompactChartCoreInput) :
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
  table1_cascade_of_compactChartCore h.toCompactChartCoreInput

/-- Row 12 (`5 / 8`) from `FinalStrictCompactChartCoreInput`. -/
theorem row12_of_strictCompactChartCore (h : FinalStrictCompactChartCoreInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_compactChartCore h.toCompactChartCoreInput

end StrictReduction

end Paley.Higher.FinalStrictCompactnessRepair

end
