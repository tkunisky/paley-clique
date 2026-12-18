/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Paley.FreeProb.FiveFaceCliqueBridge
public import Paley.Higher.Table1Assembly
public import Paley.Higher.ThreeIntervalAssembly

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences

/-!
# Clique-sequence extraction and Prokhorov weak limits

Extracts prime clique sequences witnessing `paleyCliqueConst` and constructs
limiting probability measures via Prokhorov compactness and subsequence thinning.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.SignedChainBridge

open Filter Matrix MeasureTheory Topology
open Paley.FreeProb Paley.FreeProb.FiveFaceCliqueBridge Paley.Tree Paley.Tree.Cholesky
open scoped Matrix.Norms.Elementwise

/-! ## Clique-sequence extraction, unconditional Prokhorov weak limits, and thinning -/

section CliqueThinning

/-- Pass a `PrimeCliqueSeq` to a strictly increasing subsequence. -/
def subseqPrimeCliqueSeq (seq : PrimeCliqueSeq) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    PrimeCliqueSeq where
  p k := seq.p (σ k)
  prime k := seq.prime (σ k)
  mod_four k := seq.mod_four (σ k)
  S k := seq.S (σ k)
  clique k := seq.clique (σ k)
  card_ge_five k := seq.card_ge_five (σ k)
  card_tendsto := seq.card_tendsto.comp hσ.tendsto_atTop

theorem subseqPrimeCliqueSeq_fiveFaceProb (seq : PrimeCliqueSeq) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (k : ℕ) : (subseqPrimeCliqueSeq seq σ hσ).fiveFaceProb k = seq.fiveFaceProb (σ k) :=
  rfl

theorem subseqPrimeCliqueSeq_oneFace (seq : PrimeCliqueSeq) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (k : ℕ) : (subseqPrimeCliqueSeq seq σ hσ).oneFace k = seq.oneFace (σ k) :=
  rfl

/-- The empirical one-face first moment of a projective clique equals its ordered-quadruple
`quartetV` mean (`FinalMomentsAndThinning.quartetMean`). -/
theorem integral_oneFaceMeasure_id_eq_quartetMean
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (hn : 5 ≤ S.card) :
    ∫ x, x ∂oneFaceMeasure K S = quartetMean S (Quartet.quartetV K) := by
  rw [integral_oneFaceMeasure, fiveFaceAvg_mean hq hS hn, quartetMean, div_eq_inv_mul]

/-- Unconditional Prokhorov weak-limit extraction on the compact cube `[-2, 2]^5`: every prime
clique sequence has a strictly increasing subsequence whose empirical five-face laws converge
weakly to a probability measure `ν` supported almost everywhere on `[-2, 2]^5`. -/
theorem exists_weakLimit_fiveFace_of_primeCliqueSeq (seq : PrimeCliqueSeq) :
    ∃ (σ : ℕ → ℕ) (ν : ProbabilityMeasure (Fin 5 → ℝ)),
      StrictMono σ ∧
      Tendsto (fun k => seq.fiveFaceProb (σ k)) atTop (𝓝 ν) ∧
      (∀ᵐ v ∂(ν : Measure (Fin 5 → ℝ)), ∀ i : Fin 5, v i ∈ Set.Icc (-2 : ℝ) 2) := by
  let S : Set (ProbabilityMeasure (Fin 5 → ℝ)) :=
    {μ | ∀ _ : ℕ, μ FiveFaceCliqueBridge.cube2ᶜ ≤ 0}
  have hcomp : IsCompact S :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ : ℕ => (0 : NNReal))
      (K := fun _ : ℕ => FiveFaceCliqueBridge.cube2)
      tendsto_const_nhds
      (fun _ => FiveFaceCliqueBridge.isCompact_cube2)
      (Or.inr fun _ _ _ => Set.Subset.rfl)
  have hmem : ∀ k : ℕ, seq.fiveFaceProb k ∈ S := fun k _ => by
    refine le_of_eq ((ProbabilityMeasure.null_iff_toMeasure_null _ _).mpr ?_)
    change seq.fiveFace k FiveFaceCliqueBridge.cube2ᶜ = 0
    exact ae_iff.mp ((seq.fiveFace_ae_mem_Icc k).mono fun v hv i _ => hv i)
  obtain ⟨ν, hνS, σ, hσ, htend⟩ := hcomp.isSeqCompact hmem
  have hsupp : ∀ᵐ v ∂(ν : Measure (Fin 5 → ℝ)), ∀ i : Fin 5, v i ∈ Set.Icc (-2 : ℝ) 2 := by
    have hzero : (ν : Measure (Fin 5 → ℝ)) FiveFaceCliqueBridge.cube2ᶜ = 0 :=
      (ProbabilityMeasure.null_iff_toMeasure_null ν FiveFaceCliqueBridge.cube2ᶜ).mp
        (le_antisymm (hνS 0) bot_le)
    exact (ae_iff.mpr hzero).mono fun v hv i => hv i (Set.mem_univ i)
  exact ⟨σ, ν, hσ, htend, hsupp⟩

/-- Passing to a weakly convergent subsequence of `seq : PrimeCliqueSeq` unconditionally yields
`ExchangeableFaces` and (at positive asymptotic density `c`) `CliqueFaceLaw`. -/
theorem exists_subseq_weakLimit_of_primeCliqueSeq (seq : PrimeCliqueSeq) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c)) :
    ∃ (seq' : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)),
      (∃ (σ : ℕ → ℕ) (hσ : StrictMono σ), seq' = subseqPrimeCliqueSeq seq σ hσ) ∧
      Tendsto (fun k => ((seq'.S k).card : ℝ) / Real.sqrt (seq'.p k : ℝ)) atTop (𝓝 c) ∧
      Tendsto seq'.fiveFaceProb atTop (𝓝 ν) ∧
      ExchangeableFaces ((ν : Measure (Fin 5 → ℝ)).map (fun v => v 0))
        (ν : Measure (Fin 5 → ℝ)) ∧
      @CliqueFaceLaw ((ν : Measure (Fin 5 → ℝ)).map (fun v => v 0))
        (isProbabilityMeasure_marginal0 (ν : Measure (Fin 5 → ℝ))) c := by
  obtain ⟨σ, ν, hσ, htend, _⟩ := exists_weakLimit_fiveFace_of_primeCliqueSeq seq
  let seq' := subseqPrimeCliqueSeq seq σ hσ
  have hratio' :
      Tendsto (fun k => ((seq'.S k).card : ℝ) / Real.sqrt (seq'.p k : ℝ)) atTop (𝓝 c) :=
    hratio.comp hσ.tendsto_atTop
  have hν' : Tendsto seq'.fiveFaceProb atTop (𝓝 ν) := htend
  exact ⟨seq', ν, ⟨σ, hσ, rfl⟩, hratio', hν',
    limit_exchangeableFaces_of_weak_tendsto seq' hν',
    limit_cliqueFaceLaw_fourthMoment_of_weak_tendsto seq' hν' hc hratio'⟩

private lemma tendsto_sqrt_nat_atTop {p : ℕ → ℕ} (hp_top : Tendsto p atTop atTop) :
    Tendsto (fun k => Real.sqrt (p k : ℝ)) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ?_
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hp_top.eventually (eventually_ge_atTop ⌈max b 0 ^ 2⌉₊))
  refine ⟨M, fun k hk => ?_⟩
  have hsq : max b 0 ^ 2 ≤ (p k : ℝ) :=
    (Nat.le_ceil (max b 0 ^ 2)).trans (by exact_mod_cast hM k hk)
  exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hsq)

private lemma exists_prime_cliqueNum_gt {c ε : ℝ} (hc_le : (c : EReal) ≤ paleyCliqueConst)
    (hε : 0 < ε) (M : ℕ) :
    ∃ p : {p : ℕ // p.Prime ∧ p % 4 = 1}, M ≤ p.val ∧
      have : Fact p.val.Prime := ⟨p.property.1⟩
      c - ε <
        ((SimpleGraph.cliqueNum
          (paleyGraph (ZMod p.val) (by simpa [ZMod.card] using p.property.2)) : ℝ) /
          Real.sqrt (p.val : ℝ)) := by
  have hlt : ((c - ε : ℝ) : EReal) < paleyCliqueConst :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hc_le
  unfold paleyCliqueConst at hlt
  have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt
  by_contra hnone
  apply hfreq
  rw [Filter.eventually_comap]
  refine Filter.eventually_atTop.mpr ⟨M, fun n hn p hp_eq => ?_⟩
  intro hgt
  apply hnone
  refine ⟨p, hp_eq ▸ hn, ?_⟩
  dsimp only at hgt ⊢
  exact EReal.coe_lt_coe_iff.mp hgt

private noncomputable def pickPrime {c : ℝ} (hc : 0 < c)
    (hc_le : (c : EReal) ≤ paleyCliqueConst) : ℕ → {p : ℕ // p.Prime ∧ p % 4 = 1}
  | 0 =>
      (exists_prime_cliqueNum_gt hc_le
        (show 0 < c / (((0 : ℕ) : ℝ) + 2) by positivity)
        (max 5 ⌈(12 / c) ^ 2⌉₊)).choose
  | k + 1 =>
      (exists_prime_cliqueNum_gt hc_le
        (show 0 < c / ((((k + 1 : ℕ) : ℝ)) + 2) by positivity)
        (max (max 5 ⌈(12 / c) ^ 2⌉₊) ((pickPrime hc hc_le k).val + 1))).choose

private lemma pickPrime_ge_base {c : ℝ} (hc : 0 < c)
    (hc_le : (c : EReal) ≤ paleyCliqueConst) (k : ℕ) :
    max 5 ⌈(12 / c) ^ 2⌉₊ ≤ (pickPrime hc hc_le k).val := by
  cases k with
  | zero =>
      exact (exists_prime_cliqueNum_gt hc_le
        (show 0 < c / (((0 : ℕ) : ℝ) + 2) by positivity)
        (max 5 ⌈(12 / c) ^ 2⌉₊)).choose_spec.1
  | succ k =>
      exact (le_max_left _ _).trans (exists_prime_cliqueNum_gt hc_le
        (show 0 < c / ((((k + 1 : ℕ) : ℝ)) + 2) by positivity)
        (max (max 5 ⌈(12 / c) ^ 2⌉₊) ((pickPrime hc hc_le k).val + 1))).choose_spec.1

private lemma pickPrime_strictMono {c : ℝ} (hc : 0 < c)
    (hc_le : (c : EReal) ≤ paleyCliqueConst) :
    StrictMono (fun k => (pickPrime hc hc_le k).val) :=
  strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le ((le_max_right _ _).trans (exists_prime_cliqueNum_gt hc_le
      (show 0 < c / ((((k + 1 : ℕ) : ℝ)) + 2) by positivity)
      (max (max 5 ⌈(12 / c) ^ 2⌉₊) ((pickPrime hc hc_le k).val + 1))).choose_spec.1)

private lemma pickPrime_cliqueNum_gt {c : ℝ} (hc : 0 < c)
    (hc_le : (c : EReal) ≤ paleyCliqueConst) (k : ℕ) :
    let p := pickPrime hc hc_le k
    have : Fact p.val.Prime := ⟨p.property.1⟩
    c - c / ((k : ℝ) + 2) <
      ((SimpleGraph.cliqueNum
        (paleyGraph (ZMod p.val) (by simpa [ZMod.card] using p.property.2)) : ℝ) /
        Real.sqrt (p.val : ℝ)) := by
  cases k with
  | zero =>
      exact (exists_prime_cliqueNum_gt hc_le
        (show 0 < c / (((0 : ℕ) : ℝ) + 2) by positivity)
        (max 5 ⌈(12 / c) ^ 2⌉₊)).choose_spec.2
  | succ k =>
      exact (exists_prime_cliqueNum_gt hc_le
        (show 0 < c / ((((k + 1 : ℕ) : ℝ)) + 2) by positivity)
        (max (max 5 ⌈(12 / c) ^ 2⌉₊) ((pickPrime hc hc_le k).val + 1))).choose_spec.2

/-- Whenever `(c : EReal) ≤ paleyCliqueConst` for `c > 0`, there exists a strictly increasing
sequence of admissible prime fields carrying projective Paley cliques `S_k` with `|S_k| ≥ 5`,
`|S_k| → ∞`, and `|S_k| / √(p_k) → c`. -/
theorem exists_primeCliqueSeq_of_le_paleyCliqueConst {c : ℝ} (hc : 0 < c)
    (hc_le : (c : EReal) ≤ paleyCliqueConst) :
    ∃ seq : PrimeCliqueSeq,
      StrictMono seq.p ∧
      Tendsto seq.p atTop atTop ∧
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c) := by
  let pp : ℕ → {p : ℕ // p.Prime ∧ p % 4 = 1} := pickPrime hc hc_le
  have hmono : StrictMono (fun k => (pp k).val) := pickPrime_strictMono hc hc_le
  have hp_top : Tendsto (fun k => (pp k).val) atTop atTop := hmono.tendsto_atTop
  have hsqrt_top : Tendsto (fun k => Real.sqrt ((pp k).val : ℝ)) atTop atTop :=
    tendsto_sqrt_nat_atTop hp_top
  have hex : ∀ k : ℕ, ∃ S : Finset (Option (ZMod (pp k).val)),
      (have : Fact (pp k).val.Prime := ⟨(pp k).property.1⟩
       ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR (ZMod (pp k).val) x y = 1) ∧
      5 ≤ S.card ∧
      c - (c / ((k : ℝ) + 2) + 1 / Real.sqrt ((pp k).val : ℝ)) ≤
        (S.card : ℝ) / Real.sqrt ((pp k).val : ℝ) ∧
      (S.card : ℝ) / Real.sqrt ((pp k).val : ℝ) ≤ c := by
    intro k
    have : Fact (pp k).val.Prime := ⟨(pp k).property.1⟩
    have hq4 : Fintype.card (ZMod (pp k).val) % 4 = 1 := by
      simpa [ZMod.card] using (pp k).property.2
    obtain ⟨A, hA⟩ := SimpleGraph.exists_isNClique_cliqueNum
      (G := paleyGraph (ZMod (pp k).val) hq4)
    let Sraw : Finset (Option (ZMod (pp k).val)) := insert none (A.image some)
    have hSraw_clique : ∀ x ∈ Sraw, ∀ y ∈ Sraw, x ≠ y →
        Spectral.projConfR (ZMod (pp k).val) x y = 1 :=
      projConfR_eq_one_on_paleyClique hq4 hA.isClique
    have hSraw_card : Sraw.card = (paleyGraph (ZMod (pp k).val) hq4).cliqueNum + 1 := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective (ZMod (pp k).val)), hA.card_eq]
    have hbase := pickPrime_ge_base hc hc_le k
    have hp5 : 5 ≤ (pp k).val := (le_max_left _ _).trans hbase
    have hp_ceil : ⌈(12 / c) ^ 2⌉₊ ≤ (pp k).val := (le_max_right _ _).trans hbase
    have hp_pos : (0 : ℝ) < ((pp k).val : ℝ) := by exact_mod_cast (by omega : 0 < (pp k).val)
    have hsqrt_pos : 0 < Real.sqrt ((pp k).val : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hsqrt_ge : 12 / c ≤ Real.sqrt ((pp k).val : ℝ) := by
      have hsq : (12 / c) ^ 2 ≤ ((pp k).val : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hp_ceil)
      exact Real.le_sqrt_of_sq_le hsq
    have hc_sqrt_ge : 12 ≤ c * Real.sqrt ((pp k).val : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_ge hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at hmul
    have hgt := pickPrime_cliqueNum_gt hc hc_le k
    dsimp only at hgt
    have hSraw_gt : c - c / ((k : ℝ) + 2) < (Sraw.card : ℝ) / Real.sqrt ((pp k).val : ℝ) := by
      have hcast : ((paleyGraph (ZMod (pp k).val) hq4).cliqueNum : ℝ) ≤ (Sraw.card : ℝ) := by
        rw [hSraw_card]
        exact_mod_cast Nat.le_succ _
      exact hgt.trans_le (div_le_div_of_nonneg_right hcast hsqrt_pos.le)
    let r : ℕ := min Sraw.card ⌊c * Real.sqrt ((pp k).val : ℝ)⌋₊
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left _ _)
    have hS_clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        Spectral.projConfR (ZMod (pp k).val) x y = 1 :=
      fun x hx y hy hxy => hSraw_clique x (hS_sub hx) y (hS_sub hy) hxy
    have hfloor5 : 5 ≤ ⌊c * Real.sqrt ((pp k).val : ℝ)⌋₊ :=
      Nat.le_floor (by norm_num; linarith)
    have hSraw5 : 5 ≤ Sraw.card := by
      have hhalf : c / 2 ≤ c - c / ((k : ℝ) + 2) := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hdiv : c / ((k : ℝ) + 2) ≤ c / 2 :=
          div_le_div_of_nonneg_left hc.le (by norm_num) hk2
        linarith
      have hlt6 : (6 : ℝ) < (Sraw.card : ℝ) := by
        have h6 : (6 : ℝ) ≤ (c / 2) * Real.sqrt ((pp k).val : ℝ) := by
          rw [div_mul_eq_mul_div]
          linarith [hc_sqrt_ge]
        have h1 : (c / 2) * Real.sqrt ((pp k).val : ℝ) < (Sraw.card : ℝ) :=
          (lt_div_iff₀ hsqrt_pos).mp (hhalf.trans_lt hSraw_gt)
        exact h6.trans_lt h1
      have h5r : (5 : ℝ) ≤ (Sraw.card : ℝ) := by linarith
      exact_mod_cast h5r
    have hr5 : 5 ≤ r := le_min hSraw5 hfloor5
    have hS_upper : (S.card : ℝ) / Real.sqrt ((pp k).val : ℝ) ≤ c := by
      rw [hS_card, div_le_iff₀ hsqrt_pos]
      have hle : (r : ℝ) ≤ (⌊c * Real.sqrt ((pp k).val : ℝ)⌋₊ : ℝ) :=
        by exact_mod_cast Nat.min_le_right Sraw.card ⌊c * Real.sqrt ((pp k).val : ℝ)⌋₊
      exact hle.trans (Nat.floor_le (by positivity))
    have hS_lower : c - (c / ((k : ℝ) + 2) + 1 / Real.sqrt ((pp k).val : ℝ)) ≤
        (S.card : ℝ) / Real.sqrt ((pp k).val : ℝ) := by
      rw [hS_card]
      rcases le_total Sraw.card ⌊c * Real.sqrt ((pp k).val : ℝ)⌋₊ with hle | hle
      · rw [min_eq_left hle]
        have hinv_nn : 0 ≤ 1 / Real.sqrt ((pp k).val : ℝ) := by positivity
        linarith
      · rw [min_eq_right hle]
        have hfl := Nat.sub_one_lt_floor (c * Real.sqrt ((pp k).val : ℝ))
        have hdiv : c - 1 / Real.sqrt ((pp k).val : ℝ) <
            (⌊c * Real.sqrt ((pp k).val : ℝ)⌋₊ : ℝ) / Real.sqrt ((pp k).val : ℝ) := by
          rw [lt_div_iff₀ hsqrt_pos, sub_mul, one_div, inv_mul_cancel₀ hsqrt_pos.ne']
          exact hfl
        have hk_nn : 0 ≤ c / ((k : ℝ) + 2) := by positivity
        linarith
    exact ⟨S, hS_clique, hS_card.symm ▸ hr5, hS_lower, hS_upper⟩
  choose S hS_clique hS_ge5 hS_lo hS_hi using hex
  have hratio : Tendsto (fun k => ((S k).card : ℝ) / Real.sqrt ((pp k).val : ℝ)) atTop (𝓝 c) := by
    have hterm1 : Tendsto (fun k : ℕ => c / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have hterm2 : Tendsto (fun k => 1 / Real.sqrt ((pp k).val : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have hlo_lim : Tendsto
        (fun k : ℕ => c - (c / ((k : ℝ) + 2) + 1 / Real.sqrt ((pp k).val : ℝ))) atTop (𝓝 c) := by
      simpa only [add_zero, sub_zero] using tendsto_const_nhds.sub (hterm1.add hterm2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds hS_lo hS_hi
  have hcard_real : Tendsto (fun k => ((S k).card : ℝ)) atTop atTop := by
    have hprod := hratio.pos_mul_atTop hc hsqrt_top
    refine hprod.congr fun k => ?_
    have hp5 : 5 ≤ (pp k).val := (le_max_left _ _).trans (pickPrime_ge_base hc hc_le k)
    have hsqrt_pos : 0 < Real.sqrt ((pp k).val : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < (pp k).val))
    exact div_mul_cancel₀ _ hsqrt_pos.ne'
  have hcard_top : Tendsto (fun k => (S k).card) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ?_
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hcard_real.eventually (eventually_ge_atTop (b : ℝ)))
    exact ⟨M, fun k hk => by exact_mod_cast hM k hk⟩
  refine ⟨⟨fun k => (pp k).val, fun k => ⟨(pp k).property.1⟩, fun k => (pp k).property.2,
    S, hS_clique, hS_ge5, hcard_top⟩, hmono, hp_top, hratio⟩

/-- Combine `exists_primeCliqueSeq_of_le_paleyCliqueConst` with unconditional Prokhorov compactness
to extract a weakly convergent five-face probability measure `ν` supported on `[-2, 2]^5` whenever
`(c : EReal) ≤ paleyCliqueConst` and `c > 0`. -/
theorem exists_weakLimit_primeCliqueSeq_of_le_paleyCliqueConst {c : ℝ} (hc : 0 < c)
    (hc_le : (c : EReal) ≤ paleyCliqueConst) :
    ∃ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)),
      StrictMono seq.p ∧
      Tendsto seq.p atTop atTop ∧
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c) ∧
      Tendsto seq.fiveFaceProb atTop (𝓝 ν) ∧
      (∀ᵐ v ∂(ν : Measure (Fin 5 → ℝ)), ∀ i : Fin 5, v i ∈ Set.Icc (-2 : ℝ) 2) := by
  obtain ⟨seq0, hmono0, _, hratio0⟩ := exists_primeCliqueSeq_of_le_paleyCliqueConst hc hc_le
  obtain ⟨σ, ν, hσ, htend, hsupp⟩ := exists_weakLimit_fiveFace_of_primeCliqueSeq seq0
  let seq := subseqPrimeCliqueSeq seq0 σ hσ
  have hmono : StrictMono seq.p := hmono0.comp hσ
  exact ⟨seq, ν, hmono, hmono.tendsto_atTop, hratio0.comp hσ.tendsto_atTop, htend, hsupp⟩

/-- Specialization to the headline ratio `c = 11879 / 20000` (`0.59395`): assuming
`¬ paleyCliqueConst < 11879 / 20000`, unconditionally construct a weakly convergent prime clique
sequence at ratio `11879 / 20000` with limiting five-face law on `[-2, 2]^5`. -/
theorem exists_weakLimit_c59395_of_not_lt
    (h : ¬ paleyCliqueConst < ((11879 / 20000 : ℝ) : EReal)) :
    ∃ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)),
      StrictMono seq.p ∧
      Tendsto seq.p atTop atTop ∧
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop
        (𝓝 (11879 / 20000)) ∧
      Tendsto seq.fiveFaceProb atTop (𝓝 ν) ∧
      (∀ᵐ v ∂(ν : Measure (Fin 5 → ℝ)), ∀ i : Fin 5, v i ∈ Set.Icc (-2 : ℝ) 2) :=
  exists_weakLimit_primeCliqueSeq_of_le_paleyCliqueConst (by norm_num) (not_lt.mp h)

/-- A prime-field limiting clique law at asymptotic density `c > 0` with fourth-moment excess
`H = c * (∫ v, v 0 ∂ν - c)`. -/
structure LimitingCliqueLaw (c H : ℝ) : Prop where
  pos : 0 < c
  exists_seq :
    ∃ (seq : PrimeCliqueSeq) (ν : ProbabilityMeasure (Fin 5 → ℝ)),
      Tendsto seq.p atTop atTop ∧
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c) ∧
      Tendsto seq.fiveFaceProb atTop (𝓝 ν) ∧
      H = c * ((∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ))) - c)

/-- Unconditional existence of a limiting clique law with nonnegative fourth-moment excess `H ≥ 0`
whenever `(c : EReal) ≤ paleyCliqueConst` (`c > 0`). -/
theorem limitingCliqueLaw_exists_of_le_paleyCliqueConst {c : ℝ} (hc : 0 < c)
    (hc_le : (c : EReal) ≤ paleyCliqueConst) :
    ∃ H : ℝ, LimitingCliqueLaw c H ∧ 0 ≤ H := by
  obtain ⟨seq, ν, _, hp_top, hratio, hν, _⟩ :=
    exists_weakLimit_primeCliqueSeq_of_le_paleyCliqueConst hc hc_le
  have hlaw := limit_cliqueFaceLaw_fourthMoment_of_weak_tendsto seq hν hc hratio
  have hmean : c ≤ ∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ)) := by
    have hm := hlaw.mean
    have hmap : ∫ x, x ∂((ν : Measure (Fin 5 → ℝ)).map (fun v => v 0)) =
        ∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ)) :=
      integral_map (measurable_pi_apply 0).aemeasurable continuous_id.aestronglyMeasurable
    rwa [hmap] at hm
  refine ⟨c * ((∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ))) - c),
    ⟨hc, seq, ν, hp_top, hratio, hν, rfl⟩,
    mul_nonneg hc.le (sub_nonneg.mpr hmean)⟩

/-- Unconditional monotone-quartet-mean thinning: given a weakly convergent prime clique sequence
at ratio `c` and a target ratio `0 < r < c`, construct a weakly convergent thinned prime clique
sequence at ratio `r` whose limiting quartet mean is at least that of the original sequence. -/
theorem exists_thinned_primeCliqueSeq_with_weakLimit
    (seq : PrimeCliqueSeq) {ν : ProbabilityMeasure (Fin 5 → ℝ)}
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν))
    {c r : ℝ} (hr : 0 < r) (hrc : r < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hp_top : Tendsto seq.p atTop atTop) :
    ∃ (seq' : PrimeCliqueSeq) (ν' : ProbabilityMeasure (Fin 5 → ℝ)),
      Tendsto seq'.p atTop atTop ∧
      Tendsto (fun k => ((seq'.S k).card : ℝ) / Real.sqrt (seq'.p k : ℝ)) atTop (𝓝 r) ∧
      Tendsto seq'.fiveFaceProb atTop (𝓝 ν') ∧
      (∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ))) ≤ (∫ v, v 0 ∂(ν' : Measure (Fin 5 → ℝ))) ∧
      r * ((c * ((∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ))) - c)) / c + c - r) ≤
        r * ((∫ v, v 0 ∂(ν' : Measure (Fin 5 → ℝ))) - r) := by
  have hsqrt : Tendsto (fun k => Real.sqrt (seq.p k : ℝ)) atTop atTop :=
    tendsto_sqrt_nat_atTop hp_top
  have hr_sqrt : Tendsto (fun k => r * Real.sqrt (seq.p k : ℝ)) atTop atTop :=
    hsqrt.const_mul_atTop hr
  have hev_gt : ∀ᶠ k in atTop,
      r < ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ) :=
    hratio.eventually (lt_mem_nhds hrc)
  have hev_5 : ∀ᶠ k in atTop, (5 : ℝ) ≤ r * Real.sqrt (seq.p k : ℝ) :=
    hr_sqrt.eventually (eventually_ge_atTop 5)
  have hev_p1 : ∀ᶠ k in atTop, 1 ≤ seq.p k :=
    hp_top.eventually (eventually_ge_atTop 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_gt.and (hev_5.and hev_p1))
  have hex : ∀ k : ℕ, ∃ T : Finset (Option (ZMod (seq.p (k + N)))),
      T ⊆ seq.S (k + N) ∧
      T.card = ⌊r * Real.sqrt (seq.p (k + N) : ℝ)⌋₊ ∧
      (have : Fact (seq.p (k + N)).Prime := seq.prime (k + N)
       quartetMean (seq.S (k + N)) (Quartet.quartetV (ZMod (seq.p (k + N)))) ≤
         quartetMean T (Quartet.quartetV (ZMod (seq.p (k + N))))) := by
    intro k
    have : Fact (seq.p (k + N)).Prime := seq.prime (k + N)
    obtain ⟨hgt, h5, hp1⟩ := hN (k + N) (Nat.le_add_left N k)
    have hsqrt_pos : 0 < Real.sqrt (seq.p (k + N) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < seq.p (k + N)))
    have hr_le_card : r * Real.sqrt (seq.p (k + N) : ℝ) ≤ ((seq.S (k + N)).card : ℝ) :=
      ((lt_div_iff₀ hsqrt_pos).mp hgt).le
    have hfl_ge5 : 5 ≤ ⌊r * Real.sqrt (seq.p (k + N) : ℝ)⌋₊ :=
      Nat.le_floor h5
    have hfl_le : ⌊r * Real.sqrt (seq.p (k + N) : ℝ)⌋₊ ≤ (seq.S (k + N)).card := by
      have : (⌊r * Real.sqrt (seq.p (k + N) : ℝ)⌋₊ : ℝ) ≤ ((seq.S (k + N)).card : ℝ) :=
        (Nat.floor_le (by positivity)).trans hr_le_card
      exact_mod_cast this
    exact exists_subclique_quartet_mean_ge (seq.S (k + N)) (by omega : 4 ≤ _) hfl_le
      (Quartet.quartetV (ZMod (seq.p (k + N))))
  choose T hT_sub hT_card hT_mean using hex
  have hshift : Tendsto (fun k : ℕ => k + N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩
  have hT_ge5 : ∀ k, 5 ≤ (T k).card := fun k => by
    rw [hT_card k]
    exact Nat.le_floor (hN (k + N) (Nat.le_add_left N k)).2.1
  have hT_top : Tendsto (fun k => (T k).card) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ?_
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((hr_sqrt.comp hshift).eventually (eventually_ge_atTop (b : ℝ)))
    exact ⟨M, fun k hk => by rw [hT_card k]; exact Nat.le_floor (hM k hk)⟩
  let seqMid : PrimeCliqueSeq :=
    { p := fun k => seq.p (k + N)
      prime := fun k => seq.prime (k + N)
      mod_four := fun k => seq.mod_four (k + N)
      S := T
      clique := fun k x hx y hy hxy =>
        seq.clique (k + N) x (hT_sub k hx) y (hT_sub k hy) hxy
      card_ge_five := hT_ge5
      card_tendsto := hT_top }
  have hratio_mid :
      Tendsto (fun k => ((seqMid.S k).card : ℝ) / Real.sqrt (seqMid.p k : ℝ)) atTop (𝓝 r) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (hsqrt.comp hshift))
    have hp1 := (hN (k + N) (Nat.le_add_left N k)).2.2
    have hsqrt_pos : 0 < Real.sqrt (seq.p (k + N) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < seq.p (k + N)))
    dsimp only [seqMid, Function.comp_apply]
    rw [hT_card k, Real.norm_eq_abs, abs_le]
    have hlo := Nat.sub_one_lt_floor (r * Real.sqrt (seq.p (k + N) : ℝ))
    have hhi := Nat.floor_le (by positivity : 0 ≤ r * Real.sqrt (seq.p (k + N) : ℝ))
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hsqrt_pos, add_mul, neg_mul, one_div,
        inv_mul_cancel₀ hsqrt_pos.ne']
      linarith
    · have hle : (⌊r * Real.sqrt (seq.p (k + N) : ℝ)⌋₊ : ℝ) / Real.sqrt (seq.p (k + N) : ℝ) ≤ r :=
        (div_le_iff₀ hsqrt_pos).mpr hhi
      have hpos : 0 ≤ 1 / Real.sqrt (seq.p (k + N) : ℝ) := by positivity
      linarith
  obtain ⟨σ, ν', hσ, hν'_tend, _⟩ := exists_weakLimit_fiveFace_of_primeCliqueSeq seqMid
  let seq' := subseqPrimeCliqueSeq seqMid σ hσ
  have hp'_top : Tendsto seq'.p atTop atTop :=
    (hp_top.comp hshift).comp hσ.tendsto_atTop
  have hratio' :
      Tendsto (fun k => ((seq'.S k).card : ℝ) / Real.sqrt (seq'.p k : ℝ)) atTop (𝓝 r) :=
    hratio_mid.comp hσ.tendsto_atTop
  have hmean_step : ∀ k : ℕ,
      ∫ x, x ∂seq.oneFace (σ k + N) ≤ ∫ x, x ∂seq'.oneFace k := by
    intro k
    have : Fact (seq.p (σ k + N)).Prime := seq.prime (σ k + N)
    have hq4 : Fintype.card (ZMod (seq.p (σ k + N))) % 4 = 1 := by
      simpa [ZMod.card] using seq.mod_four (σ k + N)
    change ∫ x, x ∂oneFaceMeasure (ZMod (seq.p (σ k + N))) (seq.S (σ k + N)) ≤
      ∫ x, x ∂oneFaceMeasure (ZMod (seq.p (σ k + N))) (T (σ k))
    rw [integral_oneFaceMeasure_id_eq_quartetMean hq4 (seq.clique (σ k + N))
        (seq.card_ge_five (σ k + N)),
      integral_oneFaceMeasure_id_eq_quartetMean hq4 (seqMid.clique (σ k))
        (seqMid.card_ge_five (σ k))]
    exact hT_mean (σ k)
  have hlim_orig :
      Tendsto (fun k => ∫ x, x ∂seq.oneFace (σ k + N)) atTop
        (𝓝 (∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ)))) := by
    have h1 := limit_tendsto_continuousOn_cube2 seq
      ((seq.weaklyConvergesTo_iff_tendsto ν).mpr hν)
      (continuous_apply (0 : Fin 5)).continuousOn
    have h2 : Tendsto (fun k => ∫ x, x ∂seq.oneFace k) atTop
        (𝓝 (∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ)))) :=
      h1.congr fun k => seq.integral_fiveFace_coord k id 0
    exact (h2.comp hshift).comp hσ.tendsto_atTop
  have hlim_thin :
      Tendsto (fun k => ∫ x, x ∂seq'.oneFace k) atTop
        (𝓝 (∫ v, v 0 ∂(ν' : Measure (Fin 5 → ℝ)))) := by
    have h1 := limit_tendsto_continuousOn_cube2 seq'
      ((seq'.weaklyConvergesTo_iff_tendsto ν').mpr hν'_tend)
      (continuous_apply (0 : Fin 5)).continuousOn
    exact h1.congr fun k => seq'.integral_fiveFace_coord k id 0
  have hμ_le : (∫ v, v 0 ∂(ν : Measure (Fin 5 → ℝ))) ≤
      (∫ v, v 0 ∂(ν' : Measure (Fin 5 → ℝ))) :=
    le_of_tendsto_of_tendsto hlim_orig hlim_thin (Eventually.of_forall hmean_step)
  exact ⟨seq', ν', hp'_top, hratio', hν'_tend, hμ_le,
    thinning_H_ge hr hrc hμ_le rfl rfl⟩

/-- Unconditional thinning for `LimitingCliqueLaw`: any limiting clique law at ratio `c` thins
to one at any `0 < r < c` satisfying the affine fourth-moment lower bound. -/
theorem limitingCliqueLaw_thinning {c r H : ℝ} (h : LimitingCliqueLaw c H)
    (hr : 0 < r) (hrc : r < c) :
    ∃ Hr : ℝ, LimitingCliqueLaw r Hr ∧ r * (H / c + c - r) ≤ Hr := by
  obtain ⟨seq, ν, hp_top, hratio, hν, hH⟩ := h.exists_seq
  obtain ⟨seq', ν', hp'_top, hratio', hν', _, hHr⟩ :=
    exists_thinned_primeCliqueSeq_with_weakLimit seq hν hr hrc hratio hp_top
  refine ⟨r * ((∫ v, v 0 ∂(ν' : Measure (Fin 5 → ℝ))) - r),
    ⟨hr, seq', ν', hp'_top, hratio', hν', rfl⟩, ?_⟩
  rwa [hH]

/-- Specialization of `limitingCliqueLaw_thinning` from `c = 11879 / 20000` (`0.59395`) down to
`r = 2969 / 5000` (`0.59380`). -/
theorem limitingCliqueLaw_thinning_c59395_to_c59380 {H : ℝ}
    (h : LimitingCliqueLaw (11879 / 20000) H) :
    ∃ Hr : ℝ, LimitingCliqueLaw (2969 / 5000) Hr ∧
      2969 / 5000 * (H / (11879 / 20000) + 11879 / 20000 - 2969 / 5000) ≤ Hr :=
  limitingCliqueLaw_thinning h (by norm_num) (by norm_num)

end CliqueThinning

section AnovaAndRealization

/-- Nonnegative ANOVA variance decomposition `(v₀, v₁, v₂, v₃, v₄)` discharges all variance-chain
inequalities required by `FinalAssembly.Replay.Moments`, `FinalAssembly.LowBounds.first`,
`FinalAssembly.MiddleBound`, and the high-interval bound `m 7 ≤ m 8`. -/
theorem anova_final_moment_bounds {m : Fin 64 → ℝ} {c v₁ v₂ v₃ v₄ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₃ : 0 ≤ v₃) (hv₄ : 0 ≤ v₄)
    (hm7 : m 7 = (m 1 / c) ^ 2 + 1 / 4 * v₁)
    (hm8 : m 8 = (m 1 / c) ^ 2 + 1 / 2 * v₁ + 1 / 6 * v₂)
    (hm2 : m 2 = (m 1 / c) ^ 2 + 3 / 4 * v₁ + 1 / 2 * v₂ + 1 / 4 * v₃)
    (hm56 : m 56 = (m 1 / c) ^ 2 + v₁ + v₂ + v₃ + v₄) :
    0 ≤ m 56 ∧ 0 ≤ m 7 ∧ m 7 ≤ m 8 ∧
      (m 1 / c) ^ 2 ≤ m 2 - 3 * m 8 + 3 * m 7 ∧
      2 * m 7 - (m 1 / c) ^ 2 ≤ m 8 := by
  have hchain := anova_moment_chain (sq_nonneg (m 1 / c)) hv₁ hv₂ hv₃ hv₄
    rfl hm7 hm8 hm2 hm56
  refine ⟨by linarith [hchain.1, hchain.2.1, hchain.2.2.1, hchain.2.2.2.1, hchain.2.2.2.2.1],
    hchain.1.trans hchain.2.1, hchain.2.2.1, ?_, hchain.2.2.2.2.2.2⟩
  rw [hm2, hm8, hm7]
  linarith

/-- Discharge `FinalAssembly.MiddleBound` directly from the ANOVA decomposition and secant
substitution on `[161 / 100000, 6 / 1000]`. -/
theorem middleBound_of_anova_levels {m : Fin 64 → ℝ} {v₁ v₂ v₃ v₄ : ℝ}
    (hH : m 1 ∈ Set.Icc (161 / 100000) (6 / 1000))
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₃ : 0 ≤ v₃) (hv₄ : 0 ≤ v₄)
    (hm7 : m 7 = (m 1 / (59395 / 100000)) ^ 2 + 1 / 4 * v₁)
    (hm8 : m 8 = (m 1 / (59395 / 100000)) ^ 2 + 1 / 2 * v₁ + 1 / 6 * v₂)
    (hm2 : m 2 = (m 1 / (59395 / 100000)) ^ 2 + 3 / 4 * v₁ + 1 / 2 * v₂ + 1 / 4 * v₃)
    (hm56 : m 56 = (m 1 / (59395 / 100000)) ^ 2 + v₁ + v₂ + v₃ + v₄) :
    FinalAssembly.MiddleBound m := by
  have h := (anova_final_moment_bounds hv₁ hv₂ hv₃ hv₄ hm7 hm8 hm2 hm56).2.2.2.2
  rw [div_pow] at h
  exact FinalAssembly.middle_bound_of_anova hH h

/-- Minimal finite-field moment-limit realization interface feeding into the three certified
intervals of `ThreeIntervalAssembly`. -/
structure FinalCliqueRealizationData : Prop where
  low : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (FinalAssembly.State FinalAssembly.low finalLow H FinalAssembly.LowBounds)
  mid : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty (FinalAssembly.State FinalAssembly.mid finalMid H FinalAssembly.MiddleBound)
  high : ∀ {Hr : ℝ}, LimitingCliqueLaw (2969 / 5000) Hr →
    6 / 1000 ≤ Hr →
    Nonempty (FinalAssembly.State FinalAssembly.high finalHigh Hr (fun m => m 7 ≤ m 8))

/-- Any `LimitingCliqueLaw (11879 / 20000) H` with `0 ≤ H` upgrades under
`FinalCliqueRealizationData` (and unconditional thinning) to `FinalAssembly.Realizes H`. -/
theorem realizes_of_realizationData (data : FinalCliqueRealizationData) {H : ℝ}
    (hlim : LimitingCliqueLaw (11879 / 20000) H) (h0 : 0 ≤ H) :
    FinalAssembly.Realizes H where
  first hle := data.low hlim ⟨h0, hle⟩
  middle hgt hle := data.mid hlim ⟨hgt.le, hle⟩
  last hgt := by
    obtain ⟨Hr, hHr_lim, hHr_ge⟩ := limitingCliqueLaw_thinning_c59395_to_c59380 hlim
    have hHr_ge' :
        59380 / 100000 * (H / (59395 / 100000) + 59395 / 100000 - 59380 / 100000) ≤ Hr := by
      have hnorm :
          (2969 / 5000 : ℝ) * (H / (11879 / 20000) + 11879 / 20000 - 2969 / 5000) =
            59380 / 100000 * (H / (59395 / 100000) + 59395 / 100000 - 59380 / 100000) := by
        ring
      rwa [hnorm] at hHr_ge
    have hHr_hi : 6 / 1000 ≤ Hr := by linarith [hgt, hHr_ge]
    exact ⟨Hr, hHr_ge', data.high hHr_lim hHr_hi⟩

/-- End-to-end `paleyCliqueConst < 11879 / 20000 = 0.59395` from `FinalCliqueRealizationData`. -/
theorem cliqueBound_c59395_of_realizationData (data : FinalCliqueRealizationData) :
    paleyCliqueConst < ((11879 / 20000 : ℝ) : EReal) := by
  refine final_bound_of_three_exclusions LimitingCliqueLaw
    (fun H hH h0 hle =>
      FinalAssembly.low_contradiction ⟨h0, hle⟩ (data.low hH ⟨h0, hle⟩).some)
    (fun H hH hlo hhi =>
      FinalAssembly.mid_contradiction ⟨hlo, by linarith⟩
        (data.mid hH ⟨hlo, by linarith⟩).some)
    (fun Hr hHr hge =>
      FinalAssembly.high_contradiction (by linarith)
        (data.high hHr (by linarith)).some)
    (fun hlarge => limitingCliqueLaw_exists_of_le_paleyCliqueConst (by norm_num) hlarge)
    (fun _ hH => limitingCliqueLaw_thinning_c59395_to_c59380 hH)

/-- Decimal-fraction form `paleyCliqueConst < 59395 / 100000` of
`cliqueBound_c59395_of_realizationData`. -/
theorem cliqueBound_c59395_decimal_of_realizationData (data : FinalCliqueRealizationData) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) := by
  simpa only [final_ratio_decimal] using cliqueBound_c59395_of_realizationData data

/-- End-to-end proof of Theorem 1.1 at `0.59395` from `FinalCliqueRealizationData`. -/
theorem main_of_realizationData (data : FinalCliqueRealizationData) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_final (cliqueBound_c59395_of_realizationData data)

/-- Full Table 1 strict-bound cascade (from `0.59455` through `5 / 8` and `0.68030`) from
`FinalCliqueRealizationData`. -/
theorem table1_cascade_of_realizationData (data : FinalCliqueRealizationData) :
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
  table1_strict_hierarchy_of_final (cliqueBound_c59395_of_realizationData data)

end AnovaAndRealization

end Paley.Higher.SignedChainBridge

end
