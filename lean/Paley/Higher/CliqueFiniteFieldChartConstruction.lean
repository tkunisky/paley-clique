/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FiniteFieldSpectralLimitBridge

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete finite-field clique chart vectors for `FinalFiniteFieldSpectralLimitBridge`

This module constructs the canonical finite-field interior, deviation, and exterior chart
coordinates directly on the prime-field cliques `S_k = tr.seq.S k ⊆ ℙ¹(ZMod (tr.seq.p k))` of
every `StrictConvergentPrimeCliqueTraces a H` bundle, reducing `FiniteFieldChartSequence` from 49
total structure fields to 13 remaining obligations (i.e., discharging 36 of the 41 non-shared
fields, where the 8 shared fields remain unchanged):

## 1. Interior quartet space and unconditional weak convergence (`t_weak`)

* The interior index space at step `k` is `quartetIndex (tr.seq.S k)`, the finite subtype of
 ordered distinct quadruples `Quartet.orderedQuadruples (tr.seq.S k)`, equipped with uniform
 probability weights `quartetWeight` and quartet statistic `quartetVal = Quartet.quartetV`.
* Over prime fields `p ≡ 1 (mod 4)`, Hasse's bound gives `quartetVal q ∈ [-2, 2]` identically
 (`quartetVal_mem_Icc`).
* For every `S` with `5 ≤ S.card`, the uniform average over `quartetIndex S` coincides exactly
 with integration against `oneFaceMeasure K S` (`sum_quartetWeight_eq_integral_oneFace`), so
 `t_weak` holds unconditionally from `tr.hν` (`quartetVal_weak_tendsto`).

## 2. Canonical triple-chart vectors, exact `star`/`pair` identities, and `chart_tendsto`

* For any symmetric triple function `z : Option K → Option K → Option K → Fin 3 → ℝ`, defining on
 every ordered distinct quadruple `q = (q₀, q₁, q₂, q₃)`:
 - `quadZ₁ z q = z q₁ q₂ q₃` (omitting `q₀`),
 - `quadZ₂ z q = z q₀ q₂ q₃` (omitting `q₁`),
 - `quadY z q = (1 / 4) • (z₀ + z₁ + z₂ + z₃)` (the quartet average of the four omitted-vertex
 triple vectors), and
 - `quadD z q = quadZ₁ z q - quadY z q` (the orthogonal deviation, on the same index `L = I`,
 weight `γ = α`, and spectral coordinate `r = t`),
 yields the **exact finite-field identities** (`= 0`, with zero asymptotic error) for both
 `mega9StarForm` (`sum_quartet_star_eq`) and `mega9Pair` (`sum_quartet_pair_eq`) at every finite
 field and every `Mega9OuterParams`.
* Specializing `z` to the empirical triple means `cliqueTripleVec S c` of `(t - c, t² - 1,
 t³ - 2 t)` over the `|S| - 3` remaining clique points:
 - the Lagrange-multiplier matrix `p.L` in `mega9KStar p` vanishes identically when averaged over
 `quartetIndex S` (`sum_quartet_lagrange_eq_zero`), confirming that `cliqueTripleVec S p.c` is
 the exact finite-field interior chart vector of Section 16;
 - Hasse's bound gives uniform pointwise bounds `|y|, |z₁|, |z₂| ≤ max 4 (2 + |c|)` and a uniform
 deviation `L²` bound `∑ α · ‖d‖₂² ≤ 12 (max 4 (2 + |c|))²` (`quadY_bound`, `quadZ₁_bound`,
 `quadZ₂_bound`, `sum_quartet_quadD_sqNorm_le`);
 - the coordinate-0 mean square equals `n⁴ / ((n - 1)(n - 2)(n - 3)²) · shareMoment (quartetFun S
 c) 3` (`sum_quartet_z1_zero_sq_eq`), which converges unconditionally to `tr.m 2`
 (`cliqueChart_tendsto`), discharging `chart_tendsto`.

## 3. Concrete exterior coordinate `(J, β, s, w₀)` and unconditional `hW` limit (`→ tr.m 57`)

* The exterior index space at step `k` is `extIndex (tr.seq.S k) := S_k × S_k × S_k × S_kᶜ` with
 nonnegative weights `extWeight := |S_k|⁻³`, spectral coordinate `extVal := TwoCopies.outside`,
 and coordinate-0 vector `extW0 := TwoCopies.weight`.
* Over prime fields `p ≡ 1 (mod 4)`, `extVal j ∈ [-2, 2]` holds for every `j` including mark
 coincidences (`extVal_mem_Icc`), and the coordinate-0 weighted `L²` norm equals
 `(1 - c_p² + 3 H₄) / 4 ≤ 1` (`sum_extWeight_w0_sq_eq`, `sum_extWeight_w0_sq_le_one`).
* The exterior quadratic form `∑ β · s · w₀²` equals `exteriorMeanModel S` identically
 (`sum_extWeight_val_w0_sq_eq`).
* Decomposing `4 · exteriorMeanModel S` into its clique linear term
 (`3 c_p (1 - 1/n) (H₄ - O(1/n))`), exterior linear term (`3 · traceBG S`, exact), clique cubic
 term (`(n / √q) H₆ + O(1/√q)`), cut exterior cubic term (`cross S δ h`), centering correction
 (`O(1/√q)`), and low-bias square remainder (bounded by `δ √(centeredFourthTotal / q) → 0`), we
 prove unconditionally that `exteriorMeanModel (tr.seq.S k) → tr.m 57`
 (`exteriorMeanModel_tendsto`, `extW_tendsto`), discharging `hW_liminf`.

## 4. What remains open

`CliqueFiniteFieldChartData a p H tr` packages only the remaining open finite-field inputs on top
of these concrete vectors: the four higher exterior coordinates `wHi : extIndex (tr.seq.S k) →
Fin 4 → ℝ` with a uniform weighted `L²` bound `BEHi`, optional second-root vectors and boxed
residuals (both trivial in `CliqueFiniteFieldChartData.ofZeroResidual`), and the single asymptotic
finite-field source inequality `upper_asymp`.
`FinalCliqueChartDataInput` quantifies this over the three intervals and implies
`FinalFiniteFieldChartInput`, hence the frozen `Paley.main` statement at `0.59395`
(`main_of_cliqueChartData`), `paleyCliqueConst < 0.59395`, Table 1 Rows 6–22, and Row 12.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalCliqueFiniteFieldChartConstruction

open Filter Finset Matrix MeasureTheory Topology
open Paley.Spectral Paley.Tree Paley.Higher.Exterior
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
open scoped BigOperators

/-! ## Section 1: Interior quartet space and unconditional `t_weak` -/

section InteriorQuartet

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The finite interior index set of ordered distinct quadruples of `S`. -/
abbrev quartetIndex (S : Finset (Option K)) :=
  ↥(Quartet.orderedQuadruples S)

/-- Uniform probability weights on `quartetIndex S`. -/
def quartetWeight (S : Finset (Option K)) : quartetIndex S → ℝ :=
  fun _ => ((Quartet.orderedQuadruples S).card : ℝ)⁻¹

/-- The quartet spectral coordinate on `quartetIndex S`. -/
def quartetVal {S : Finset (Option K)} (q : quartetIndex S) : ℝ :=
  Quartet.quartetV K q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2

omit [Field K] [Fintype K] in
theorem quartetWeight_nonneg (S : Finset (Option K)) (q : quartetIndex S) :
    0 ≤ quartetWeight S q := by
  unfold quartetWeight
  positivity

omit [Field K] [Fintype K] in
theorem quartetWeight_sum {S : Finset (Option K)} (hS : 4 ≤ S.card) :
    ∑ q : quartetIndex S, quartetWeight S q = 1 := by
  have hpos : (0 : ℝ) < (Quartet.orderedQuadruples S).card := by
    rw [card_orderedQuadruples_eq]
    exact fall4_pos hS
  simp only [quartetWeight, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  exact mul_inv_cancel₀ hpos.ne'

/-- Hasse bound `quartetVal q ∈ [-2, 2]` on every distinct ordered quadruple over a prime field
`ZMod p` with `p ≡ 1 (mod 4)`. -/
theorem quartetVal_mem_Icc {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (q : quartetIndex S) :
    quartetVal q ∈ Set.Icc (-2 : ℝ) 2 := by
  obtain ⟨-, h12, h13, h14, h23, h24, h34⟩ := Finset.mem_filter.mp q.property
  exact abs_le.mp (TwoCopiesRowLimitBridge.abs_quartetV_le_two_of_distinct hp4
    h12 h13 h23 h14 h24 h34)

omit [Field K] in
/-- Summing a function of the last four coordinates over `orderedFiveTuples S` factors through
`orderedQuadruples S` with multiplicity `|S| - 4`. -/
private lemma sum_orderedFiveTuples_tail {S : Finset (Option K)} (hn : 5 ≤ S.card)
    (φ : Option K → Option K → Option K → Option K → ℝ) :
    ∑ u ∈ orderedFiveTuples S, φ (u 1) (u 2) (u 3) (u 4) =
      ((S.card : ℝ) - 4) *
        ∑ q ∈ Quartet.orderedQuadruples S, φ q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let g : (Fin 5 → Option K) → Option K × Option K × Option K × Option K :=
    fun u => (u 1, u 2, u 3, u 4)
  have hmaps : ∀ u ∈ orderedFiveTuples S, g u ∈ Quartet.orderedQuadruples S := by
    intro u hu
    obtain ⟨hinj, hmem⟩ := mem_orderedFiveTuples.mp hu
    simp only [g, Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hmem 1, hmem 2, hmem 3, hmem 4⟩,
      fun h => (by decide : (1 : Fin 5) ≠ 2) (hinj h),
      fun h => (by decide : (1 : Fin 5) ≠ 3) (hinj h),
      fun h => (by decide : (1 : Fin 5) ≠ 4) (hinj h),
      fun h => (by decide : (2 : Fin 5) ≠ 3) (hinj h),
      fun h => (by decide : (2 : Fin 5) ≠ 4) (hinj h),
      fun h => (by decide : (3 : Fin 5) ≠ 4) (hinj h)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := Finset.mem_filter.mp hq
  obtain ⟨⟨h1, h2, h3, h4⟩, h12, h13, h14, h23, h24, h34⟩ := by
    simpa only [Quartet.orderedQuadruples, Finset.mem_product] using hq'
  let R : Finset (Option K) := (((S.erase q.1).erase q.2.1).erase q.2.2.1).erase q.2.2.2
  have hcardR : (R.card : ℝ) = (S.card : ℝ) - 4 := by
    have hm1 : q.1 ∈ S := h1
    have hm2 : q.2.1 ∈ S.erase q.1 := Finset.mem_erase.mpr ⟨h12.symm, h2⟩
    have hm3 : q.2.2.1 ∈ (S.erase q.1).erase q.2.1 :=
      Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, h3⟩⟩
    have hm4 : q.2.2.2 ∈ ((S.erase q.1).erase q.2.1).erase q.2.2.1 :=
      Finset.mem_erase.mpr ⟨h34.symm, Finset.mem_erase.mpr ⟨h24.symm,
        Finset.mem_erase.mpr ⟨h14.symm, h4⟩⟩⟩
    have hc : R.card = S.card - 4 := by
      simp only [R, Finset.card_erase_of_mem hm4, Finset.card_erase_of_mem hm3,
        Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1]
      omega
    rw [hc, Nat.cast_sub (by omega : 4 ≤ S.card), Nat.cast_ofNat]
  have hfib : (orderedFiveTuples S).filter (fun u => g u = q) =
      R.image (fun x => ![x, q.1, q.2.1, q.2.2.1, q.2.2.2]) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image, R, Finset.mem_erase]
    constructor
    · rintro ⟨hu, hgu⟩
      obtain ⟨hinj, hmem⟩ := mem_orderedFiveTuples.mp hu
      have e1 : u 1 = q.1 := congrArg Prod.fst hgu
      have e2 : u 2 = q.2.1 := congrArg (fun t => t.2.1) hgu
      have e3 : u 3 = q.2.2.1 := congrArg (fun t => t.2.2.1) hgu
      have e4 : u 4 = q.2.2.2 := congrArg (fun t => t.2.2.2) hgu
      refine ⟨u 0, ⟨fun h => (by decide : (0 : Fin 5) ≠ 4) (hinj (h.trans e4.symm)),
        fun h => (by decide : (0 : Fin 5) ≠ 3) (hinj (h.trans e3.symm)),
        fun h => (by decide : (0 : Fin 5) ≠ 2) (hinj (h.trans e2.symm)),
        fun h => (by decide : (0 : Fin 5) ≠ 1) (hinj (h.trans e1.symm)), hmem 0⟩, ?_⟩
      funext i
      fin_cases i <;> simp [e1, e2, e3, e4]
    · rintro ⟨x, ⟨hx4, hx3, hx2, hx1, hxS⟩, rfl⟩
      refine ⟨mem_orderedFiveTuples.mpr ⟨?_, ?_⟩, rfl⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
      · intro i
        fin_cases i <;> simp [hxS, h1, h2, h3, h4]
  have hinj_mk : Function.Injective (fun x : Option K => ![x, q.1, q.2.1, q.2.2.1, q.2.2.2]) := by
    intro x y h
    simpa using congrFun h 0
  rw [hfib, Finset.sum_image (fun x _ y _ h => hinj_mk h)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four, Finset.sum_const, nsmul_eq_mul,
    hcardR]

/-- For every `S` with `5 ≤ S.card`, the uniform discrete average of `f (quartetVal q)` over
`quartetIndex S` coincides identically with the integral of `f` against `oneFaceMeasure K S`. -/
theorem sum_quartetWeight_eq_integral_oneFace {S : Finset (Option K)} (hn : 5 ≤ S.card)
    (f : ℝ → ℝ) :
    ∑ q : quartetIndex S, quartetWeight S q * f (quartetVal q) =
      ∫ x, f x ∂oneFaceMeasure K S := by
  have h5 : (5 : ℝ) ≤ S.card := by exact_mod_cast hn
  have h4pos : (0 : ℝ) < (S.card : ℝ) - 4 := by linarith
  have hqpos : (0 : ℝ) < (Quartet.orderedQuadruples S).card := by
    rw [card_orderedQuadruples_eq]
    exact fall4_pos (by omega)
  have hcard5 : ((orderedFiveTuples S).card : ℝ) =
      ((S.card : ℝ) - 4) * ((Quartet.orderedQuadruples S).card : ℝ) := by
    rw [card_orderedFiveTuples, card_orderedQuadruples_eq, fall4]
    have hsub1 : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsub2 : ((S.card - 2 : ℕ) : ℝ) = (S.card : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    have hsub3 : ((S.card - 3 : ℕ) : ℝ) = (S.card : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    have hsub4 : ((S.card - 4 : ℕ) : ℝ) = (S.card : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    push_cast
    rw [hsub1, hsub2, hsub3, hsub4]
    ring
  rw [integral_oneFaceMeasure, fiveFaceAvg]
  have hfive : ∑ u ∈ orderedFiveTuples S, f (fiveFaces K u 0) =
      ∑ u ∈ orderedFiveTuples S, f (Quartet.quartetV K (u 1) (u 2) (u 3) (u 4)) :=
    Finset.sum_congr rfl fun u _ => by
      rw [fiveFaces_eq_quartetV]
      rfl
  rw [hfive, sum_orderedFiveTuples_tail hn (fun a b c d => f (Quartet.quartetV K a b c d)),
    hcard5, mul_inv, mul_comm ((S.card : ℝ) - 4)⁻¹, mul_assoc, ← mul_assoc ((S.card : ℝ) - 4)⁻¹,
    inv_mul_cancel₀ h4pos.ne', one_mul, ← Finset.sum_coe_sort (Quartet.orderedQuadruples S),
    Finset.mul_sum]
  rfl

/-- **Unconditional `t_weak`**: for every strict trace bundle `tr`, the empirical distribution of
`quartetVal` on `quartetIndex (tr.seq.S k)` converges weakly to the coordinate-0 marginal of
`tr.ν`. -/
theorem quartetVal_weak_tendsto {a : Replay} {H : ℝ}
    (tr : StrictConvergentPrimeCliqueTraces a H) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      ∑ q : quartetIndex (tr.seq.S k), quartetWeight (tr.seq.S k) q * f (quartetVal q))
      atTop (𝓝 (∫ u, f (u 0) ∂(tr.ν : Measure (Fin 5 → ℝ)))) := by
  have hfive := limit_tendsto_continuousOn_cube2 tr.seq
    ((tr.seq.weaklyConvergesTo_iff_tendsto tr.ν).mpr tr.hν)
    (hf.comp (continuous_apply (0 : Fin 5))).continuousOn
  refine hfive.congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  dsimp only [Function.comp_apply]
  rw [tr.seq.integral_fiveFace_coord k f 0]
  exact (sum_quartetWeight_eq_integral_oneFace (tr.seq.card_ge_five k) f).symm

end InteriorQuartet

/-! ## Section 2: Symmetric triple charts, exact `star`/`pair`, and `chart_tendsto` -/

section TripleCharts

/-- Exact pointwise `mega9StarForm` identity for four vectors and their average `y`: no matrix
symmetry hypothesis on `mega9KStar p t` is needed because the cross terms sum to zero. -/
theorem starForm_four_avg_identity (p : Mega9OuterParams) (t : ℝ) (f : Fin 4 → Fin 3 → ℝ) :
    let y : Fin 3 → ℝ := (1 / 4 : ℝ) • ∑ a : Fin 4, f a
    mega9StarForm p t (mega9Lift y) +
      (1 / 4 : ℝ) * ∑ a : Fin 4, mega9StarForm p t (mega9Iota *ᵥ (f a - y)) =
      (1 / 4 : ℝ) * ∑ a : Fin 4, mega9StarForm p t (mega9Lift (f a)) := by
  intro y
  have hlift : ∀ a : Fin 4, mega9Lift (f a) = mega9Lift y + mega9Iota *ᵥ (f a - y) := by
    intro a
    ext i
    fin_cases i <;>
      simp [mega9Lift, mega9Iota, dotProduct, Fin.sum_univ_three]
  have hdsum : ∑ a : Fin 4, (f a - y) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext i
    simp only [y, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, nsmul_eq_mul]
    norm_num
    ring
  have hiota_sum : ∑ a : Fin 4, mega9Iota *ᵥ (f a - y) = 0 := by
    rw [← Matrix.mulVec_sum, hdsum, Matrix.mulVec_zero]
  set K := mega9KStar p t
  set u := mega9Lift y
  have hexp : ∀ a : Fin 4,
      mega9StarForm p t (mega9Lift (f a)) =
        u ⬝ᵥ K *ᵥ u + u ⬝ᵥ K *ᵥ (mega9Iota *ᵥ (f a - y)) +
        (mega9Iota *ᵥ (f a - y)) ⬝ᵥ K *ᵥ u +
        mega9StarForm p t (mega9Iota *ᵥ (f a - y)) := by
    intro a
    simp only [mega9StarForm, hlift a, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hc1 : ∑ a : Fin 4, u ⬝ᵥ K *ᵥ (mega9Iota *ᵥ (f a - y)) = 0 := by
    rw [← dotProduct_sum, ← Matrix.mulVec_sum, hiota_sum, Matrix.mulVec_zero, dotProduct_zero]
  have hc2 : ∑ a : Fin 4, (mega9Iota *ᵥ (f a - y)) ⬝ᵥ K *ᵥ u = 0 := by
    rw [← sum_dotProduct, hiota_sum, zero_dotProduct]
  rw [hc1, hc2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change u ⬝ᵥ K *ᵥ u + _ = _
  ring

/-- Exact pointwise `mega9Pair` identity for four vectors and their average `y`: no matrix
symmetry hypothesis on `mega9P p t` is needed. -/
theorem pair_four_avg_identity (p : Mega9OuterParams) (t : ℝ) (f : Fin 4 → Fin 3 → ℝ) :
    let y : Fin 3 → ℝ := (1 / 4 : ℝ) • ∑ a : Fin 4, f a
    3 * mega9Pair p t y y -
      (1 / 4 : ℝ) * ∑ a : Fin 4, mega9Pair p t (f a - y) (f a - y) =
      (1 / 4 : ℝ) * ∑ a : Fin 4, ∑ b ∈ Finset.univ.erase a, mega9Pair p t (f a) (f b) := by
  intro y
  have hdsum : ∑ a : Fin 4, (f a - y) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext i
    simp only [y, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, nsmul_eq_mul]
    norm_num
    ring
  have hfsum : ∑ a : Fin 4, f a = (4 : ℝ) • y := by
    ext i
    simp only [y, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    ring
  set P := mega9P p t
  have htot : ∑ a : Fin 4, ∑ b : Fin 4, mega9Pair p t (f a) (f b) =
      16 * mega9Pair p t y y := by
    simp only [mega9Pair]
    have h1 : ∑ a : Fin 4, ∑ b : Fin 4, f a ⬝ᵥ P *ᵥ f b =
        (∑ a : Fin 4, f a) ⬝ᵥ P *ᵥ (∑ b : Fin 4, f b) := by
      simp_rw [← dotProduct_sum, ← Matrix.mulVec_sum, ← sum_dotProduct]
    rw [h1, hfsum, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hdiag : ∑ a : Fin 4, mega9Pair p t (f a) (f a) =
      4 * mega9Pair p t y y + ∑ a : Fin 4, mega9Pair p t (f a - y) (f a - y) := by
    have hstep : ∀ a : Fin 4, f a = y + (f a - y) := fun a => (add_sub_cancel y (f a)).symm
    have hexp : ∀ a : Fin 4, mega9Pair p t (f a) (f a) =
        mega9Pair p t y y + y ⬝ᵥ P *ᵥ (f a - y) + (f a - y) ⬝ᵥ P *ᵥ y +
        mega9Pair p t (f a - y) (f a - y) := by
      intro a
      conv_lhs => rw [hstep a]
      simp only [mega9Pair, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
      ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hc1 : ∑ a : Fin 4, y ⬝ᵥ P *ᵥ (f a - y) = 0 := by
      rw [← dotProduct_sum, ← Matrix.mulVec_sum, hdsum, Matrix.mulVec_zero, dotProduct_zero]
    have hc2 : ∑ a : Fin 4, (f a - y) ⬝ᵥ P *ᵥ y = 0 := by
      rw [← sum_dotProduct, hdsum, zero_dotProduct]
    rw [hc1, hc2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsplit : ∑ a : Fin 4, ∑ b : Fin 4, mega9Pair p t (f a) (f b) =
      (∑ a : Fin 4, mega9Pair p t (f a) (f a)) +
        ∑ a : Fin 4, ∑ b ∈ Finset.univ.erase a, mega9Pair p t (f a) (f b) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ =>
      (Finset.add_sum_erase Finset.univ (fun b => mega9Pair p t (f a) (f b))
        (Finset.mem_univ a)).symm
  linarith

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Symmetry of a three-argument function under all permutations of its three inputs. -/
def IsSymmTriple {α β : Type*} (z : α → α → α → β) : Prop :=
  (∀ a b c, z b a c = z a b c) ∧ (∀ a b c, z a c b = z a b c)

/-- Extract the four omitted-vertex triple vectors on an ordered quadruple `q`. -/
def tripleFace {S : Finset (Option K)}
    (z : Option K → Option K → Option K → Fin 3 → ℝ) (q : quartetIndex S) :
    Fin 4 → Fin 3 → ℝ :=
  ![z q.val.2.1 q.val.2.2.1 q.val.2.2.2,
    z q.val.1 q.val.2.2.1 q.val.2.2.2,
    z q.val.1 q.val.2.1 q.val.2.2.2,
    z q.val.1 q.val.2.1 q.val.2.2.1]

/-- First triple-chart vector `z₁` on a quadruple (omitting vertex 0). -/
def quadZ₁ {S : Finset (Option K)}
    (z : Option K → Option K → Option K → Fin 3 → ℝ) (q : quartetIndex S) : Fin 3 → ℝ :=
  tripleFace z q 0

/-- Second triple-chart vector `z₂` on a quadruple (omitting vertex 1). -/
def quadZ₂ {S : Finset (Option K)}
    (z : Option K → Option K → Option K → Fin 3 → ℝ) (q : quartetIndex S) : Fin 3 → ℝ :=
  tripleFace z q 1

/-- Quartet average `y = (z₀ + z₁ + z₂ + z₃) / 4` of the four triple-chart vectors. -/
def quadY {S : Finset (Option K)}
    (z : Option K → Option K → Option K → Fin 3 → ℝ) (q : quartetIndex S) : Fin 3 → ℝ :=
  (1 / 4 : ℝ) • ∑ a : Fin 4, tripleFace z q a

/-- Orthogonal deviation `d = z₁ - y` on a quadruple. -/
def quadD {S : Finset (Option K)}
    (z : Option K → Option K → Option K → Fin 3 → ℝ) (q : quartetIndex S) : Fin 3 → ℝ :=
  quadZ₁ z q - quadY z q

private lemma tripleFace_of_distinct {α β : Type*} {z : α → α → α → β} (hz : IsSymmTriple z)
    (u : Fin 4 → α) (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    z (u b) (u c) (u d) =
      ![z (u 1) (u 2) (u 3), z (u 0) (u 2) (u 3), z (u 0) (u 1) (u 3), z (u 0) (u 1) (u 2)] a := by
  have h12 := hz.1
  have h23 := hz.2
  have h13 : ∀ x y w, z w y x = z x y w := fun x y w => by
    rw [h12 y w x, h23 y x w, h12 x y w]
  have hcyc1 : ∀ x y w, z y w x = z x y w := fun x y w => by
    rw [h23 y x w, h12 x y w]
  have hcyc2 : ∀ x y w, z w x y = z x y w := fun x y w => by
    rw [h12 x w y, h23 x y w]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl had
    | exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd
    | (dsimp only;
       (first | rfl | exact h12 _ _ _ | exact h23 _ _ _ | exact h13 _ _ _
              | exact hcyc1 _ _ _ | exact hcyc2 _ _ _))

private lemma tripleFace_tuple_perm {α β : Type*}
    {z : α → α → α → β} (hz : IsSymmTriple z)
    (u : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) (a : Fin 4) :
    ![z (u (σ 1)) (u (σ 2)) (u (σ 3)), z (u (σ 0)) (u (σ 2)) (u (σ 3)),
      z (u (σ 0)) (u (σ 1)) (u (σ 3)), z (u (σ 0)) (u (σ 1)) (u (σ 2))] a =
    ![z (u 1) (u 2) (u 3), z (u 0) (u 2) (u 3),
      z (u 0) (u 1) (u 3), z (u 0) (u 1) (u 2)] (σ a) := by
  have hne : ∀ i j : Fin 4, i ≠ j → σ i ≠ σ j := fun i j hij => σ.injective.ne hij
  fin_cases a
  · exact tripleFace_of_distinct hz u (σ 0) (σ 1) (σ 2) (σ 3)
      (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
      (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
  · exact tripleFace_of_distinct hz u (σ 1) (σ 0) (σ 2) (σ 3)
      (hne 1 0 (by decide)) (hne 1 2 (by decide)) (hne 1 3 (by decide))
      (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 2 3 (by decide))
  · exact tripleFace_of_distinct hz u (σ 2) (σ 0) (σ 1) (σ 3)
      (hne 2 0 (by decide)) (hne 2 1 (by decide)) (hne 2 3 (by decide))
      (hne 0 1 (by decide)) (hne 0 3 (by decide)) (hne 1 3 (by decide))
  · exact tripleFace_of_distinct hz u (σ 3) (σ 0) (σ 1) (σ 2)
      (hne 3 0 (by decide)) (hne 3 1 (by decide)) (hne 3 2 (by decide))
      (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))

omit [Field K] [Fintype K] in
/-- Permutation invariance of sums over `orderedQuadruples S`. -/
private lemma sum_orderedQuadruples_perm (S : Finset (Option K)) (σ : Equiv.Perm (Fin 4))
    (F : (Fin 4 → Option K) → ℝ) :
    ∑ q ∈ Quartet.orderedQuadruples S, F (fun i => ![q.1, q.2.1, q.2.2.1, q.2.2.2] (σ i)) =
      ∑ q ∈ Quartet.orderedQuadruples S, F ![q.1, q.2.1, q.2.2.1, q.2.2.2] := by
  have h1 := sum_injective_eq_orderedQuadruples S
    (fun a b c d => F (fun i => ![a, b, c, d] (σ i)))
  have h2 := sum_injective_eq_orderedQuadruples S (fun a b c d => F ![a, b, c, d])
  rw [← h1, ← h2]
  have heq : ∀ x : Fin 4 → S,
      (if Function.Injective x then F (fun i => ![(x 0 : Option K), x 1, x 2, x 3] (σ i)) else 0) =
      (if Function.Injective (x ∘ σ) then
        F ![(x (σ 0) : Option K), x (σ 1), x (σ 2), x (σ 3)] else 0) := by
    intro x
    have hvec : (fun i => ![(x 0 : Option K), x 1, x 2, x 3] (σ i)) =
        ![(x (σ 0) : Option K), x (σ 1), x (σ 2), x (σ 3)] := by
      funext i
      have hsi : ![(x 0 : Option K), x 1, x 2, x 3] (σ i) = (x (σ i) : Option K) := by
        generalize σ i = j; fin_cases j <;> rfl
      rw [hsi]; fin_cases i <;> rfl
    simp only [Equiv.injective_comp, hvec]
  simp_rw [heq]
  exact sum_comp_perm (α := ↥S) σ (fun x : Fin 4 → ↥S =>
    if Function.Injective x then F ![(x 0 : Option K), x 1, x 2, x 3] else 0)

private lemma exists_perm4_two {a b : Fin 4} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b := by
  let c : Fin 4 := (Equiv.swap (0 : Fin 4) a).symm b
  have hc0 : c ≠ 0 := by
    intro h
    apply hab
    have := congrArg (Equiv.swap (0 : Fin 4) a) h.symm
    simpa [c] using this
  refine ⟨Equiv.swap (0 : Fin 4) a * Equiv.swap 1 c, ?_, ?_⟩
  · simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hc0.symm]
  · simp [c]

private lemma sum_quartet_face_perm {S : Finset (Option K)}
    {z : Option K → Option K → Option K → Fin 3 → ℝ} (hz : IsSymmTriple z)
    (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (a : Fin 4) :
    ∑ q : quartetIndex S, quartetWeight S q *
        Φ (quartetVal q) (quadY z q) (tripleFace z q a) =
      ∑ q : quartetIndex S, quartetWeight S q *
        Φ (quartetVal q) (quadY z q) (quadZ₁ z q) := by
  let mk : (Fin 4 → Option K) → Fin 4 → Fin 3 → ℝ := fun v =>
    ![z (v 1) (v 2) (v 3), z (v 0) (v 2) (v 3), z (v 0) (v 1) (v 3), z (v 0) (v 1) (v 2)]
  let F : (Fin 4 → Option K) → ℝ := fun v =>
    Φ (Quartet.quartetV K (v 0) (v 1) (v 2) (v 3))
      ((1 / 4 : ℝ) • ∑ j : Fin 4, mk v j) (mk v 0)
  have hperm := sum_orderedQuadruples_perm S (Equiv.swap (0 : Fin 4) a) F
  have hFσ : ∀ q : Option K × Option K × Option K × Option K,
      F (fun i => ![q.1, q.2.1, q.2.2.1, q.2.2.2] (Equiv.swap (0 : Fin 4) a i)) =
      Φ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2)
        ((1 / 4 : ℝ) • ∑ j : Fin 4, mk ![q.1, q.2.1, q.2.2.1, q.2.2.2] j)
        (mk ![q.1, q.2.1, q.2.2.1, q.2.2.2] a) := by
    intro q
    set v : Fin 4 → Option K := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
    set σ := Equiv.swap (0 : Fin 4) a
    have hV : Quartet.quartetV K (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) =
        Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2 :=
      FinalSlotIdentification.quartetV_perm v σ
    have hsum : ∑ j : Fin 4, mk (v ∘ σ) j = ∑ j : Fin 4, mk v j := by
      have h1 : ∀ j : Fin 4, mk (v ∘ σ) j = mk v (σ j) := fun j => tripleFace_tuple_perm hz v σ j
      simp_rw [h1]
      exact Equiv.sum_comp σ (fun j => mk v j)
    have h0 : mk (v ∘ σ) 0 = mk v a := by
      have := tripleFace_tuple_perm hz v σ 0
      simpa [mk, σ] using this
    change Φ (Quartet.quartetV K (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)))
      ((1 / 4 : ℝ) • ∑ j : Fin 4, mk (v ∘ σ) j) (mk (v ∘ σ) 0) = _
    rw [hV, hsum, h0]
  simp_rw [hFσ] at hperm
  simp only [quartetWeight, ← Finset.mul_sum]
  congr 1
  exact (Finset.sum_coe_sort (Quartet.orderedQuadruples S) _).trans
    (hperm.trans (Finset.sum_coe_sort (Quartet.orderedQuadruples S) _).symm)

private lemma sum_quartet_pair_perm {S : Finset (Option K)}
    {z : Option K → Option K → Option K → Fin 3 → ℝ} (hz : IsSymmTriple z)
    (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) {a b : Fin 4} (hab : a ≠ b) :
    ∑ q : quartetIndex S, quartetWeight S q *
        Φ (quartetVal q) (tripleFace z q a) (tripleFace z q b) =
      ∑ q : quartetIndex S, quartetWeight S q *
        Φ (quartetVal q) (quadZ₁ z q) (quadZ₂ z q) := by
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm4_two hab
  let mk : (Fin 4 → Option K) → Fin 4 → Fin 3 → ℝ := fun v =>
    ![z (v 1) (v 2) (v 3), z (v 0) (v 2) (v 3), z (v 0) (v 1) (v 3), z (v 0) (v 1) (v 2)]
  let F : (Fin 4 → Option K) → ℝ := fun v =>
    Φ (Quartet.quartetV K (v 0) (v 1) (v 2) (v 3)) (mk v 0) (mk v 1)
  have hperm := sum_orderedQuadruples_perm S σ F
  have hFσ : ∀ q : Option K × Option K × Option K × Option K,
      F (fun i => ![q.1, q.2.1, q.2.2.1, q.2.2.2] (σ i)) =
      Φ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2)
        (mk ![q.1, q.2.1, q.2.2.1, q.2.2.2] a) (mk ![q.1, q.2.1, q.2.2.1, q.2.2.2] b) := by
    intro q
    set v : Fin 4 → Option K := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
    have hV : Quartet.quartetV K (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) =
        Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2 :=
      FinalSlotIdentification.quartetV_perm v σ
    have h0 : mk (v ∘ σ) 0 = mk v a := by
      have := tripleFace_tuple_perm hz v σ 0
      simpa [mk, hσ0] using this
    have h1 : mk (v ∘ σ) 1 = mk v b := by
      have := tripleFace_tuple_perm hz v σ 1
      simpa [mk, hσ1] using this
    change Φ (Quartet.quartetV K (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)))
      (mk (v ∘ σ) 0) (mk (v ∘ σ) 1) = _
    rw [hV, h0, h1]
  simp_rw [hFσ] at hperm
  simp only [quartetWeight, ← Finset.mul_sum]
  congr 1
  exact (Finset.sum_coe_sort (Quartet.orderedQuadruples S) _).trans
    (hperm.trans (Finset.sum_coe_sort (Quartet.orderedQuadruples S) _).symm)

/-- **Exact finite-field `star` identity (zero error at every finite field)**: for any symmetric
triple-chart vector `z` and any `p : Mega9OuterParams`, the mean plus deviation star forms equal
the single-triple star form identically on `quartetIndex S`. -/
theorem sum_quartet_star_eq (p : Mega9OuterParams) (S : Finset (Option K))
    {z : Option K → Option K → Option K → Fin 3 → ℝ} (hz : IsSymmTriple z) :
    (∑ q : quartetIndex S, quartetWeight S q *
        mega9StarForm p (quartetVal q) (mega9Lift (quadY z q))) +
      (∑ q : quartetIndex S, quartetWeight S q *
        mega9StarForm p (quartetVal q) (mega9Iota *ᵥ quadD z q)) =
      ∑ q : quartetIndex S, quartetWeight S q *
        mega9StarForm p (quartetVal q) (mega9Lift (quadZ₁ z q)) := by
  have hpt : ∀ q : quartetIndex S,
      quartetWeight S q * mega9StarForm p (quartetVal q) (mega9Lift (quadY z q)) +
      (1 / 4 : ℝ) * ∑ a : Fin 4, quartetWeight S q *
        mega9StarForm p (quartetVal q) (mega9Iota *ᵥ (tripleFace z q a - quadY z q)) =
      (1 / 4 : ℝ) * ∑ a : Fin 4, quartetWeight S q *
        mega9StarForm p (quartetVal q) (mega9Lift (tripleFace z q a)) := by
    intro q
    have h := starForm_four_avg_identity p (quartetVal q) (tripleFace z q)
    change mega9StarForm p (quartetVal q) (mega9Lift (quadY z q)) +
        (1 / 4 : ℝ) * ∑ a : Fin 4,
          mega9StarForm p (quartetVal q) (mega9Iota *ᵥ (tripleFace z q a - quadY z q)) =
      (1 / 4 : ℝ) * ∑ a : Fin 4, mega9StarForm p (quartetVal q) (mega9Lift (tripleFace z q a)) at h
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination quartetWeight S q * h
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (quartetIndex S))) rfl fun q _ => hpt q
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hcomm1 : ∑ q : quartetIndex S, ∑ a : Fin 4,
      quartetWeight S q * mega9StarForm p (quartetVal q)
        (mega9Iota *ᵥ (tripleFace z q a - quadY z q)) =
      ∑ a : Fin 4, ∑ q : quartetIndex S,
        quartetWeight S q * mega9StarForm p (quartetVal q)
          (mega9Iota *ᵥ (tripleFace z q a - quadY z q)) := Finset.sum_comm
  have hcomm2 : ∑ q : quartetIndex S, ∑ a : Fin 4,
      quartetWeight S q * mega9StarForm p (quartetVal q) (mega9Lift (tripleFace z q a)) =
      ∑ a : Fin 4, ∑ q : quartetIndex S,
        quartetWeight S q * mega9StarForm p (quartetVal q) (mega9Lift (tripleFace z q a)) :=
    Finset.sum_comm
  rw [hcomm1, hcomm2] at hsum
  have hd : ∀ a : Fin 4,
      ∑ q : quartetIndex S, quartetWeight S q *
          mega9StarForm p (quartetVal q) (mega9Iota *ᵥ (tripleFace z q a - quadY z q)) =
        ∑ q : quartetIndex S, quartetWeight S q *
          mega9StarForm p (quartetVal q) (mega9Iota *ᵥ quadD z q) := fun a =>
    sum_quartet_face_perm hz
      (fun t y u => mega9StarForm p t (mega9Iota *ᵥ (u - y))) a
  have hz1 : ∀ a : Fin 4,
      ∑ q : quartetIndex S, quartetWeight S q *
          mega9StarForm p (quartetVal q) (mega9Lift (tripleFace z q a)) =
        ∑ q : quartetIndex S, quartetWeight S q *
          mega9StarForm p (quartetVal q) (mega9Lift (quadZ₁ z q)) := fun a =>
    sum_quartet_face_perm hz (fun t _ u => mega9StarForm p t (mega9Lift u)) a
  simp_rw [hd, hz1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- **Exact finite-field `pair` identity (zero error at every finite field)**: for any symmetric
triple-chart vector `z` and any `p : Mega9OuterParams`, `3 ⟨y, P y⟩ - ⟨d, P d⟩ = 3 ⟨z₁, P z₂⟩`
identically on `quartetIndex S`. -/
theorem sum_quartet_pair_eq (p : Mega9OuterParams) (S : Finset (Option K))
    {z : Option K → Option K → Option K → Fin 3 → ℝ} (hz : IsSymmTriple z) :
    3 * (∑ q : quartetIndex S, quartetWeight S q *
        mega9Pair p (quartetVal q) (quadY z q) (quadY z q)) -
      (∑ q : quartetIndex S, quartetWeight S q *
        mega9Pair p (quartetVal q) (quadD z q) (quadD z q)) =
      3 * ∑ q : quartetIndex S, quartetWeight S q *
        mega9Pair p (quartetVal q) (quadZ₁ z q) (quadZ₂ z q) := by
  have hpt : ∀ q : quartetIndex S,
      3 * (quartetWeight S q * mega9Pair p (quartetVal q) (quadY z q) (quadY z q)) -
      (1 / 4 : ℝ) * ∑ a : Fin 4, quartetWeight S q *
        mega9Pair p (quartetVal q) (tripleFace z q a - quadY z q) (tripleFace z q a - quadY z q) =
      (1 / 4 : ℝ) * ∑ a : Fin 4, ∑ b ∈ Finset.univ.erase a, quartetWeight S q *
        mega9Pair p (quartetVal q) (tripleFace z q a) (tripleFace z q b) := by
    intro q
    have h := pair_four_avg_identity p (quartetVal q) (tripleFace z q)
    change 3 * mega9Pair p (quartetVal q) (quadY z q) (quadY z q) -
        (1 / 4 : ℝ) * ∑ a : Fin 4,
          mega9Pair p (quartetVal q) (tripleFace z q a - quadY z q)
            (tripleFace z q a - quadY z q) =
      (1 / 4 : ℝ) * ∑ a : Fin 4, ∑ b ∈ Finset.univ.erase a,
        mega9Pair p (quartetVal q) (tripleFace z q a) (tripleFace z q b) at h
    simp_rw [← Finset.mul_sum]
    linear_combination quartetWeight S q * h
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (quartetIndex S))) rfl fun q _ => hpt q
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hcomm1 : ∑ q : quartetIndex S, ∑ a : Fin 4,
      quartetWeight S q * mega9Pair p (quartetVal q)
        (tripleFace z q a - quadY z q) (tripleFace z q a - quadY z q) =
      ∑ a : Fin 4, ∑ q : quartetIndex S,
        quartetWeight S q * mega9Pair p (quartetVal q)
          (tripleFace z q a - quadY z q) (tripleFace z q a - quadY z q) := Finset.sum_comm
  have hcomm2 : ∑ q : quartetIndex S, ∑ a : Fin 4, ∑ b ∈ Finset.univ.erase a,
      quartetWeight S q * mega9Pair p (quartetVal q) (tripleFace z q a) (tripleFace z q b) =
      ∑ a : Fin 4, ∑ b ∈ Finset.univ.erase a, ∑ q : quartetIndex S,
        quartetWeight S q * mega9Pair p (quartetVal q) (tripleFace z q a) (tripleFace z q b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hcomm1, hcomm2] at hsum
  have hd : ∀ a : Fin 4,
      ∑ q : quartetIndex S, quartetWeight S q * mega9Pair p (quartetVal q)
          (tripleFace z q a - quadY z q) (tripleFace z q a - quadY z q) =
        ∑ q : quartetIndex S, quartetWeight S q *
          mega9Pair p (quartetVal q) (quadD z q) (quadD z q) := fun a =>
    sum_quartet_face_perm hz (fun t y u => mega9Pair p t (u - y) (u - y)) a
  have hp : ∀ a : Fin 4, ∀ b ∈ Finset.univ.erase a,
      ∑ q : quartetIndex S, quartetWeight S q *
          mega9Pair p (quartetVal q) (tripleFace z q a) (tripleFace z q b) =
        ∑ q : quartetIndex S, quartetWeight S q *
          mega9Pair p (quartetVal q) (quadZ₁ z q) (quadZ₂ z q) := fun a b hb =>
    sum_quartet_pair_perm hz (fun t u v => mega9Pair p t u v) (Finset.ne_of_mem_erase hb).symm
  have hrhs : ∑ a : Fin 4, ∑ b ∈ Finset.univ.erase a, ∑ q : quartetIndex S,
      quartetWeight S q * mega9Pair p (quartetVal q) (tripleFace z q a) (tripleFace z q b) =
      12 * ∑ q : quartetIndex S, quartetWeight S q *
        mega9Pair p (quartetVal q) (quadZ₁ z q) (quadZ₂ z q) := by
    have hinner : ∀ a : Fin 4,
        ∑ b ∈ Finset.univ.erase a, ∑ q : quartetIndex S,
          quartetWeight S q * mega9Pair p (quartetVal q) (tripleFace z q a) (tripleFace z q b) =
        3 * ∑ q : quartetIndex S, quartetWeight S q *
          mega9Pair p (quartetVal q) (quadZ₁ z q) (quadZ₂ z q) := fun a => by
      rw [Finset.sum_congr rfl fun b hb => hp a b hb, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      norm_num
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hrhs] at hsum
  linarith

/-- Empirical conditional average of `φ (quartetV a b c w)` over the `|S| - 3` remaining clique
points `w ∈ S \ {a, b, c}`. -/
def tripleAvg (S : Finset (Option K)) (φ : ℝ → ℝ) (a b c : Option K) : ℝ :=
  ((S.card : ℝ) - 3)⁻¹ * ∑ w ∈ ((S.erase a).erase b).erase c, φ (Quartet.quartetV K a b c w)

/-- The canonical finite-field triple-chart vector of empirical conditional means of
`![t - κ, t² - 1, t³ - 2 t]`. -/
def cliqueTripleVec (S : Finset (Option K)) (κ : ℝ) (a b c : Option K) : Fin 3 → ℝ :=
  ![tripleAvg S (fun t => t - κ) a b c,
    tripleAvg S (fun t => t ^ 2 - 1) a b c,
    tripleAvg S (fun t => t ^ 3 - 2 * t) a b c]

/-- The three nonconstant vertex test polynomials `![t - κ, t² - 1, t³ - 2 t]`. -/
def vertexPolyVec (κ t : ℝ) : Fin 3 → ℝ :=
  ![t - κ, t ^ 2 - 1, t ^ 3 - 2 * t]

theorem tripleAvg_symm (S : Finset (Option K)) (φ : ℝ → ℝ) :
    IsSymmTriple (tripleAvg S φ) := by
  constructor
  · intro a b c
    unfold tripleAvg
    rw [Finset.erase_right_comm (s := S)]
    congr 1
    refine Finset.sum_congr rfl fun w _ => congrArg φ ?_
    exact FinalSlotIdentification.quartetV_perm ![a, b, c, w] (Equiv.swap 0 1)
  · intro a b c
    unfold tripleAvg
    rw [Finset.erase_right_comm (s := S.erase a)]
    congr 1
    refine Finset.sum_congr rfl fun w _ => congrArg φ ?_
    exact FinalSlotIdentification.quartetV_perm ![a, b, c, w] (Equiv.swap 1 2)

theorem cliqueTripleVec_symm (S : Finset (Option K)) (κ : ℝ) :
    IsSymmTriple (cliqueTripleVec S κ) := by
  constructor <;> intro a b c <;> ext i <;> fin_cases i <;> dsimp [cliqueTripleVec]
  · exact (tripleAvg_symm S _).1 a b c
  · exact (tripleAvg_symm S _).1 a b c
  · exact (tripleAvg_symm S _).1 a b c
  · exact (tripleAvg_symm S _).2 a b c
  · exact (tripleAvg_symm S _).2 a b c
  · exact (tripleAvg_symm S _).2 a b c

omit [Field K] [Fintype K] in
/-- Peeling off the first coordinate of an ordered quadruple into a triple `(q₁, q₂, q₃)` and a
remaining point `q₀ ∈ ((S.erase q₁).erase q₂).erase q₃`. -/
private lemma sum_orderedQuadruples_by_tail (S : Finset (Option K))
    (G : Option K → Option K × Option K × Option K → ℝ) :
    ∑ q ∈ Quartet.orderedQuadruples S, G q.1 q.2 =
      ∑ t ∈ Spectral.orderedTriples S,
        ∑ w ∈ ((S.erase t.1).erase t.2.1).erase t.2.2, G w t := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun q _ => ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] at hq
    simp only [Finset.mem_sigma, Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product,
      Finset.mem_erase]
    exact ⟨⟨⟨hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2⟩, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2⟩,
      hq.2.2.2.1, hq.2.2.1, hq.2.1, hq.1.1⟩
  · intro q₁ _ q₂ _ h
    exact Prod.ext (by simpa using (Sigma.mk.inj_iff.mp h).2) (congrArg Sigma.fst h)
  · intro ⟨t, w⟩ htw
    simp only [Finset.mem_sigma, Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product,
      Finset.mem_erase] at htw
    refine ⟨(w, t), ?_, rfl⟩
    simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨htw.2.2.2.2, htw.1.1.1, htw.1.1.2.1, htw.1.1.2.2⟩,
      htw.2.2.2.1, htw.2.2.1, htw.2.1, htw.1.2.1, htw.1.2.2.1, htw.1.2.2.2⟩
  · intro _ _; rfl

/-- Exact conditional-expectation orthogonality: for `z = cliqueTripleVec S κ`, every component of
`vertexPolyVec κ (quartetVal q) - quadZ₁ z q` is orthogonal on `quartetIndex S` to every function
of the triple `(q.2.1, q.2.2.1, q.2.2.2)` (in particular to `mega9Lift (quadZ₁ z q) j`).
Hence the Lagrange-multiplier block `G + Gᵀ` in `mega9KStar p` sums to zero identically at every
finite field when `κ = p.c`. -/
theorem sum_quartet_lagrange_eq_zero {S : Finset (Option K)} (hS : 4 ≤ S.card) (κ : ℝ)
    (i : Fin 3) (j : Fin 4) :
    ∑ q : quartetIndex S, quartetWeight S q *
        (vertexPolyVec κ (quartetVal q) i - quadZ₁ (cliqueTripleVec S κ) q i) *
        mega9Lift (quadZ₁ (cliqueTripleVec S κ) q) j = 0 := by
  have hn3 : (0 : ℝ) < (S.card : ℝ) - 3 := by
    have : (4 : ℝ) ≤ S.card := by exact_mod_cast hS
    linarith
  have hrew : ∑ q : quartetIndex S, quartetWeight S q *
        (vertexPolyVec κ (quartetVal q) i - quadZ₁ (cliqueTripleVec S κ) q i) *
        mega9Lift (quadZ₁ (cliqueTripleVec S κ) q) j =
      ((Quartet.orderedQuadruples S).card : ℝ)⁻¹ *
        ∑ q ∈ Quartet.orderedQuadruples S,
          (vertexPolyVec κ (Quartet.quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2) i -
            cliqueTripleVec S κ q.2.1 q.2.2.1 q.2.2.2 i) *
          mega9Lift (cliqueTripleVec S κ q.2.1 q.2.2.1 q.2.2.2) j := by
    rw [← Finset.sum_coe_sort (Quartet.orderedQuadruples S), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [quartetWeight, quartetVal, quadZ₁, tripleFace, Matrix.cons_val_zero]
    ring
  rw [hrew]
  refine mul_eq_zero_of_right _ ?_
  rw [sum_orderedQuadruples_by_tail S (fun w t =>
    (vertexPolyVec κ (Quartet.quartetV K w t.1 t.2.1 t.2.2) i -
      cliqueTripleVec S κ t.1 t.2.1 t.2.2 i) *
    mega9Lift (cliqueTripleVec S κ t.1 t.2.1 t.2.2) j)]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [← Finset.sum_mul]
  refine mul_eq_zero_of_left ?_ _
  obtain ⟨⟨h1, h2, h3⟩, h12, h13, h23⟩ := by
    simpa only [Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product] using ht
  have hcard : ((((S.erase t.1).erase t.2.1).erase t.2.2).card : ℝ) = (S.card : ℝ) - 3 := by
    have hm2 : t.2.1 ∈ S.erase t.1 := Finset.mem_erase.mpr ⟨h12.symm, h2⟩
    have hm3 : t.2.2 ∈ (S.erase t.1).erase t.2.1 :=
      Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, h3⟩⟩
    rw [Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem h1,
      Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (by omega : 3 ≤ S.card)]
    norm_num
  have hv_rot : ∀ w : Option K,
      Quartet.quartetV K w t.1 t.2.1 t.2.2 = Quartet.quartetV K t.1 t.2.1 t.2.2 w := fun w => by
    unfold Quartet.quartetV
    congr 1
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have havg : ∀ φ : ℝ → ℝ,
      (∑ w ∈ ((S.erase t.1).erase t.2.1).erase t.2.2,
          φ (Quartet.quartetV K w t.1 t.2.1 t.2.2)) -
        ((S.card : ℝ) - 3) * tripleAvg S φ t.1 t.2.1 t.2.2 = 0 := fun φ => by
    simp_rw [hv_rot, tripleAvg, ← mul_assoc, mul_inv_cancel₀ hn3.ne', one_mul, sub_self]
  fin_cases i
  · exact havg (fun t => t - κ)
  · exact havg (fun t => t ^ 2 - 1)
  · exact havg (fun t => t ^ 3 - 2 * t)

/-- Uniform pointwise bound constant `max 4 (2 + |c|)` for `cliqueTripleVec S c` on prime fields. -/
def cliqueM (c : ℝ) : ℝ := max 4 (2 + |c|)

theorem cliqueM_nonneg (c : ℝ) : 0 ≤ cliqueM c :=
  le_trans (by norm_num) (le_max_left 4 (2 + |c|))

private lemma abs_vertexPolyVec_le_cliqueM {c t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) (i : Fin 3) :
    |vertexPolyVec c t i| ≤ cliqueM c := by
  have habs : |t| ≤ 2 := abs_le.mpr ht
  have hsq : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
  fin_cases i
  · change |t - c| ≤ max 4 (2 + |c|)
    exact (abs_sub t c).trans (le_trans (by linarith) (le_max_right 4 (2 + |c|)))
  · change |t ^ 2 - 1| ≤ max 4 (2 + |c|)
    have h1 : |t ^ 2 - 1| ≤ 3 := abs_le.mpr ⟨by nlinarith [sq_nonneg t], by linarith⟩
    exact le_trans h1 (le_trans (by norm_num) (le_max_left 4 (2 + |c|)))
  · change |t ^ 3 - 2 * t| ≤ max 4 (2 + |c|)
    have hfact : t ^ 3 - 2 * t = t * (t ^ 2 - 2) := by ring
    have h2 : |t ^ 2 - 2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg t], by linarith⟩
    have h3 : |t ^ 3 - 2 * t| ≤ 4 := by
      rw [hfact, abs_mul]
      calc |t| * |t ^ 2 - 2| ≤ 2 * 2 := mul_le_mul habs h2 (abs_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    exact le_trans h3 (le_max_left 4 (2 + |c|))

/-- Pointwise bound on every coordinate of `cliqueTripleVec S c` on distinct triples of a prime
field `ZMod p` (`p ≡ 1 (mod 4)`). -/
theorem abs_cliqueTripleVec_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : 4 ≤ S.card) (c : ℝ)
    {a b d : Option (ZMod p)} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (i : Fin 3) :
    |cliqueTripleVec S c a b d i| ≤ cliqueM c := by
  have hn3 : (0 : ℝ) < (S.card : ℝ) - 3 := by
    have : (4 : ℝ) ≤ S.card := by exact_mod_cast hS
    linarith
  have hm2 : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hm3 : d ∈ (S.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, hd⟩⟩
  have hcard : ((((S.erase a).erase b).erase d).card : ℝ) = (S.card : ℝ) - 3 := by
    rw [Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem ha,
      Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (by omega : 3 ≤ S.card)]
    norm_num
  have hbound : ∀ φ : ℝ → ℝ, (∀ t ∈ Set.Icc (-2 : ℝ) 2, |φ t| ≤ cliqueM c) →
      |tripleAvg S φ a b d| ≤ cliqueM c := by
    intro φ hφ
    rw [tripleAvg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn3.le)]
    have hsum : |∑ w ∈ ((S.erase a).erase b).erase d, φ (Quartet.quartetV (ZMod p) a b d w)| ≤
        ((S.card : ℝ) - 3) * cliqueM c := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ w ∈ ((S.erase a).erase b).erase d, |φ (Quartet.quartetV (ZMod p) a b d w)|
          ≤ ∑ _w ∈ ((S.erase a).erase b).erase d, cliqueM c := by
            refine Finset.sum_le_sum fun w hw => hφ _ ?_
            obtain ⟨hwd, hw'⟩ := Finset.mem_erase.mp hw
            obtain ⟨hwb, hw''⟩ := Finset.mem_erase.mp hw'
            obtain ⟨hwa, _⟩ := Finset.mem_erase.mp hw''
            exact abs_le.mp (TwoCopiesRowLimitBridge.abs_quartetV_le_two_of_distinct hp4
              hab had hbd hwa.symm hwb.symm hwd.symm)
        _ = ((S.card : ℝ) - 3) * cliqueM c := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
    calc ((S.card : ℝ) - 3)⁻¹ *
          |∑ w ∈ ((S.erase a).erase b).erase d, φ (Quartet.quartetV (ZMod p) a b d w)|
        ≤ ((S.card : ℝ) - 3)⁻¹ * (((S.card : ℝ) - 3) * cliqueM c) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn3.le)
      _ = cliqueM c := by rw [← mul_assoc, inv_mul_cancel₀ hn3.ne', one_mul]
  fin_cases i
  · exact hbound _ fun t ht => abs_vertexPolyVec_le_cliqueM ht 0
  · exact hbound _ fun t ht => abs_vertexPolyVec_le_cliqueM ht 1
  · exact hbound _ fun t ht => abs_vertexPolyVec_le_cliqueM ht 2

theorem tripleFace_cliqueTripleVec_bound {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : 4 ≤ S.card) (c : ℝ)
    (q : quartetIndex S) (a : Fin 4) (i : Fin 3) :
    |tripleFace (cliqueTripleVec S c) q a i| ≤ cliqueM c := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h12, h13, h14, h23, h24, h34⟩ := by
    simpa only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] using q.property
  fin_cases a
  · exact abs_cliqueTripleVec_le hp4 hS c h2 h3 h4 h23 h24 h34 i
  · exact abs_cliqueTripleVec_le hp4 hS c h1 h3 h4 h13 h14 h34 i
  · exact abs_cliqueTripleVec_le hp4 hS c h1 h2 h4 h12 h14 h24 i
  · exact abs_cliqueTripleVec_le hp4 hS c h1 h2 h3 h12 h13 h23 i

theorem quadZ₁_bound {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : 4 ≤ S.card) (c : ℝ) (q : quartetIndex S) (i : Fin 3) :
    |quadZ₁ (cliqueTripleVec S c) q i| ≤ cliqueM c :=
  tripleFace_cliqueTripleVec_bound hp4 hS c q 0 i

theorem quadZ₂_bound {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : 4 ≤ S.card) (c : ℝ) (q : quartetIndex S) (i : Fin 3) :
    |quadZ₂ (cliqueTripleVec S c) q i| ≤ cliqueM c :=
  tripleFace_cliqueTripleVec_bound hp4 hS c q 1 i

theorem quadY_bound {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : 4 ≤ S.card) (c : ℝ) (q : quartetIndex S) (i : Fin 3) :
    |quadY (cliqueTripleVec S c) q i| ≤ cliqueM c := by
  simp only [quadY, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hsum : |∑ a : Fin 4, tripleFace (cliqueTripleVec S c) q a i| ≤ 4 * cliqueM c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : Fin 4, |tripleFace (cliqueTripleVec S c) q a i|
        ≤ ∑ _a : Fin 4, cliqueM c :=
          Finset.sum_le_sum fun a _ => tripleFace_cliqueTripleVec_bound hp4 hS c q a i
      _ = 4 * cliqueM c := by simp
  linarith

theorem sum_quartet_quadD_sqNorm_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : 4 ≤ S.card) (c : ℝ) :
    ∑ q : quartetIndex S, quartetWeight S q * sqNorm (quadD (cliqueTripleVec S c) q) ≤
      12 * cliqueM c ^ 2 := by
  have hpt : ∀ q : quartetIndex S, sqNorm (quadD (cliqueTripleVec S c) q) ≤ 12 * cliqueM c ^ 2 := by
    intro q
    unfold sqNorm
    calc ∑ i : Fin 3, (quadD (cliqueTripleVec S c) q i) ^ 2
        ≤ ∑ _i : Fin 3, (2 * cliqueM c) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have habs : |quadD (cliqueTripleVec S c) q i| ≤ 2 * cliqueM c := by
            have h1 := quadZ₁_bound hp4 hS c q i
            have h2 := quadY_bound hp4 hS c q i
            exact (abs_sub _ _).trans (by linarith)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = 12 * cliqueM c ^ 2 := by simp; ring
  calc ∑ q : quartetIndex S, quartetWeight S q * sqNorm (quadD (cliqueTripleVec S c) q)
      ≤ ∑ q : quartetIndex S, quartetWeight S q * (12 * cliqueM c ^ 2) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hpt q) (quartetWeight_nonneg S q)
    _ = (∑ q : quartetIndex S, quartetWeight S q) * (12 * cliqueM c ^ 2) := (Finset.sum_mul ..).symm
    _ = 12 * cliqueM c ^ 2 := by rw [quartetWeight_sum hS, one_mul]

/-- **Exact finite-field `chart` identity**: the mean square of `quadZ₁ (cliqueTripleVec S κ) q 0`
over `quartetIndex S` equals `n⁴ / ((n - 1)(n - 2)(n - 3)²) · shareMoment (quartetFun S κ) 3`. -/
theorem sum_quartet_z1_zero_sq_eq {S : Finset (Option K)} (hS : 4 ≤ S.card) (κ : ℝ) :
    ∑ q : quartetIndex S, quartetWeight S q * (quadZ₁ (cliqueTripleVec S κ) q 0) ^ 2 =
      ((S.card : ℝ) ^ 4 /
        (((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) * ((S.card : ℝ) - 3) ^ 2)) *
        shareMoment (quartetFun S κ) 3 := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have h4 : (4 : ℝ) ≤ S.card := by exact_mod_cast hS
  have hn0 : (S.card : ℝ) ≠ 0 := by linarith
  have hn1 : (S.card : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (S.card : ℝ) - 2 ≠ 0 := by linarith
  have hn3 : (S.card : ℝ) - 3 ≠ 0 := by linarith
  have hlhs : ∑ q : quartetIndex S, quartetWeight S q * (quadZ₁ (cliqueTripleVec S κ) q 0) ^ 2 =
      ((Quartet.orderedQuadruples S).card : ℝ)⁻¹ *
        ∑ q ∈ Quartet.orderedQuadruples S,
          tripleAvg S (fun t => t - κ) q.2.1 q.2.2.1 q.2.2.2 ^ 2 := by
    rw [← Finset.sum_coe_sort (Quartet.orderedQuadruples S), Finset.mul_sum]
    rfl
  rw [hlhs, sum_orderedQuadruples_by_tail S
    (fun _ t => tripleAvg S (fun x => x - κ) t.1 t.2.1 t.2.2 ^ 2)]
  have hinner : ∀ t ∈ Spectral.orderedTriples S,
      ∑ _w ∈ ((S.erase t.1).erase t.2.1).erase t.2.2,
        tripleAvg S (fun x => x - κ) t.1 t.2.1 t.2.2 ^ 2 =
      ((S.card : ℝ) - 3) * tripleAvg S (fun x => x - κ) t.1 t.2.1 t.2.2 ^ 2 := by
    intro t ht
    obtain ⟨⟨h1, h2, h3⟩, h12, h13, h23⟩ := by
      simpa only [Spectral.orderedTriples, Finset.mem_filter, Finset.mem_product] using ht
    have hm2 : t.2.1 ∈ S.erase t.1 := Finset.mem_erase.mpr ⟨h12.symm, h2⟩
    have hm3 : t.2.2 ∈ (S.erase t.1).erase t.2.1 :=
      Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, h3⟩⟩
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm2,
      Finset.card_erase_of_mem h1, Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (by omega : 3 ≤ S.card)]
    norm_num
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  -- Compare `∑ t ∈ orderedTriples S, tripleAvg²` with `shareMoment (quartetFun S κ) 3`.
  have hshare : shareMoment (quartetFun S κ) 3 =
      ((S.card : ℝ) ^ 5)⁻¹ *
        ∑ t ∈ Spectral.orderedTriples S,
          (∑ w ∈ ((S.erase t.1).erase t.2.1).erase t.2.2,
            (Quartet.quartetV K t.1 t.2.1 t.2.2 w - κ)) ^ 2 := by
    rw [shareMoment_three_quartetFun hS_ne, condMoment_012_quartetFun hS_ne]
    have hsplit : ∑ i : S, ∑ j : S, ∑ k : S, ((S.card : ℝ)⁻¹ * tripleSum S κ i j k) ^ 2 =
        ((S.card : ℝ) ^ 2)⁻¹ *
          ∑ t ∈ Spectral.orderedTriples S,
            (∑ w ∈ ((S.erase t.1).erase t.2.1).erase t.2.2,
              (Quartet.quartetV K t.1 t.2.1 t.2.2 w - κ)) ^ 2 := by
      have hterm : ∀ i j k : S,
          ((S.card : ℝ)⁻¹ * tripleSum S κ i j k) ^ 2 =
          ((S.card : ℝ) ^ 2)⁻¹ *
            (if (i : Option K) ≠ j ∧ (i : Option K) ≠ k ∧ (j : Option K) ≠ k then
              (∑ w ∈ ((S.erase (i : Option K)).erase j).erase k,
                (Quartet.quartetV K i j k w - κ)) ^ 2 else 0) := by
        intro i j k
        by_cases hd : i ≠ j ∧ i ≠ k ∧ j ≠ k
        · have hd' : (i : Option K) ≠ j ∧ (i : Option K) ≠ k ∧ (j : Option K) ≠ k :=
            ⟨fun h => hd.1 (Subtype.ext h), fun h => hd.2.1 (Subtype.ext h),
              fun h => hd.2.2 (Subtype.ext h)⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hd'), tripleSum_eq S κ hd.1 hd.2.1 hd.2.2,
            mul_pow, inv_pow]
        · have hd' : ¬ ((i : Option K) ≠ j ∧ (i : Option K) ≠ k ∧ (j : Option K) ≠ k) :=
            fun ⟨e1, e2, e3⟩ => hd ⟨fun h => e1 (congrArg Subtype.val h),
              fun h => e2 (congrArg Subtype.val h), fun h => e3 (congrArg Subtype.val h)⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false hd'), tripleSum_of_not_distinct S κ hd,
            mul_zero, zero_pow two_ne_zero, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hcoe : ∀ F : Option K → Option K → Option K → ℝ,
          ∑ i : S, ∑ j : S, ∑ k : S, F i j k = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, F a b c := fun F =>
        (Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun j _ =>
          Finset.sum_coe_sort S (F i.val j.val)).trans
            (Finset.sum_coe_sort S (fun b => ∑ c ∈ S, F i.val b c))).trans
          (Finset.sum_coe_sort S (fun a => ∑ b ∈ S, ∑ c ∈ S, F a b c))
      refine (hcoe fun a b c => if a ≠ b ∧ a ≠ c ∧ b ≠ c then
        (∑ w ∈ ((S.erase a).erase b).erase c, (Quartet.quartetV K a b c w - κ)) ^ 2 else 0).trans ?_
      simp only [Spectral.orderedTriples, Finset.sum_filter, Finset.sum_product]
    rw [hsplit]
    field_simp
  have havg_sq : ∑ t ∈ Spectral.orderedTriples S,
      tripleAvg S (fun x => x - κ) t.1 t.2.1 t.2.2 ^ 2 =
      (((S.card : ℝ) - 3) ^ 2)⁻¹ *
        ∑ t ∈ Spectral.orderedTriples S,
          (∑ w ∈ ((S.erase t.1).erase t.2.1).erase t.2.2,
            (Quartet.quartetV K t.1 t.2.1 t.2.2 w - κ)) ^ 2 := by
    simp only [tripleAvg, mul_pow, inv_pow, ← Finset.mul_sum]
  rw [havg_sq, hshare, card_orderedQuadruples_eq, fall4]
  field_simp

/-- **Unconditional `chart_tendsto`**: for every strict trace bundle `tr`, the empirical mean square
of `quadZ₁ (cliqueTripleVec (tr.seq.S k) a.q.c) q 0` converges to `tr.m 2`. -/
theorem cliqueChart_tendsto {a : Replay} {H : ℝ}
    (tr : StrictConvergentPrimeCliqueTraces a H) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      ∑ q : quartetIndex (tr.seq.S k), quartetWeight (tr.seq.S k) q *
        (quadZ₁ (cliqueTripleVec (tr.seq.S k) (a.q.c : ℝ)) q 0) ^ 2)
      atTop (𝓝 (tr.m 2)) := by
  have hx : Tendsto (fun k => ((tr.seq.S k).card : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tr.seq.card_real_tendsto
  have hfactor : Tendsto (fun k =>
      ((tr.seq.S k).card : ℝ) ^ 4 /
        ((((tr.seq.S k).card : ℝ) - 1) * (((tr.seq.S k).card : ℝ) - 2) *
          (((tr.seq.S k).card : ℝ) - 3) ^ 2)) atTop (𝓝 1) := by
    have hden : Tendsto (fun k =>
        (1 - ((tr.seq.S k).card : ℝ)⁻¹) * (1 - 2 * ((tr.seq.S k).card : ℝ)⁻¹) *
          (1 - 3 * ((tr.seq.S k).card : ℝ)⁻¹) ^ 2) atTop (𝓝 1) := by
      have h1 := hx.const_sub 1
      have h2 := (hx.const_mul 2).const_sub 1
      have h3 := ((hx.const_mul 3).const_sub 1).pow 2
      simpa using (h1.mul h2).mul h3
    have hinv := hden.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr fun k => ?_
    have h5 : (5 : ℝ) ≤ (tr.seq.S k).card := by exact_mod_cast tr.seq.card_ge_five k
    have hn0 : ((tr.seq.S k).card : ℝ) ≠ 0 := by linarith
    have hn1 : ((tr.seq.S k).card : ℝ) - 1 ≠ 0 := by linarith
    have hn2 : ((tr.seq.S k).card : ℝ) - 2 ≠ 0 := by linarith
    have hn3 : ((tr.seq.S k).card : ℝ) - 3 ≠ 0 := by linarith
    field_simp
  have hM3 : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      shareMoment (quartetFun (tr.seq.S k) (a.q.c : ℝ)) 3) atTop (𝓝 (tr.m 2)) := by
    exact shareMoment_three_tendsto tr.toConvergent.ext tr.c_pos tr.toConvergent.hBT
  have hprod := hfactor.mul hM3
  rw [one_mul] at hprod
  refine hprod.congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  exact (sum_quartet_z1_zero_sq_eq (by have := tr.seq.card_ge_five k; omega) (a.q.c : ℝ)).symm

end TripleCharts

/-! ## Section 3: Concrete exterior coordinate and unconditional `hW` limit (`→ tr.m 57`) -/

section ExteriorChart

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The finite exterior index set `S × S × S × Sᶜ` of three independent clique marks and an
exterior vertex. -/
abbrev extIndex (S : Finset (Option K)) :=
  ↥S × ↥S × ↥S × ↥(Sᶜ)

/-- Uniform mark weight `|S|⁻³` on `extIndex S` (no probability normalization on `Sᶜ`). -/
def extWeight (S : Finset (Option K)) : extIndex S → ℝ :=
  fun _ => ((S.card : ℝ)⁻¹) ^ 3

/-- The exterior spectral coordinate `TwoCopies.outside` on `extIndex S`. -/
def extVal {S : Finset (Option K)} (j : extIndex S) : ℝ :=
  TwoCopies.outside j.1.val j.2.1.val j.2.2.1.val j.2.2.2.val

/-- The concrete coordinate-0 exterior vector `TwoCopies.weight` on `extIndex S`. -/
def extW0 (S : Finset (Option K)) (j : extIndex S) : ℝ :=
  TwoCopies.weight S j.1.val j.2.1.val j.2.2.1.val j.2.2.2.val

/-- Assemble a full `Fin 5 → ℝ` exterior vector from `extW0 S` and four higher coordinates `wHi`. -/
def extVec (S : Finset (Option K)) (wHi : extIndex S → Fin 4 → ℝ) (j : extIndex S) : Fin 5 → ℝ :=
  Fin.cons (extW0 S j) (wHi j)

theorem extVec_zero (S : Finset (Option K)) (wHi : extIndex S → Fin 4 → ℝ) (j : extIndex S) :
    extVec S wHi j 0 = extW0 S j := rfl

omit [Field K] in
theorem extWeight_nonneg (S : Finset (Option K)) (j : extIndex S) :
    0 ≤ extWeight S j := by
  unfold extWeight
  positivity

/-- Over every prime field `ZMod p` (`p ≡ 1 (mod 4)`), `extVal j ∈ [-2, 2]` holds for every
`j : extIndex S`, including all mark coincidences. -/
theorem extVal_mem_Icc {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (j : extIndex S) :
    extVal j ∈ Set.Icc (-2 : ℝ) 2 :=
  abs_le.mp (TwoCopiesRowLimitBridge.abs_outside_le_two hp4
    j.1.property j.2.1.property j.2.2.1.property j.2.2.2.property)

theorem sum_extWeight_eq_outerRows (S : Finset (Option K)) (φ : ℝ → ℝ → ℝ) :
    ∑ j : extIndex S, extWeight S j * φ (extVal j) (extW0 S j) =
      TwoCopies.outerRows S (fun s w _ => φ s w) := by
  have hcoe :
      ∑ j : extIndex S, φ (extVal j) (extW0 S j) =
        ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ z ∈ Sᶜ,
          φ (TwoCopies.outside i j k z) (TwoCopies.weight S i j k z) := by
    simp only [extVal, extW0, Fintype.sum_prod_type]
    refine (Finset.sum_coe_sort S fun a =>
        ∑ j : S, ∑ k : S, ∑ z : ↥(Sᶜ),
          φ (TwoCopies.outside a j.val k.val z.val)
            (TwoCopies.weight S a j.val k.val z.val)).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (Finset.sum_coe_sort S fun b =>
        ∑ k : S, ∑ z : ↥(Sᶜ),
          φ (TwoCopies.outside a b k.val z.val) (TwoCopies.weight S a b k.val z.val)).trans ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine (Finset.sum_coe_sort S fun c =>
        ∑ z : ↥(Sᶜ),
          φ (TwoCopies.outside a b c z.val) (TwoCopies.weight S a b c z.val)).trans ?_
    exact Finset.sum_congr rfl fun c _ =>
      Finset.sum_coe_sort (Sᶜ) fun z => φ (TwoCopies.outside a b c z) (TwoCopies.weight S a b c z)
  simp only [extWeight, ← Finset.mul_sum, hcoe, TwoCopies.outerRows, TwoCopies.marks,
    Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  ring

theorem extBiasMoment_eq_moment_two {S : Finset (Option K)} (hS : S.Nonempty) :
    extBiasMoment K S (Sᶜ) = moment S 2 := by
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hq : (Fintype.card K : ℝ) ≠ 0 := by positivity
  have hg : ∀ z : Option K, cliqueSignSum K S z = (S.card : ℝ) * cliqueBias K S z := fun z => by
    rw [cliqueBias, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]; rfl
  simp only [extBiasMoment, moment, biasSq, hg, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  field_simp

/-- Exact finite-field `L²` norm of the concrete coordinate-0 exterior vector `extW0 S`. -/
theorem sum_extWeight_w0_sq_eq (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : S.Nonempty) :
    ∑ j : extIndex S, extWeight S j * (extW0 S j) ^ 2 =
      (1 - cliqueCp S ^ 2 + 3 * moment S 2) / 4 := by
  rw [sum_extWeight_eq_outerRows S (fun _ w => w ^ 2), TwoCopies.exterior_mass hq hcl hS,
    mul_assoc 3, ← TwoCopies.bias_eq hS, extBiasMoment_eq_moment_two hS]

/-- Unconditional bound `∑ β · w₀² ≤ 1` for every projective clique over every admissible field. -/
theorem sum_extWeight_w0_sq_le_one (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : S.Nonempty) :
    ∑ j : extIndex S, extWeight S j * (extW0 S j) ^ 2 ≤ 1 := by
  rw [sum_extWeight_w0_sq_eq hq hcl hS]
  have hm2 : moment S 2 ≤ moment S 1 := by
    unfold moment
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
    have hd := biasSq_mem (S := S) hq z
    nlinarith [hd.1, hd.2]
  rw [moment_one hq hS hcl] at hm2
  nlinarith [sq_nonneg (cliqueCp S)]

theorem sqNorm_extVec (S : Finset (Option K)) (wHi : extIndex S → Fin 4 → ℝ) (j : extIndex S) :
    sqNorm (extVec S wHi j) = (extW0 S j) ^ 2 + sqNorm (wHi j) := by
  simp only [sqNorm, extVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem sum_extWeight_extVec_sqNorm_le (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : S.Nonempty) (wHi : extIndex S → Fin 4 → ℝ) :
    ∑ j : extIndex S, extWeight S j * sqNorm (extVec S wHi j) ≤
      1 + ∑ j : extIndex S, extWeight S j * sqNorm (wHi j) := by
  simp_rw [sqNorm_extVec, mul_add, Finset.sum_add_distrib]
  linarith [sum_extWeight_w0_sq_le_one hq hcl hS]

/-- Exact finite-field identity: the exterior quadratic form `∑ β · s · w₀²` equals
`exteriorMeanModel S`. -/
theorem sum_extWeight_val_w0_sq_eq (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) :
    ∑ j : extIndex S, extWeight S j * (extVal j * (extW0 S j) ^ 2) = exteriorMeanModel S := by
  rw [sum_extWeight_eq_outerRows S (fun s w => s * w ^ 2), TwoCopies.exterior_cubic hq S,
    exteriorMeanModel]

/-- Exact identity `4 * extLinearTerm S Sᶜ = 3 * traceBG S`. -/
theorem four_mul_extLinearTerm_compl_eq {S : Finset (Option K)} (hS : S.Nonempty) :
    4 * extLinearTerm S (Sᶜ) = 3 * traceBG S := by
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hq : (Fintype.card K : ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt (Fintype.card K : ℝ) ≠ 0 := by positivity
  have hg : ∀ z : Option K, cliqueSignSum K S z = (S.card : ℝ) * cliqueBias K S z := fun z => by
    rw [cliqueBias, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]; rfl
  simp only [extLinearTerm, traceBG, pairB, pairG, Finset.sum_product, projU, Matrix.smul_apply,
    smul_eq_mul, hg, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
  field_simp

private lemma cliqueCorrH_ext_clique (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    {z u : Option K} (hu : u ∈ S) :
    cliqueCorrH K S z u = cliqueBias K S z - (S.card : ℝ)⁻¹ * projConfR K z u := by
  rw [cliqueCorrH, cliqueBias, ← Finset.add_sum_erase S _ hu, ← Finset.add_sum_erase S _ hu,
    projConfR_diag hq, mul_zero, zero_add]
  have hterm : ∀ a ∈ S.erase u, projConfR K z a * projConfR K u a = projConfR K z a := by
    intro a ha
    rw [hcl u hu a (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1.symm, mul_one]
  rw [Finset.sum_congr rfl hterm]
  ring

private lemma sum_clique_projConf_mul_corr_cube (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : S.Nonempty) {z : Option K} (hz : z ∈ Sᶜ) :
    ∑ u ∈ S, projConfR K z u * cliqueCorrH K S z u ^ 3 =
      (S.card : ℝ) * biasSq S z ^ 2 + (-3 + 3 * (S.card : ℝ)⁻¹) * biasSq S z -
        (S.card : ℝ)⁻¹ ^ 2 := by
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hterm : ∀ u ∈ S,
      projConfR K z u * cliqueCorrH K S z u ^ 3 =
        projConfR K z u * (cliqueBias K S z ^ 3 + 3 * (S.card : ℝ)⁻¹ ^ 2 * cliqueBias K S z) -
          3 * (S.card : ℝ)⁻¹ * biasSq S z - (S.card : ℝ)⁻¹ ^ 3 := by
    intro u hu
    rw [cliqueCorrH_ext_clique hq hcl hu]
    have hsq : projConfR K z u ^ 2 = 1 :=
      projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hu (Finset.mem_compl.mp hz)).symm
    simp only [biasSq]
    linear_combination
      (-3 * (S.card : ℝ)⁻¹ * cliqueBias K S z ^ 2 +
        3 * (S.card : ℝ)⁻¹ ^ 2 * cliqueBias K S z * projConfR K z u -
        (S.card : ℝ)⁻¹ ^ 3 * projConfR K z u ^ 2 - (S.card : ℝ)⁻¹ ^ 3) * hsq
  have hsumC : ∑ u ∈ S, projConfR K z u = (S.card : ℝ) * cliqueBias K S z := by
    rw [cliqueBias, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, hsumC,
    biasSq]
  field_simp
  ring

private lemma low_prod_subset (S : Finset (Option K)) (δ : ℝ) :
    (Sᶜ.filter fun z => |cliqueBias K S z| ≤ δ) ×ˢ
      (Sᶜ.filter fun z => |cliqueBias K S z| ≤ δ) ⊆ Sᶜ ×ˢ Sᶜ :=
  Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Exact finite-field decomposition of `4 * extCubicTerm K S Sᶜ` into `cross S δ h`, the sixth
bias moment `(n / √q) H₆`, an explicit `O(1 / √q)` remainder, and the low-bias square error. -/
theorem four_mul_extCubicTerm_eq (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : S.Nonempty) (δ : ℝ) :
    let low := Sᶜ.filter fun z => |cliqueBias K S z| ≤ δ
    4 * extCubicTerm K S (Sᶜ) =
      cross S δ (cliqueCorrH K S) +
      (S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ) * moment S 3 +
      (1 / Real.sqrt (Fintype.card K : ℝ)) *
        ((-4 + 3 * (S.card : ℝ)⁻¹) * moment S 2 +
          ((S.card : ℝ)⁻¹ - (S.card : ℝ)⁻¹ ^ 2) * moment S 1) +
      (∑ t ∈ low ×ˢ low, overlap S t.1 t.2 *
        ((S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ) * projConfR K t.1 t.2 *
          cliqueCorrH K S t.1 t.2 * ((biasSq S t.1 + biasSq S t.2) / 2))) /
        (Fintype.card K : ℝ) := by
  intro low
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hp : (0 : ℝ) < Fintype.card K := by positivity
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_pos.mpr hp
  have hpref : 4 * extCubicTerm K S (Sᶜ) =
      ((S.card : ℝ) / ((Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ))) *
        ∑ z ∈ Sᶜ, biasSq S z * ∑ u : Option K, projConfR K z u * cliqueCorrH K S z u ^ 3 := by
    rw [extCubicTerm, div_eq_inv_mul, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hg : cliqueSignSum K S z = (S.card : ℝ) * cliqueBias K S z := by
      rw [cliqueBias, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]; rfl
    rw [hg, biasSq]
    field_simp
  rw [hpref]
  have hsplit_u : ∑ z ∈ Sᶜ, biasSq S z * ∑ u : Option K, projConfR K z u * cliqueCorrH K S z u ^ 3 =
      (∑ z ∈ Sᶜ, biasSq S z * ∑ u ∈ S, projConfR K z u * cliqueCorrH K S z u ^ 3) +
      (∑ z ∈ Sᶜ, biasSq S z * ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u ^ 3) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_add, Finset.sum_add_sum_compl S (fun u => projConfR K z u * cliqueCorrH K S z u ^ 3)]
  rw [hsplit_u, mul_add]
  -- Clique part `u ∈ S`.
  have hpartS :
      ((S.card : ℝ) / ((Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ))) *
        ∑ z ∈ Sᶜ, biasSq S z * ∑ u ∈ S, projConfR K z u * cliqueCorrH K S z u ^ 3 =
      (S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ) * moment S 3 +
      (1 / Real.sqrt (Fintype.card K : ℝ)) *
        ((-3 + 3 * (S.card : ℝ)⁻¹) * moment S 2 - (S.card : ℝ)⁻¹ ^ 2 * moment S 1) := by
    have hrew : ∀ z ∈ Sᶜ,
        biasSq S z * ∑ u ∈ S, projConfR K z u * cliqueCorrH K S z u ^ 3 =
          (S.card : ℝ) * biasSq S z ^ 3 + (-3 + 3 * (S.card : ℝ)⁻¹) * biasSq S z ^ 2 -
            (S.card : ℝ)⁻¹ ^ 2 * biasSq S z := fun z hz => by
      rw [sum_clique_projConf_mul_corr_cube hq hcl hS hz]
      ring
    rw [Finset.sum_congr rfl hrew]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, moment, pow_one]
    field_simp
    ring
  -- Exterior part `u ∈ Sᶜ`: symmetrize `(z, u)` and split `h² = overlap + n⁻¹`.
  have hsym : ∑ z ∈ Sᶜ, biasSq S z * ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u ^ 3 =
      ∑ t ∈ Sᶜ ×ˢ Sᶜ, projConfR K t.1 t.2 * cliqueCorrH K S t.1 t.2 ^ 3 *
        ((biasSq S t.1 + biasSq S t.2) / 2) := by
    have h1 : ∑ z ∈ Sᶜ, biasSq S z * ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u ^ 3 =
        ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u ^ 3 * biasSq S z :=
      Finset.sum_congr rfl fun z _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    have h2 : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u ^ 3 * biasSq S u =
        ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u ^ 3 * biasSq S z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
      rw [projConfR_symm hq z u]
      have hhsym : cliqueCorrH K S z u = cliqueCorrH K S u z := by
        unfold cliqueCorrH
        congr 1
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hhsym]
    rw [h1, Finset.sum_product]
    have havg : 2 * ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ,
        projConfR K z u * cliqueCorrH K S z u ^ 3 * ((biasSq S z + biasSq S u) / 2) =
        (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u ^ 3 * biasSq S z) +
        (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u ^ 3 * biasSq S u) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    linarith
  have hpartE :
      ((S.card : ℝ) / ((Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ))) *
        ∑ z ∈ Sᶜ, biasSq S z * ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u ^ 3 =
      cross S δ (cliqueCorrH K S) +
      (∑ t ∈ low ×ˢ low, overlap S t.1 t.2 *
        ((S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ) * projConfR K t.1 t.2 *
          cliqueCorrH K S t.1 t.2 * ((biasSq S t.1 + biasSq S t.2) / 2))) /
        (Fintype.card K : ℝ) +
      (1 / Real.sqrt (Fintype.card K : ℝ)) *
        ((S.card : ℝ)⁻¹ * moment S 1 - moment S 2) := by
    have hsplit_ov :
        ((S.card : ℝ) / ((Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ))) *
          ∑ t ∈ Sᶜ ×ˢ Sᶜ,
            projConfR K t.1 t.2 * cliqueCorrH K S t.1 t.2 ^ 3 *
              ((biasSq S t.1 + biasSq S t.2) / 2) =
        (∑ t ∈ Sᶜ ×ˢ Sᶜ, overlap S t.1 t.2 *
          ((S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ) * projConfR K t.1 t.2 *
            cliqueCorrH K S t.1 t.2 * ((biasSq S t.1 + biasSq S t.2) / 2))) /
          (Fintype.card K : ℝ) +
        (1 / ((Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ))) *
          ∑ t ∈ Sᶜ ×ˢ Sᶜ, projConfR K t.1 t.2 * cliqueCorrH K S t.1 t.2 *
            ((biasSq S t.1 + biasSq S t.2) / 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [overlap]
      field_simp
      ring
    have hsplit_om :
        (∑ t ∈ Sᶜ ×ˢ Sᶜ, overlap S t.1 t.2 *
          ((S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ) * projConfR K t.1 t.2 *
            cliqueCorrH K S t.1 t.2 * ((biasSq S t.1 + biasSq S t.2) / 2))) /
          (Fintype.card K : ℝ) =
        cross S δ (cliqueCorrH K S) +
        (∑ t ∈ low ×ˢ low, overlap S t.1 t.2 *
          ((S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ) * projConfR K t.1 t.2 *
            cliqueCorrH K S t.1 t.2 * ((biasSq S t.1 + biasSq S t.2) / 2))) /
          (Fintype.card K : ℝ) := by
      rw [cross, ← add_div]
      congr 1
      have hcr_eq : ∑ t ∈ omega S δ, overlap S t.1 t.2 *
            ((S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ) * projConfR K t.1 t.2 *
              cliqueCorrH K S t.1 t.2 * (biasSq S t.1 + biasSq S t.2) / 2) =
          ∑ t ∈ Sᶜ ×ˢ Sᶜ \ low ×ˢ low, overlap S t.1 t.2 *
            ((S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ) * projConfR K t.1 t.2 *
              cliqueCorrH K S t.1 t.2 * ((biasSq S t.1 + biasSq S t.2) / 2)) :=
        Finset.sum_congr rfl fun t _ => by ring
      rw [hcr_eq, Finset.sum_sdiff (low_prod_subset S δ)]
    have hcenter :
        (1 / ((Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ))) *
          ∑ t ∈ Sᶜ ×ˢ Sᶜ, projConfR K t.1 t.2 * cliqueCorrH K S t.1 t.2 *
            ((biasSq S t.1 + biasSq S t.2) / 2) =
        (1 / Real.sqrt (Fintype.card K : ℝ)) * ((S.card : ℝ)⁻¹ * moment S 1 - moment S 2) := by
      have hsym1 : ∑ t ∈ Sᶜ ×ˢ Sᶜ, projConfR K t.1 t.2 * cliqueCorrH K S t.1 t.2 *
            ((biasSq S t.1 + biasSq S t.2) / 2) =
          ∑ z ∈ Sᶜ, biasSq S z * ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u := by
        have hswap : ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u * biasSq S u =
            ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u * biasSq S z := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
          rw [projConfR_symm hq z u]
          have hhsym : cliqueCorrH K S z u = cliqueCorrH K S u z := by
            unfold cliqueCorrH
            congr 1
            exact Finset.sum_congr rfl fun a _ => mul_comm _ _
          rw [hhsym]
        rw [Finset.sum_product]
        have havg : 2 * ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ,
            projConfR K z u * cliqueCorrH K S z u * ((biasSq S z + biasSq S u) / 2) =
            (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u * biasSq S z) +
            (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u * biasSq S u) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by ring
        have hmul : ∑ z ∈ Sᶜ, biasSq S z * ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u =
            ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u * biasSq S z :=
          Finset.sum_congr rfl fun z _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ => by ring
        linarith
      have hrow : ∀ z ∈ Sᶜ,
          ∑ u ∈ Sᶜ, projConfR K z u * cliqueCorrH K S z u = 1 - (S.card : ℝ) * biasSq S z := by
        intro z hz
        have hz' : z ∉ S := Finset.mem_compl.mp hz
        have h0 := sum_projConf_mul_cliqueCorrH_eq_zero hq S hz'
        have h1 := sum_clique_projConf_mul_cliqueCorrH_eq hq hS hcl hz'
        have hsp := Finset.sum_add_sum_compl S (fun u => projConfR K z u * cliqueCorrH K S z u)
        rw [h0, h1] at hsp
        have hg : cliqueSignSum K S z = (S.card : ℝ) * cliqueBias K S z := by
          rw [cliqueBias, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]; rfl
        rw [hg] at hsp
        simp only [biasSq]
        have hsub : ((S.card : ℝ) * cliqueBias K S z) ^ 2 / (S.card : ℝ) =
            (S.card : ℝ) * cliqueBias K S z ^ 2 := by field_simp
        linarith
      rw [hsym1, Finset.sum_congr rfl fun z hz => by rw [hrow z hz]]
      have hexp : ∑ z ∈ Sᶜ, biasSq S z * (1 - (S.card : ℝ) * biasSq S z) =
          (∑ z ∈ Sᶜ, biasSq S z) - (S.card : ℝ) * ∑ z ∈ Sᶜ, biasSq S z ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [hexp]
      simp only [moment, pow_one]
      field_simp
    rw [hsym, hsplit_ov, hsplit_om, hcenter]
  rw [hpartS, hpartE]
  ring

/-- Cauchy–Schwarz bound on the low-bias square remainder in `four_mul_extCubicTerm_eq`:
its magnitude is at most `δ * √(centeredFourthTotal K S / q)`. -/
theorem abs_low_cross_le (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hS : S.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) :
    let low := Sᶜ.filter fun z => |cliqueBias K S z| ≤ δ
    |(∑ t ∈ low ×ˢ low, overlap S t.1 t.2 *
        ((S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ) * projConfR K t.1 t.2 *
          cliqueCorrH K S t.1 t.2 * ((biasSq S t.1 + biasSq S t.2) / 2))) /
        (Fintype.card K : ℝ)| ≤
      δ * Real.sqrt (centeredFourthTotal K S / (Fintype.card K : ℝ)) := by
  intro low
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hp : (0 : ℝ) < Fintype.card K := by positivity
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_pos.mpr hp
  have hsym :
      (∑ t ∈ low ×ˢ low, overlap S t.1 t.2 *
        ((S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ) * projConfR K t.1 t.2 *
          cliqueCorrH K S t.1 t.2 * ((biasSq S t.1 + biasSq S t.2) / 2))) /
        (Fintype.card K : ℝ) =
      ((S.card : ℝ) / ((Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ))) *
        ∑ t ∈ low ×ˢ low,
          overlap S t.1 t.2 * projConfR K t.1 t.2 * cliqueCorrH K S t.1 t.2 * biasSq S t.1 := by
    have hswap :
        ∑ z ∈ low, ∑ u ∈ low,
            overlap S z u * projConfR K z u * cliqueCorrH K S z u * biasSq S u =
        ∑ z ∈ low, ∑ u ∈ low,
            overlap S z u * projConfR K z u * cliqueCorrH K S z u * biasSq S z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
      have hhsym : cliqueCorrH K S z u = cliqueCorrH K S u z := by
        unfold cliqueCorrH; congr 1; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      simp only [overlap, projConfR_symm hq z u, hhsym]
    rw [Finset.sum_product, Finset.sum_product]
    have hsum2 :
        ∑ z ∈ low, ∑ u ∈ low, overlap S z u *
          ((S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ) * projConfR K z u *
            cliqueCorrH K S z u * ((biasSq S z + biasSq S u) / 2)) =
        ((S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ)) *
          ∑ z ∈ low, ∑ u ∈ low,
            overlap S z u * projConfR K z u * cliqueCorrH K S z u * biasSq S z := by
      have hhalf : 2 * ∑ z ∈ low, ∑ u ∈ low,
            overlap S z u * projConfR K z u * cliqueCorrH K S z u *
              ((biasSq S z + biasSq S u) / 2) =
          (∑ z ∈ low, ∑ u ∈ low,
            overlap S z u * projConfR K z u * cliqueCorrH K S z u * biasSq S z) +
          (∑ z ∈ low, ∑ u ∈ low,
            overlap S z u * projConfR K z u * cliqueCorrH K S z u * biasSq S u) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      have hfac : ∑ z ∈ low, ∑ u ∈ low, overlap S z u *
            ((S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ) * projConfR K z u *
              cliqueCorrH K S z u * ((biasSq S z + biasSq S u) / 2)) =
          ((S.card : ℝ) / Real.sqrt (Fintype.card K : ℝ)) *
            ∑ z ∈ low, ∑ u ∈ low,
              overlap S z u * projConfR K z u * cliqueCorrH K S z u *
                ((biasSq S z + biasSq S u) / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [hfac]
      congr 1
      linarith
    rw [hsum2]
    field_simp
  rw [hsym]
  have hcf_nn : 0 ≤ centeredFourthTotal K S := by
    rw [← sum_all_h_centered_sq_eq hq S]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (low ×ˢ low)
    (fun t => overlap S t.1 t.2)
    (fun t => projConfR K t.1 t.2 * cliqueCorrH K S t.1 t.2 * biasSq S t.1)
  have hA : ∑ t ∈ low ×ˢ low, overlap S t.1 t.2 ^ 2 ≤ centeredFourthTotal K S := by
    rw [← sum_all_h_centered_sq_eq hq S, Finset.sum_product]
    calc ∑ z ∈ low, ∑ u ∈ low, overlap S z u ^ 2
        ≤ ∑ z ∈ low, ∑ u : Option K, overlap S z u ^ 2 :=
          Finset.sum_le_sum fun z _ =>
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ ∑ z : Option K, ∑ u : Option K, overlap S z u ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : ∑ t ∈ low ×ˢ low,
      (projConfR K t.1 t.2 * cliqueCorrH K S t.1 t.2 * biasSq S t.1) ^ 2 ≤
      δ ^ 2 * (Fintype.card K : ℝ) ^ 2 / (S.card : ℝ) ^ 2 := by
    rw [Finset.sum_product]
    have hstep1 : ∑ z ∈ low, ∑ u ∈ low,
        (projConfR K z u * cliqueCorrH K S z u * biasSq S z) ^ 2 ≤
        ∑ z ∈ low, biasSq S z ^ 2 * ∑ u ∈ low, cliqueCorrH K S z u ^ 2 := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hC : projConfR K z u ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using
          pow_le_pow_left₀ (abs_nonneg _) (conf_abs_le hq z u) 2
      have hrew : (projConfR K z u * cliqueCorrH K S z u * biasSq S z) ^ 2 =
          projConfR K z u ^ 2 * (biasSq S z ^ 2 * cliqueCorrH K S z u ^ 2) := by ring
      rw [hrew]
      exact mul_le_of_le_one_left (by positivity) hC
    have hstep2 : ∑ z ∈ low, biasSq S z ^ 2 * ∑ u ∈ low, cliqueCorrH K S z u ^ 2 ≤
        ((Fintype.card K : ℝ) / (S.card : ℝ)) * ∑ z ∈ low, biasSq S z ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have hzS : z ∉ S := Finset.mem_compl.mp (Finset.mem_filter.mp hz).1
      have hrow : ∑ u ∈ low, cliqueCorrH K S z u ^ 2 ≤ (Fintype.card K : ℝ) / (S.card : ℝ) := by
        calc ∑ u ∈ low, cliqueCorrH K S z u ^ 2
            ≤ ∑ u ∈ Sᶜ, cliqueCorrH K S z u ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => sq_nonneg _
          _ ≤ (Fintype.card K : ℝ) / (S.card : ℝ) := sum_ext_corr_sq_le hq hS hzS
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hrow (sq_nonneg _)
    have hstep3 : ∑ z ∈ low, biasSq S z ^ 2 ≤ δ ^ 2 * ((Fintype.card K : ℝ) / (S.card : ℝ)) := by
      have h1 : ∑ z ∈ low, biasSq S z ^ 2 ≤ δ ^ 2 * ∑ z ∈ Sᶜ, biasSq S z := by
        calc ∑ z ∈ low, biasSq S z ^ 2
            ≤ ∑ z ∈ low, δ ^ 2 * biasSq S z := by
              refine Finset.sum_le_sum fun z hz => ?_
              have hfz : |cliqueBias K S z| ≤ δ := (Finset.mem_filter.mp hz).2
              have hdz : biasSq S z ≤ δ ^ 2 := by
                rw [biasSq, ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) hfz 2
              rw [sq]
              exact mul_le_mul_of_nonneg_right hdz (by unfold biasSq; positivity)
          _ = δ ^ 2 * ∑ z ∈ low, biasSq S z := (Finset.mul_sum ..).symm
          _ ≤ δ ^ 2 * ∑ z ∈ Sᶜ, biasSq S z :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => by unfold biasSq; positivity)
                (sq_nonneg _)
      have h2 : ∑ z ∈ Sᶜ, biasSq S z ≤ (Fintype.card K : ℝ) / (S.card : ℝ) := by
        have hm1 : moment S 1 ≤ 1 := by
          rw [moment_one hq hS hcl]
          nlinarith [sq_nonneg (cliqueCp S)]
        have heq : ∑ z ∈ Sᶜ, biasSq S z = (Fintype.card K : ℝ) / (S.card : ℝ) * moment S 1 := by
          simp only [moment, pow_one]; field_simp
        rw [heq]
        exact mul_le_of_le_one_right (by positivity) hm1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    refine (hstep1.trans hstep2).trans ?_
    calc ((Fintype.card K : ℝ) / (S.card : ℝ)) * ∑ z ∈ low, biasSq S z ^ 2
        ≤ ((Fintype.card K : ℝ) / (S.card : ℝ)) *
            (δ ^ 2 * ((Fintype.card K : ℝ) / (S.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep3 (by positivity)
      _ = δ ^ 2 * (Fintype.card K : ℝ) ^ 2 / (S.card : ℝ) ^ 2 := by ring
  have hsq_le :
      (((S.card : ℝ) / ((Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ))) *
        ∑ t ∈ low ×ˢ low,
          overlap S t.1 t.2 * projConfR K t.1 t.2 * cliqueCorrH K S t.1 t.2 * biasSq S t.1) ^ 2 ≤
      (δ * Real.sqrt (centeredFourthTotal K S / (Fintype.card K : ℝ))) ^ 2 := by
    have hsum_eq : ∑ t ∈ low ×ˢ low,
        overlap S t.1 t.2 * projConfR K t.1 t.2 * cliqueCorrH K S t.1 t.2 * biasSq S t.1 =
        ∑ t ∈ low ×ˢ low,
          overlap S t.1 t.2 * (projConfR K t.1 t.2 * cliqueCorrH K S t.1 t.2 * biasSq S t.1) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_eq, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hcf_nn hp.le)]
    have hprod : (∑ t ∈ low ×ˢ low,
        overlap S t.1 t.2 * (projConfR K t.1 t.2 * cliqueCorrH K S t.1 t.2 * biasSq S t.1)) ^ 2 ≤
        centeredFourthTotal K S * (δ ^ 2 * (Fintype.card K : ℝ) ^ 2 / (S.card : ℝ) ^ 2) :=
      hcs.trans (mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => sq_nonneg _) hcf_nn)
    calc ((S.card : ℝ) / ((Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ))) ^ 2 *
          (∑ t ∈ low ×ˢ low, overlap S t.1 t.2 *
            (projConfR K t.1 t.2 * cliqueCorrH K S t.1 t.2 * biasSq S t.1)) ^ 2
        ≤ ((S.card : ℝ) / ((Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ))) ^ 2 *
            (centeredFourthTotal K S * (δ ^ 2 * (Fintype.card K : ℝ) ^ 2 / (S.card : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ = δ ^ 2 * (centeredFourthTotal K S / (Fintype.card K : ℝ)) := by
          rw [div_pow, mul_pow, Real.sq_sqrt hp.le]
          field_simp
  rw [← Real.sqrt_sq (mul_nonneg hδ (Real.sqrt_nonneg _)), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq_le

/-- **Unconditional `W₀` limit (`exteriorMeanModel → tr.m 57`)**: for every strict trace bundle
`tr`, `exteriorMeanModel (tr.seq.S k)` converges to `tr.m 57`. -/
theorem exteriorMeanModel_tendsto {a : Replay} {H : ℝ}
    (tr : StrictConvergentPrimeCliqueTraces a H) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      exteriorMeanModel (tr.seq.S k)) atTop (𝓝 (tr.m 57)) := by
  have hc : 0 < (a.q.c : ℝ) := tr.c_pos
  have hc2 : (a.q.c : ℝ) ^ 2 ≠ 0 := by positivity
  have hx : Tendsto (fun k => ((tr.seq.S k).card : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tr.seq.card_real_tendsto
  have hinv_s : Tendsto (fun k => (Real.sqrt (tr.seq.p k : ℝ))⁻¹) atTop (𝓝 0) :=
    tr.seq.inv_sqrt_p_tendsto tr.hratio
  have hinv_p : Tendsto (fun k => (tr.seq.p k : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := hinv_s.pow 2
    rw [zero_pow two_ne_zero] at h
    refine h.congr fun k => ?_
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hr2 : Tendsto (fun k => ((tr.seq.S k).card : ℝ) ^ 2 / (tr.seq.p k : ℝ))
      atTop (𝓝 ((a.q.c : ℝ) ^ 2)) := by
    have h := tr.hratio.pow 2
    refine h.congr fun k => ?_
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hcp : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      cliqueCp (tr.seq.S k)) atTop (𝓝 (a.q.c : ℝ)) := by
    have h := tr.hratio.mul (hx.const_sub 1)
    rw [sub_zero, mul_one] at h
    refine h.congr fun k => ?_
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have hn : (0 : ℝ) < (tr.seq.S k).card := by
      exact_mod_cast (by have := tr.seq.card_ge_five k; omega : 0 < (tr.seq.S k).card)
    simp only [cliqueCp, ZMod.card]
    field_simp
  have hq0 : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      quartetMeanSq (tr.seq.S k)) atTop (𝓝 (tr.v 0)) := tendsto_pi_nhds.mp tr.raw_tendsto 0
  have hH1 : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      moment (tr.seq.S k) 1) atTop (𝓝 (1 - (a.q.c : ℝ) ^ 2)) := by
    have h := (hcp.pow 2).const_sub 1
    refine h.congr fun k => ?_
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have hq4 : Fintype.card (ZMod (tr.seq.p k)) % 4 = 1 := by
      simpa [ZMod.card] using tr.seq.mod_four k
    have hne : (tr.seq.S k).Nonempty := Finset.card_pos.mp (by have := tr.seq.card_ge_five k; omega)
    exact (moment_one hq4 hne (tr.seq.clique k)).symm
  have hH2 : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      moment (tr.seq.S k) 2) atTop (𝓝 (tr.v 1)) := tendsto_pi_nhds.mp tr.raw_tendsto 1
  have hH3 : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      moment (tr.seq.S k) 3) atTop (𝓝 (tr.v 2)) := tendsto_pi_nhds.mp tr.raw_tendsto 2
  have hcr : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      cross (tr.seq.S k) (canonCutoff (tr.seq.S k)) (cliqueCorrH (ZMod (tr.seq.p k)) (tr.seq.S k)))
      atTop (𝓝 (tr.v 7)) := tendsto_pi_nhds.mp tr.raw_tendsto 7
  have hBG : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      traceBG (tr.seq.S k)) atTop (𝓝 (tr.v 10)) := tendsto_pi_nhds.mp tr.raw_tendsto 10
  have hδ : Tendsto (fun k => canonCutoff (tr.seq.S k)) atTop (𝓝 0) :=
    (canonCutoff_props tr.seq.S (fun k => by have := tr.seq.card_ge_five k; omega) hx).2.1
  -- Convergence of `centeredFourthTotal / p` via `normalizedFourth`.
  have hcf : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      centeredFourthTotal (ZMod (tr.seq.p k)) (tr.seq.S k) / (tr.seq.p k : ℝ))
      atTop (𝓝 (tr.v 0 + 2 / (a.q.c : ℝ) ^ 2)) := by
    have h1 := (((hx.const_sub 1).mul ((hx.const_mul 2).const_sub 1)).mul
      ((hx.const_mul 3).const_sub 1)).mul hq0
    have h2 := ((((((hx.const_sub 1).const_mul 3).mul ((hinv_p.const_sub 1).pow 2)).add
      hx).sub_const 2).add ((hinv_p.const_add 1).pow 2)).div hr2 hc2
    have h3 := (((hx.const_mul 6).mul hinv_p).mul (hx.const_sub 1)).mul
      ((hx.const_mul 2).const_sub 1)
    have h := (h1.add h2).add h3
    norm_num at h
    refine h.congr fun k => ?_
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have hne : (tr.seq.S k).Nonempty := Finset.card_pos.mp (by have := tr.seq.card_ge_five k; omega)
    have heq := normalizedFourth_eq (K := ZMod (tr.seq.p k)) hne
    simpa [ZMod.card, normalizedFourth] using heq.symm
  -- Low-bias square error tends to `0`.
  have hlow_zero : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      let S := tr.seq.S k
      let low := Sᶜ.filter fun z => |cliqueBias (ZMod (tr.seq.p k)) S z| ≤ canonCutoff S
      (∑ t ∈ low ×ˢ low, overlap S t.1 t.2 *
        ((S.card : ℝ) / Real.sqrt (Fintype.card (ZMod (tr.seq.p k)) : ℝ) *
          projConfR (ZMod (tr.seq.p k)) t.1 t.2 *
          cliqueCorrH (ZMod (tr.seq.p k)) S t.1 t.2 *
          ((biasSq S t.1 + biasSq S t.2) / 2))) / (Fintype.card (ZMod (tr.seq.p k)) : ℝ))
      atTop (𝓝 0) := by
    have hbd : Tendsto (fun k =>
        have : Fact (tr.seq.p k).Prime := tr.seq.prime k
        canonCutoff (tr.seq.S k) *
          Real.sqrt (centeredFourthTotal (ZMod (tr.seq.p k)) (tr.seq.S k) / (tr.seq.p k : ℝ)))
        atTop (𝓝 0) := by
      simpa using hδ.mul hcf.sqrt
    refine squeeze_zero_norm (fun k => ?_) hbd
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have hq4 : Fintype.card (ZMod (tr.seq.p k)) % 4 = 1 := by
      simpa [ZMod.card] using tr.seq.mod_four k
    have hne : (tr.seq.S k).Nonempty := Finset.card_pos.mp (by have := tr.seq.card_ge_five k; omega)
    have hδ0 : 0 ≤ canonCutoff (tr.seq.S k) := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs]
    simpa only [ZMod.card] using
      abs_low_cross_le (K := ZMod (tr.seq.p k)) hq4 (tr.seq.clique k) hne hδ0
  -- Assemble all parts of `4 * exteriorMeanModel`.
  have hlinS : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      4 * extLinearTerm (tr.seq.S k) (tr.seq.S k)) atTop (𝓝 (3 * (a.q.c : ℝ) * tr.v 1)) := by
    have h := ((hcp.const_mul 3).mul (hx.const_sub 1)).mul
      (hH2.sub (((hcp.pow 2).const_sub 1).mul hx))
    simp only [sub_zero, mul_one, mul_zero] at h
    refine h.congr fun k => ?_
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have hq4 : Fintype.card (ZMod (tr.seq.p k)) % 4 = 1 := by
      simpa [ZMod.card] using tr.seq.mod_four k
    have hne : (tr.seq.S k).Nonempty := Finset.card_pos.mp (by have := tr.seq.card_ge_five k; omega)
    dsimp only
    rw [extLinearTerm_clique_eq hq4 (tr.seq.clique k) hne, extBiasMoment_eq_moment_two hne]
    ring
  have hlinE : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      4 * extLinearTerm (tr.seq.S k) (tr.seq.S k)ᶜ) atTop (𝓝 (3 * tr.v 10)) := by
    refine (hBG.const_mul 3).congr fun k => ?_
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have hne : (tr.seq.S k).Nonempty := Finset.card_pos.mp (by have := tr.seq.card_ge_five k; omega)
    exact (four_mul_extLinearTerm_compl_eq hne).symm
  have herr_cub : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      (1 / Real.sqrt (tr.seq.p k : ℝ)) *
        ((-4 + 3 * ((tr.seq.S k).card : ℝ)⁻¹) * moment (tr.seq.S k) 2 +
          (((tr.seq.S k).card : ℝ)⁻¹ - ((tr.seq.S k).card : ℝ)⁻¹ ^ 2) * moment (tr.seq.S k) 1))
      atTop (𝓝 0) := by
    have h1 := ((hx.const_mul 3).const_add (-4 : ℝ)).mul hH2
    have h2 := (hx.sub (hx.pow 2)).mul hH1
    have hinv' : Tendsto (fun k => 1 / Real.sqrt (tr.seq.p k : ℝ)) atTop (𝓝 0) :=
      hinv_s.congr fun _ => (one_div _).symm
    simpa using hinv'.mul (h1.add h2)
  have hcub : Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      4 * extCubicTerm (ZMod (tr.seq.p k)) (tr.seq.S k) (tr.seq.S k)ᶜ)
      atTop (𝓝 (tr.v 7 + (a.q.c : ℝ) * tr.v 2)) := by
    have h := ((hcr.add (tr.hratio.mul hH3)).add herr_cub).add hlow_zero
    simp only [add_zero] at h
    refine h.congr fun k => ?_
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have hq4 : Fintype.card (ZMod (tr.seq.p k)) % 4 = 1 := by
      simpa [ZMod.card] using tr.seq.mod_four k
    have hne : (tr.seq.S k).Nonempty := Finset.card_pos.mp (by have := tr.seq.card_ge_five k; omega)
    simpa only [ZMod.card] using
      (four_mul_extCubicTerm_eq hq4 (tr.seq.clique k) hne (canonCutoff (tr.seq.S k))).symm
  have h4 := ((hlinS.add hlinE).add hcub).div_const 4
  have hlim : (3 * (a.q.c : ℝ) * tr.v 1 + 3 * tr.v 10 + (tr.v 7 + (a.q.c : ℝ) * tr.v 2)) / 4 =
      tr.m 57 := by
    change _ = (tr.v 7 + 3 * ((a.q.c : ℝ) * tr.v 1 + tr.v 10) + (a.q.c : ℝ) * tr.v 2) / 4
    ring
  rw [hlim] at h4
  refine h4.congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  have hlin : extLinearTerm (tr.seq.S k) Finset.univ =
      extLinearTerm (tr.seq.S k) (tr.seq.S k) + extLinearTerm (tr.seq.S k) (tr.seq.S k)ᶜ := by
    simp only [extLinearTerm, ← mul_add, ← Finset.sum_add_distrib, Finset.sum_add_sum_compl]
  rw [exteriorMeanModel, hlin]
  ring

/-- **Unconditional exact exterior `W₀` limit**: for every strict trace bundle `tr`,
`∑ j : extIndex (tr.seq.S k), extWeight · extVal · extW0² → tr.m 57`. -/
theorem extW_tendsto {a : Replay} {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces a H) :
    Tendsto (fun k =>
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      ∑ j : extIndex (tr.seq.S k), extWeight (tr.seq.S k) j *
        (extVal j * (extW0 (tr.seq.S k) j) ^ 2)) atTop (𝓝 (tr.m 57)) := by
  refine (exteriorMeanModel_tendsto tr).congr fun k => ?_
  have : Fact (tr.seq.p k).Prime := tr.seq.prime k
  have hq4 : Fintype.card (ZMod (tr.seq.p k)) % 4 = 1 := by
    simpa [ZMod.card] using tr.seq.mod_four k
  exact (sum_extWeight_val_w0_sq_eq hq4 (tr.seq.S k)).symm

/-- **Unconditional `hW_liminf`**: immediate consequence of `extW_tendsto`. -/
theorem extW_liminf {a : Replay} {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces a H) :
    ∀ ε > 0, ∀ᶠ k in atTop,
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      tr.m 57 - ε ≤
        ∑ j : extIndex (tr.seq.S k), extWeight (tr.seq.S k) j *
          (extVal j * (extW0 (tr.seq.S k) j) ^ 2) := by
  intro ε hε
  filter_upwards [(tendsto_order.mp (extW_tendsto tr)).1 (tr.m 57 - ε) (by linarith)] with k hk
  exact hk.le

end ExteriorChart

/-! ## Section 4: Reduced finite-field clique chart interface and `Paley.main` reduction -/

section ReducedInterface

/-- **Concrete finite-field clique chart data over a strict trace bundle `tr`.**
All interior and deviation data `(I, α, t, y, z₁, z₂, L, γ, r, d)`, the exterior index, weight,
spectral value, and coordinate-0 vector `(J, β, s, w₀)`, and all of `t_weak`, `chart_tendsto`,
`hW_liminf`, `star_tendsto`, `pair_tendsto`, interior uniform bounds, and deviation/coordinate-0
`L²` bounds are discharged unconditionally from `tr.seq.S k`.
Only the four higher exterior coordinates `wHi`, their uniform `L²` bound `BEHi`, optional
second-root vectors and boxed residuals, and the asymptotic source inequality `upper_asymp`
remain. -/
structure CliqueFiniteFieldChartData (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (tr : StrictConvergentPrimeCliqueTraces a H) where
  wHi : ∀ k,
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    extIndex (tr.seq.S k) → Fin 4 → ℝ
  BEHi : ℝ
  BEHi_nonneg : 0 ≤ BEHi
  wHi_l2_bound : ∀ k,
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    ∑ j : extIndex (tr.seq.S k), extWeight (tr.seq.S k) j * sqNorm (wHi k j) ≤ BEHi
  ι : ℕ → Type
  [finRoot : ∀ k, Fintype (ι k)]
  x : ∀ k, ι k → Fin 5 → ℝ
  v : ∀ k, ι k → Fin 5 → ℝ
  res : ℕ → Fin 64 → ℝ
  l : ℕ → Fin 25 → ℝ
  upper_asymp : ∀ ε > 0, ∀ᶠ k in atTop,
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    let S := tr.seq.S k
    let c := (a.q.c : ℝ)
    let y := quadY (cliqueTripleVec S c)
    let z₁ := quadZ₁ (cliqueTripleVec S c)
    let z₂ := quadZ₂ (cliqueTripleVec S c)
    let d := quadD (cliqueTripleVec S c)
    let w := extVec S (wHi k)
    (∑ q : quartetIndex S, quartetWeight S q *
      mega9Energy p (quartetVal q) (mega9W p.c (quartetVal q) *ᵥ mega9Lift (y q))) +
    (∑ q : quartetIndex S, quartetWeight S q *
      mega9Energy p (quartetVal q) (mega9Wd p.c (quartetVal q) *ᵥ d q)) +
    (∑ j : extIndex S, extWeight S j *
      mega9Energy p (extVal j) (mega9WE *ᵥ w j)) ≤
    sourceCost a p (chartMoments tr.toConvergent (res k)) (l k)
      (∑ q : quartetIndex S, quartetWeight S q *
        mega9StarForm (uncharged p) (quartetVal q) (mega9Lift (z₁ q)))
      (∑ q : quartetIndex S, quartetWeight S q *
        mega9Pair p (quartetVal q) (z₁ q) (z₂ q))
      (∑ j : extIndex S, extWeight S j *
        (w j ⬝ᵥ mega9KE (uncharged p) (extVal j) *ᵥ w j))
      (∑ j : extIndex S, extWeight S j * (extVal j * (w j 0) ^ 2)) +
    (∑ i : ι k, (2 * (x k i ⬝ᵥ mega9ZV p *ᵥ v k i) -
      (x k i ⬝ᵥ p.xi *ᵥ x k i + 3 * (v k i ⬝ᵥ p.rho *ᵥ v k i)))) + ε
  short : ∀ k, ∀ i ∈ residualFinset, a.source.val i ≠ 0 → |res k i| ≤ 4
  long : ∀ k, ∀ j : Fin 25, a.long j ≠ 0 → |l k j| ≤ 4

namespace CliqueFiniteFieldChartData

attribute [instance] CliqueFiniteFieldChartData.finRoot

variable {a : Replay} {p : Mega9OuterParams} {H : ℝ}
  {tr : StrictConvergentPrimeCliqueTraces a H}

/-- Minimal zero-residual, empty-root constructor: supplies only the four higher exterior
coordinates `wHi`, their uniform `L²` bound `BEHi`, and `upper_asymp` at zero residuals. -/
def ofZeroResidual
    (wHi : ∀ k,
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      extIndex (tr.seq.S k) → Fin 4 → ℝ)
    (BEHi : ℝ) (BEHi_nonneg : 0 ≤ BEHi)
    (wHi_l2_bound : ∀ k,
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      ∑ j : extIndex (tr.seq.S k), extWeight (tr.seq.S k) j * sqNorm (wHi k j) ≤ BEHi)
    (upper_asymp : ∀ ε > 0, ∀ᶠ k in atTop,
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      let S := tr.seq.S k
      let c := (a.q.c : ℝ)
      let y := quadY (cliqueTripleVec S c)
      let z₁ := quadZ₁ (cliqueTripleVec S c)
      let z₂ := quadZ₂ (cliqueTripleVec S c)
      let d := quadD (cliqueTripleVec S c)
      let w := extVec S (wHi k)
      (∑ q : quartetIndex S, quartetWeight S q *
        mega9Energy p (quartetVal q) (mega9W p.c (quartetVal q) *ᵥ mega9Lift (y q))) +
      (∑ q : quartetIndex S, quartetWeight S q *
        mega9Energy p (quartetVal q) (mega9Wd p.c (quartetVal q) *ᵥ d q)) +
      (∑ j : extIndex S, extWeight S j *
        mega9Energy p (extVal j) (mega9WE *ᵥ w j)) ≤
      sourceCost a p (chartMoments tr.toConvergent 0) 0
        (∑ q : quartetIndex S, quartetWeight S q *
          mega9StarForm (uncharged p) (quartetVal q) (mega9Lift (z₁ q)))
        (∑ q : quartetIndex S, quartetWeight S q *
          mega9Pair p (quartetVal q) (z₁ q) (z₂ q))
        (∑ j : extIndex S, extWeight S j *
          (w j ⬝ᵥ mega9KE (uncharged p) (extVal j) *ᵥ w j))
        (∑ j : extIndex S, extWeight S j * (extVal j * (w j 0) ^ 2)) + ε) :
    CliqueFiniteFieldChartData a p H tr where
  wHi := wHi
  BEHi := BEHi
  BEHi_nonneg := BEHi_nonneg
  wHi_l2_bound := wHi_l2_bound
  ι := fun _ => PEmpty
  x := fun _ => PEmpty.elim
  v := fun _ => PEmpty.elim
  res := fun _ => 0
  l := fun _ => 0
  upper_asymp := fun ε hε => by
    filter_upwards [upper_asymp ε hε] with k hk
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hk
  short := fun _ => zero_short_boxes
  long := fun _ => zero_long_boxes

/-- Assemble a full `FiniteFieldChartSequence a p H tr` from `CliqueFiniteFieldChartData`,
discharging all interior, deviation, exterior-0, weak-limit, chart, `W₀`, `star`, and `pair`
obligations unconditionally from `tr.seq`. -/
def toFiniteFieldChartSequence (D : CliqueFiniteFieldChartData a p H tr) :
    FiniteFieldChartSequence a p H tr where
  I := fun k => quartetIndex (tr.seq.S k)
  J := fun k =>
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    extIndex (tr.seq.S k)
  L := fun k => quartetIndex (tr.seq.S k)
  ι := D.ι
  finI := fun k => inferInstance
  finJ := fun k => by
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    exact inferInstance
  finL := fun k => inferInstance
  finRoot := D.finRoot
  α := fun k => quartetWeight (tr.seq.S k)
  t := fun k =>
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    quartetVal
  y := fun k =>
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    quadY (cliqueTripleVec (tr.seq.S k) (a.q.c : ℝ))
  z₁ := fun k =>
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    quadZ₁ (cliqueTripleVec (tr.seq.S k) (a.q.c : ℝ))
  z₂ := fun k =>
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    quadZ₂ (cliqueTripleVec (tr.seq.S k) (a.q.c : ℝ))
  β := fun k =>
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    extWeight (tr.seq.S k)
  s := fun k =>
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    extVal
  w := fun k =>
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    extVec (tr.seq.S k) (D.wHi k)
  γ := fun k => quartetWeight (tr.seq.S k)
  r := fun k =>
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    quartetVal
  d := fun k =>
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    quadD (cliqueTripleVec (tr.seq.S k) (a.q.c : ℝ))
  x := D.x
  v := D.v
  res := D.res
  l := D.l
  M := cliqueM (a.q.c : ℝ)
  BE := 1 + D.BEHi
  BD := 12 * cliqueM (a.q.c : ℝ) ^ 2
  α_nonneg := fun k q => quartetWeight_nonneg (tr.seq.S k) q
  α_sum := fun k => quartetWeight_sum (by have := tr.seq.card_ge_five k; omega)
  t_mem := fun k q => by
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    exact quartetVal_mem_Icc (tr.seq.mod_four k) q
  M_nonneg := cliqueM_nonneg (a.q.c : ℝ)
  y_bound := fun k q i => by
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    exact quadY_bound (tr.seq.mod_four k) (by have := tr.seq.card_ge_five k; omega) _ q i
  z₁_bound := fun k q i => by
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    exact quadZ₁_bound (tr.seq.mod_four k) (by have := tr.seq.card_ge_five k; omega) _ q i
  z₂_bound := fun k q i => by
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    exact quadZ₂_bound (tr.seq.mod_four k) (by have := tr.seq.card_ge_five k; omega) _ q i
  β_nonneg := fun k j => by
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    exact extWeight_nonneg (tr.seq.S k) j
  s_mem := fun k j => by
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    exact extVal_mem_Icc (tr.seq.mod_four k) j
  BE_nonneg := by linarith [D.BEHi_nonneg]
  w_l2_bound := fun k => by
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    have hq4 : Fintype.card (ZMod (tr.seq.p k)) % 4 = 1 := by
      simpa [ZMod.card] using tr.seq.mod_four k
    have hne : (tr.seq.S k).Nonempty := Finset.card_pos.mp (by have := tr.seq.card_ge_five k; omega)
    linarith [sum_extWeight_extVec_sqNorm_le hq4 (tr.seq.clique k) hne (D.wHi k),
      D.wHi_l2_bound k]
  γ_nonneg := fun k q => quartetWeight_nonneg (tr.seq.S k) q
  r_mem := fun k q => by
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    exact quartetVal_mem_Icc (tr.seq.mod_four k) q
  BD_nonneg := by positivity
  d_l2_bound := fun k => by
    have : Fact (tr.seq.p k).Prime := tr.seq.prime k
    exact sum_quartet_quadD_sqNorm_le (tr.seq.mod_four k)
      (by have := tr.seq.card_ge_five k; omega) _
  t_weak := quartetVal_weak_tendsto tr
  chart_tendsto := cliqueChart_tendsto tr
  hW_liminf := extW_liminf tr
  star_tendsto := by
    have hzero : ∀ k,
        (have : Fact (tr.seq.p k).Prime := tr.seq.prime k
         (∑ q : quartetIndex (tr.seq.S k), quartetWeight (tr.seq.S k) q *
            mega9StarForm p (quartetVal q)
              (mega9Lift (quadY (cliqueTripleVec (tr.seq.S k) (a.q.c : ℝ)) q))) +
         (∑ q : quartetIndex (tr.seq.S k), quartetWeight (tr.seq.S k) q *
            mega9StarForm p (quartetVal q)
              (mega9Iota *ᵥ quadD (cliqueTripleVec (tr.seq.S k) (a.q.c : ℝ)) q)) -
         (∑ q : quartetIndex (tr.seq.S k), quartetWeight (tr.seq.S k) q *
            mega9StarForm p (quartetVal q)
              (mega9Lift (quadZ₁ (cliqueTripleVec (tr.seq.S k) (a.q.c : ℝ)) q)))) = 0 := by
      intro k
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      exact sub_eq_zero.mpr (sum_quartet_star_eq p (tr.seq.S k) (cliqueTripleVec_symm _ _))
    exact tendsto_const_nhds.congr fun k => (hzero k).symm
  pair_tendsto := by
    have hzero : ∀ k,
        (have : Fact (tr.seq.p k).Prime := tr.seq.prime k
         3 * (∑ q : quartetIndex (tr.seq.S k), quartetWeight (tr.seq.S k) q *
            mega9Pair p (quartetVal q)
              (quadY (cliqueTripleVec (tr.seq.S k) (a.q.c : ℝ)) q)
              (quadY (cliqueTripleVec (tr.seq.S k) (a.q.c : ℝ)) q)) -
         (∑ q : quartetIndex (tr.seq.S k), quartetWeight (tr.seq.S k) q *
            mega9Pair p (quartetVal q)
              (quadD (cliqueTripleVec (tr.seq.S k) (a.q.c : ℝ)) q)
              (quadD (cliqueTripleVec (tr.seq.S k) (a.q.c : ℝ)) q)) -
         3 * (∑ q : quartetIndex (tr.seq.S k), quartetWeight (tr.seq.S k) q *
            mega9Pair p (quartetVal q)
              (quadZ₁ (cliqueTripleVec (tr.seq.S k) (a.q.c : ℝ)) q)
              (quadZ₂ (cliqueTripleVec (tr.seq.S k) (a.q.c : ℝ)) q))) = 0 := by
      intro k
      have : Fact (tr.seq.p k).Prime := tr.seq.prime k
      exact sub_eq_zero.mpr (sum_quartet_pair_eq p (tr.seq.S k) (cliqueTripleVec_symm _ _))
    exact tendsto_const_nhds.congr fun k => (hzero k).symm
  upper_asymp := D.upper_asymp
  short := D.short
  long := D.long

end CliqueFiniteFieldChartData

/-- **Reduced finite-field clique chart input for `0.59395`.** On each of the three intervals,
every strict trace bundle carries a `CliqueFiniteFieldChartData`. -/
structure FinalCliqueChartDataInput : Prop where
  low : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.low H),
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (CliqueFiniteFieldChartData FinalAssembly.low finalLow H tr)
  mid : ∀ {H : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.mid H),
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty (CliqueFiniteFieldChartData FinalAssembly.mid finalMid H tr)
  high : ∀ {Hr : ℝ} (tr : StrictConvergentPrimeCliqueTraces FinalAssembly.high Hr),
    6 / 1000 ≤ Hr →
    Nonempty (CliqueFiniteFieldChartData FinalAssembly.high finalHigh Hr tr)

/-- `FinalCliqueChartDataInput` implies `FinalFiniteFieldChartInput`. -/
theorem FinalCliqueChartDataInput.toFiniteFieldChartInput
    (h : FinalCliqueChartDataInput) : FinalFiniteFieldChartInput where
  low tr hH := (h.low tr hH).map CliqueFiniteFieldChartData.toFiniteFieldChartSequence
  mid tr hH := (h.mid tr hH).map CliqueFiniteFieldChartData.toFiniteFieldChartSequence
  high tr hH := (h.high tr hH).map CliqueFiniteFieldChartData.toFiniteFieldChartSequence

/-- `paleyCliqueConst < 0.59395` from `FinalCliqueChartDataInput`. -/
theorem cliqueBound_c59395_of_cliqueChartData (h : FinalCliqueChartDataInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_finiteFieldChartSequence h.toFiniteFieldChartInput

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from
`FinalCliqueChartDataInput`. -/
theorem main_of_cliqueChartData (h : FinalCliqueChartDataInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_finiteFieldChartSequence h.toFiniteFieldChartInput

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from `FinalCliqueChartDataInput`. -/
theorem table1_cascade_of_cliqueChartData (h : FinalCliqueChartDataInput) :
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
  table1_cascade_of_finiteFieldChartSequence h.toFiniteFieldChartInput

/-- Row 12 (`5 / 8`) from `FinalCliqueChartDataInput`. -/
theorem row12_of_cliqueChartData (h : FinalCliqueChartDataInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_finiteFieldChartSequence h.toFiniteFieldChartInput

end ReducedInterface

end Paley.Higher.FinalCliqueFiniteFieldChartConstruction

end
