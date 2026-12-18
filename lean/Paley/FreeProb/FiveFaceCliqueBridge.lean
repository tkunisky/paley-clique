/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.SignChartAndCliqueFaces
public import Paley.FreeProb.CliqueStateExtraction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

/-!
# Five-face clique bridge from finite fields to Rows 9 and 11

This module connects the exact finite-field five-face clique-frame identities of
`Paley.FreeProb.SignChartAndCliqueFaces` directly to the weak-* clique-state extraction and
Row 9 (`0.65785`) / Row 11 (`0.63299`) contradictions in `Paley.FreeProb.CliqueStateExtraction`,
`Paley.Tree.CliqueStateFaces`, and `Paley.Tree.Rows9And11Unconditional` (conditional on the
weak-limit, density, and frame-matching hypotheses, using the unconditional Fejér–Riesz
inner-moment bounds proved in `Rows9And11Unconditional`).

* `FiniteFaces`: finite-`q` permutation invariance (`fiveFaceMeasure_perm_invariant`),
 coordinate marginals (`fiveFaceMeasure_marginal_eq_oneFaceMeasure`), Hasse support on `[-2, 2]`
 over prime fields `ZMod p` (`oneFaceMeasure_ae_mem_Icc`, `fiveFaceMeasure_ae_mem_Icc`),
 finite-`n` pair covariance lower bound (`fiveFaceMeasure_pair_covariance_lower`),
 and the fourth-moment lower bound on the empirical first moment
 (`integral_oneFaceMeasure_id_eq_fourth_moment`, `integral_oneFaceMeasure_id_ge`).
* `WeakLimitFaces`: weak-limit preservation along a sequence of admissible prime fields and
 projective cliques (`PrimeCliqueSeq`), proving Hasse support preservation,
 `Tree.ExchangeableFaces` (`limit_exchangeableFaces`), pair positivity (`limit_pair_nonneg`),
 and `Tree.CliqueFaceLaw` from the fourth-moment lower bound (`limit_cliqueFaceLaw_fourthMoment`).
* `Row9And11Bridge`: finite-`q` `opB0` vs `localX^2 - (1/4) • 1` perturbation bounds,
 asymptotic clique-frame trace limits, transfer of `CliqueFrameMatching` into
 `MatrixFrames.FaceLimits`, and end-to-end Row 9 (`0.65785`) and Row 11 (`0.63299`)
 contradictions.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.FiveFaceCliqueBridge

open MeasureTheory Filter Topology TopologicalSpace Set
open Paley.FreeProb Paley.Tree
open scoped Matrix Matrix.Norms.L2Operator ENNReal

/-! ## Finite-field exchangeability, marginals, support, and pair positivity -/

section FiniteFaces

private lemma exists_perm_two {i j : Fin 5} (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin 5), π 0 = i ∧ π 1 = j := by
  let k : Fin 5 := (Equiv.swap (0 : Fin 5) i).symm j
  have hk0 : k ≠ 0 := by
    intro h
    apply hij
    have := congrArg (Equiv.swap (0 : Fin 5) i) h.symm
    simpa [k] using this
  refine ⟨Equiv.swap (0 : Fin 5) i * Equiv.swap 1 k, ?_, ?_⟩
  · simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) hk0.symm]
  · simp [k]

private lemma exists_perm_three {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ π : Equiv.Perm (Fin 5), π 0 = i ∧ π 1 = j ∧ π 2 = k := by
  obtain ⟨π₂, h0, h1⟩ := exists_perm_two hij
  let r : Fin 5 := π₂.symm k
  have hr0 : r ≠ 0 := by
    intro h
    apply hik
    have := congrArg π₂ h.symm
    simpa [r, h0] using this
  have hr1 : r ≠ 1 := by
    intro h
    apply hjk
    have := congrArg π₂ h.symm
    simpa [r, h1] using this
  refine ⟨π₂ * Equiv.swap 2 r, ?_, ?_, ?_⟩
  · simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 2) hr0.symm, h0]
  · simp [Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 5) ≠ 2) hr1.symm, h1]
  · simp [r]

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Every coordinate permutation of `Fin 5` preserves `fiveFaceMeasure K S`. -/
theorem fiveFaceMeasure_perm_invariant (S : Finset (Option K)) (π : Equiv.Perm (Fin 5)) :
    (fiveFaceMeasure K S).map (fun v => v ∘ π) = fiveFaceMeasure K S :=
  fiveFaceMeasure_perm K S π

/-- Pushing `fiveFaceMeasure K S` forward along any coordinate `i : Fin 5` yields
`oneFaceMeasure K S`. -/
theorem fiveFaceMeasure_marginal_eq_oneFaceMeasure (S : Finset (Option K)) (i : Fin 5) :
    (fiveFaceMeasure K S).map (fun v => v i) = oneFaceMeasure K S :=
  fiveFaceMeasure_marginal K S i

/-- Coordinate-permutation invariance of integrals against `fiveFaceMeasure K S`. -/
theorem integral_fiveFaceMeasure_perm (S : Finset (Option K)) (π : Equiv.Perm (Fin 5))
    (φ : (Fin 5 → ℝ) → ℝ) :
    ∫ v, φ (v ∘ π) ∂fiveFaceMeasure K S = ∫ v, φ v ∂fiveFaceMeasure K S := by
  rw [integral_fiveFaceMeasure, integral_fiveFaceMeasure, fiveFaceAvg_perm]

/-- Every single-coordinate expectation under `fiveFaceMeasure K S` agrees with
`oneFaceMeasure K S`. -/
theorem integral_fiveFaceMeasure_coord (S : Finset (Option K)) (a : ℝ → ℝ) (i : Fin 5) :
    ∫ v, a (v i) ∂fiveFaceMeasure K S = ∫ x, a x ∂oneFaceMeasure K S := by
  rw [integral_fiveFaceMeasure, integral_oneFaceMeasure]
  simpa [Equiv.swap_apply_left] using
    fiveFaceAvg_perm K S (Equiv.swap (0 : Fin 5) i) (fun v => a (v 0))

/-- Two-coordinate exchangeability of `fiveFaceMeasure K S` for every pair of distinct faces. -/
theorem integral_fiveFaceMeasure_pair (S : Finset (Option K)) (a b : ℝ → ℝ)
    {i j : Fin 5} (hij : i ≠ j) :
    ∫ v, a (v i) * b (v j) ∂fiveFaceMeasure K S =
      ∫ v, a (v 0) * b (v 1) ∂fiveFaceMeasure K S := by
  obtain ⟨π, h0, h1⟩ := exists_perm_two hij
  simpa only [Function.comp_apply, h0, h1] using
    integral_fiveFaceMeasure_perm S π (fun v => a (v 0) * b (v 1))

/-- Three-coordinate exchangeability of `fiveFaceMeasure K S` in the form used by
`Tree.ExchangeableFaces.triple`. -/
theorem integral_fiveFaceMeasure_triple (S : Finset (Option K)) (f : ℝ → ℝ)
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∫ v, v i * f (v j) * f (v k) ∂fiveFaceMeasure K S =
      ∫ v, f (v 0) * f (v 1) * v 2 ∂fiveFaceMeasure K S := by
  obtain ⟨π, h0, h1, h2⟩ := exists_perm_three hjk hij.symm hik.symm
  have h := integral_fiveFaceMeasure_perm S π (fun v => f (v 0) * f (v 1) * v 2)
  simp only [Function.comp_apply, h0, h1, h2] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

/-- `fiveFaceMeasure K S` packaged as a `ProbabilityMeasure` whenever `5 ≤ S.card`. -/
def fiveFaceProbMeasure (S : Finset (Option K)) (hn : 5 ≤ S.card) :
    ProbabilityMeasure (Fin 5 → ℝ) :=
  ⟨fiveFaceMeasure K S, fiveFaceMeasure_probability K S hn⟩

/-- `oneFaceMeasure K S` packaged as a `ProbabilityMeasure` whenever `5 ≤ S.card`. -/
def oneFaceProbMeasure (S : Finset (Option K)) (hn : 5 ≤ S.card) :
    ProbabilityMeasure ℝ :=
  ⟨oneFaceMeasure K S, oneFaceMeasure_probability K S hn⟩

/-- Lifting a clique of the affine Paley graph `paleyGraph K hq` by `none` produces a projective
clique on which `projConfR K` is identically `1` off the diagonal. -/
theorem projConfR_eq_one_on_paleyClique (hq : Fintype.card K % 4 = 1) {A : Finset K}
    (hA : (paleyGraph K hq).IsClique (A : Set K)) :
    ∀ x ∈ insert (none : Option K) (A.image some),
      ∀ y ∈ insert (none : Option K) (A.image some),
        x ≠ y → Spectral.projConfR K x y = 1 := by
  intro x hx y hy hxy
  rw [Spectral.projConfR_eq hq, Basic.projConferenceMatrix_on_clique hq hA hx hy,
    ite_eq_right hxy]
  norm_num

/-- Hasse support of `oneFaceMeasure (ZMod p) S` on `[-2, 2]` for prime `p ≡ 1 (mod 4)`. -/
theorem oneFaceMeasure_ae_mem_Icc {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR (ZMod p) x y = 1) :
    ∀ᵐ x ∂oneFaceMeasure (ZMod p) S, x ∈ Icc (-2 : ℝ) 2 :=
  oneFaceMeasure_support (by simpa [ZMod.card] using (Fact.out : p.Prime))
    (by simpa [ZMod.card] using hp4) hS

/-- Hasse support of `fiveFaceMeasure (ZMod p) S` on `[-2, 2]^5` for prime `p ≡ 1 (mod 4)`. -/
theorem fiveFaceMeasure_ae_mem_Icc {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR (ZMod p) x y = 1) :
    ∀ᵐ v ∂fiveFaceMeasure (ZMod p) S, ∀ i, v i ∈ Icc (-2 : ℝ) 2 :=
  fiveFaceMeasure_support (by simpa [ZMod.card] using (Fact.out : p.Prime))
    (by simpa [ZMod.card] using hp4) hS

/-- Exact finite-`n` pair covariance lower bound for `fiveFaceMeasure K S`, displaying the
`-1 / (n - 4)` without-replacement diagonal correction explicitly. -/
theorem fiveFaceMeasure_pair_covariance_lower (S : Finset (Option K)) (hn : 5 ≤ S.card)
    (f : ℝ → ℝ) :
    -(1 / ((S.card : ℝ) - 4) * ∫ x, f x ^ 2 ∂oneFaceMeasure K S) ≤
      ∫ v, f (v 0) * f (v 1) ∂fiveFaceMeasure K S := by
  linarith only [fiveFaceMeasure_pair_nonneg S hn f]

/-- Exact fourth-moment expression for the first moment of `oneFaceMeasure K S`. -/
theorem integral_oneFaceMeasure_id_eq_fourth_moment (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (hn : 5 ≤ S.card) :
    let g := fun z => ∑ x ∈ S, Spectral.projConfR K z x
    ∫ x, x ∂oneFaceMeasure K S =
      ((S.card : ℝ) * ((S.card - 1).descFactorial 4 : ℝ) +
        ∑ z ∈ Finset.univ \ S, (g z ^ 4 - (6 * (S.card : ℝ) - 8) * g z ^ 2 +
          3 * (S.card : ℝ) * ((S.card : ℝ) - 2))) /
        (Real.sqrt (Fintype.card K : ℝ) * (Quartet.orderedQuadruples S).card) := by
  rw [integral_oneFaceMeasure]
  exact fiveFaceAvg_fourth_moment hq hS hn

/-- Finite-`q` fourth-moment lower bound on the first moment of `oneFaceMeasure K S`. -/
theorem integral_oneFaceMeasure_id_ge (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (hn : 5 ≤ S.card) :
    ((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ) -
      (6 * (S.card : ℝ) - 8) * Real.sqrt (Fintype.card K : ℝ) /
        (((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) * ((S.card : ℝ) - 3)) ≤
      ∫ x, x ∂oneFaceMeasure K S := by
  rw [integral_oneFaceMeasure, fiveFaceAvg_mean hq hS hn]
  exact Quartet.clique_mean_quartetV_ge hq S hS hn

/-- Thinning a sequence of large projective cliques of asymptotic density at least `c > 0`
to subcliques whose normalized sizes `|S'_k| / √(p_k)` converge exactly to `c`. -/
theorem exists_subclique_ratio_tendsto {p : ℕ → ℕ}
    (hp_top : Tendsto p atTop atTop) {c : ℝ} (hc : 0 < c)
    {S : ∀ k, Finset (Option (ZMod (p k)))}
    (hcard : ∀ᶠ k in atTop, c * Real.sqrt (p k : ℝ) ≤ ((S k).card : ℝ)) :
    ∃ (N : ℕ) (S' : ∀ k, Finset (Option (ZMod (p (k + N))))),
      (∀ k, S' k ⊆ S (k + N)) ∧
      (∀ k, 5 ≤ (S' k).card) ∧
      Tendsto (fun k => (S' k).card) atTop atTop ∧
      Tendsto (fun k => ((S' k).card : ℝ) / Real.sqrt (p (k + N) : ℝ)) atTop (𝓝 c) := by
  have hsqrt : Tendsto (fun k => Real.sqrt (p k : ℝ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ?_
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (hp_top.eventually (eventually_ge_atTop ⌈max b 0 ^ 2⌉₊))
    refine ⟨M, fun k hk => ?_⟩
    have hsq : max b 0 ^ 2 ≤ (p k : ℝ) :=
      (Nat.le_ceil (max b 0 ^ 2)).trans (by exact_mod_cast hM k hk)
    exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hsq)
  have hc_sqrt : Tendsto (fun k => c * Real.sqrt (p k : ℝ)) atTop atTop :=
    hsqrt.const_mul_atTop hc
  have h5 : ∀ᶠ k in atTop, (5 : ℝ) ≤ c * Real.sqrt (p k : ℝ) :=
    hc_sqrt.eventually (eventually_ge_atTop 5)
  have hp1 : ∀ᶠ k in atTop, 1 ≤ p k := hp_top.eventually (eventually_ge_atTop 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcard.and (h5.and hp1))
  have hex : ∀ k : ℕ, ∃ T : Finset (Option (ZMod (p (k + N)))),
      T ⊆ S (k + N) ∧ T.card = ⌊c * Real.sqrt (p (k + N) : ℝ)⌋₊ := by
    intro k
    obtain ⟨hck, _, _⟩ := hN (k + N) (Nat.le_add_left N k)
    have hle : ⌊c * Real.sqrt (p (k + N) : ℝ)⌋₊ ≤ (S (k + N)).card := by
      have : (⌊c * Real.sqrt (p (k + N) : ℝ)⌋₊ : ℝ) ≤ ((S (k + N)).card : ℝ) :=
        (Nat.floor_le (by positivity)).trans hck
      exact_mod_cast this
    exact Finset.exists_subset_card_eq hle
  choose S' hS'_sub hS'_card using hex
  have hshift : Tendsto (fun k : ℕ => k + N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩
  refine ⟨N, S', hS'_sub, fun k => ?_, ?_, ?_⟩
  · rw [hS'_card k]
    have h5k := (hN (k + N) (Nat.le_add_left N k)).2.1
    exact Nat.le_floor (by exact_mod_cast h5k)
  · simp_rw [hS'_card]
    exact tendsto_nat_floor_atTop.comp (hc_sqrt.comp hshift)
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (hsqrt.comp hshift))
    have hp_pos : (0 : ℝ) < (p (k + N) : ℝ) := by
      exact_mod_cast (show 0 < p (k + N) by
        have := (hN (k + N) (Nat.le_add_left N k)).2.2; omega)
    have hs_pos : 0 < Real.sqrt (p (k + N) : ℝ) := Real.sqrt_pos.mpr hp_pos
    dsimp only [Function.comp_apply]
    rw [hS'_card k, Real.norm_eq_abs, abs_le]
    have hlo := Nat.sub_one_lt_floor (c * Real.sqrt (p (k + N) : ℝ))
    have hhi := Nat.floor_le (by positivity : 0 ≤ c * Real.sqrt (p (k + N) : ℝ))
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hs_pos, add_mul, neg_mul, one_div,
        inv_mul_cancel₀ hs_pos.ne']
      linarith
    · have hle : (⌊c * Real.sqrt (p (k + N) : ℝ)⌋₊ : ℝ) / Real.sqrt (p (k + N) : ℝ) ≤ c :=
        (div_le_iff₀ hs_pos).mpr hhi
      have hpos : 0 ≤ 1 / Real.sqrt (p (k + N) : ℝ) := by positivity
      linarith

end FiniteFaces

/-! ## Weak-limit preservation of symmetry, support, pair positivity, and `CliqueFaceLaw` -/

section WeakLimitFaces

/-- Clamping `ℝ` onto `[-2, 2]`. -/
def clamp2 (x : ℝ) : ℝ := max (-2) (min 2 x)

theorem clamp2_continuous : Continuous clamp2 :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clamp2_mem_Icc (x : ℝ) : clamp2 x ∈ Icc (-2 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp2_eq_self {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) : clamp2 x = x := by
  simp only [clamp2, min_eq_right hx.2, max_eq_right hx.1]

/-- The compact cube `[-2, 2]^5` inside `Fin 5 → ℝ`. -/
def cube2 : Set (Fin 5 → ℝ) := Set.univ.pi fun _ : Fin 5 => Icc (-2 : ℝ) 2

theorem isCompact_cube2 : IsCompact cube2 :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- Coordinatewise clamping `(Fin 5 → ℝ) → [-2, 2]^5`. -/
def clamp5 (v : Fin 5 → ℝ) : Fin 5 → ℝ := fun i => clamp2 (v i)

theorem clamp5_continuous : Continuous clamp5 :=
  continuous_pi fun i => clamp2_continuous.comp (continuous_apply i)

theorem clamp5_mem_cube2 (v : Fin 5 → ℝ) : clamp5 v ∈ cube2 :=
  fun i _ => clamp2_mem_Icc (v i)

theorem clamp5_eq_self {v : Fin 5 → ℝ} (hv : ∀ i, v i ∈ Icc (-2 : ℝ) 2) : clamp5 v = v := by
  funext i
  exact clamp2_eq_self (hv i)

/-- Extend any function continuous on `[-2, 2]` to a bounded continuous function on `ℝ`
by clamping onto `[-2, 2]`. -/
def extendOnIcc2 (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => a (clamp2 x))
    (ha.comp_continuous clamp2_continuous clamp2_mem_Icc)
    (isCompact_Icc.exists_bound_of_continuousOn ha).choose
    (fun x =>
      (isCompact_Icc.exists_bound_of_continuousOn ha).choose_spec
        (clamp2 x) (clamp2_mem_Icc x))

theorem extendOnIcc2_apply (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) (x : ℝ) :
    extendOnIcc2 a ha x = a (clamp2 x) := rfl

theorem integral_extendOnIcc2_eq {μ : Measure ℝ} (hs : ∀ᵐ x ∂μ, x ∈ Icc (-2 : ℝ) 2)
    (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    ∫ x, extendOnIcc2 a ha x ∂μ = ∫ x, a x ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [hs] with x hx
  rw [extendOnIcc2_apply, clamp2_eq_self hx]

/-- Extend any function continuous on `[-2, 2]^5` to a bounded continuous function on `Fin 5 → ℝ`
by coordinatewise clamping. -/
def extendOnCube2 (φ : (Fin 5 → ℝ) → ℝ) (hφ : ContinuousOn φ cube2) :
    BoundedContinuousFunction (Fin 5 → ℝ) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v => φ (clamp5 v))
    (hφ.comp_continuous clamp5_continuous clamp5_mem_cube2)
    (isCompact_cube2.exists_bound_of_continuousOn hφ).choose
    (fun v =>
      (isCompact_cube2.exists_bound_of_continuousOn hφ).choose_spec
        (clamp5 v) (clamp5_mem_cube2 v))

theorem extendOnCube2_apply (φ : (Fin 5 → ℝ) → ℝ) (hφ : ContinuousOn φ cube2) (v : Fin 5 → ℝ) :
    extendOnCube2 φ hφ v = φ (clamp5 v) := rfl

theorem integral_extendOnCube2_eq {ν : Measure (Fin 5 → ℝ)}
    (hs : ∀ᵐ v ∂ν, ∀ i, v i ∈ Icc (-2 : ℝ) 2)
    (φ : (Fin 5 → ℝ) → ℝ) (hφ : ContinuousOn φ cube2) :
    ∫ v, extendOnCube2 φ hφ v ∂ν = ∫ v, φ v ∂ν := by
  refine integral_congr_ae ?_
  filter_upwards [hs] with v hv
  rw [extendOnCube2_apply, clamp5_eq_self hv]

/-- Pull back a bounded continuous function on `ℝ` along coordinate `i : Fin 5`. -/
def coordBCF (i : Fin 5) (a : BoundedContinuousFunction ℝ ℝ) :
    BoundedContinuousFunction (Fin 5 → ℝ) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v => a (v i))
    (a.continuous.comp (continuous_apply i))
    ‖a‖
    (fun v => a.norm_coe_le_norm (v i))

theorem coordBCF_apply (i : Fin 5) (a : BoundedContinuousFunction ℝ ℝ) (v : Fin 5 → ℝ) :
    coordBCF i a v = a (v i) := rfl

/-- Bounded continuous distance-to-`[-2, 2]` indicator taking values in `[0, 1]`. -/
def distIcc2 (x : ℝ) : ℝ := min 1 (max 0 (|x| - 2))

theorem distIcc2_nonneg (x : ℝ) : 0 ≤ distIcc2 x :=
  le_min zero_le_one (le_max_left _ _)

theorem distIcc2_le_one (x : ℝ) : distIcc2 x ≤ 1 :=
  min_le_left _ _

theorem distIcc2_continuous : Continuous distIcc2 :=
  continuous_const.min (continuous_const.max (continuous_abs.sub continuous_const))

theorem distIcc2_eq_zero_iff (x : ℝ) : distIcc2 x = 0 ↔ x ∈ Icc (-2 : ℝ) 2 := by
  constructor
  · intro h
    unfold distIcc2 at h
    rcases le_total 1 (max 0 (|x| - 2)) with hle | hle
    · rw [min_eq_left hle] at h
      norm_num at h
    · rw [min_eq_right hle] at h
      have hsub : |x| - 2 ≤ 0 := h ▸ le_max_right 0 (|x| - 2)
      exact abs_le.mp (by linarith)
  · intro hx
    have habs : |x| ≤ 2 := abs_le.mpr hx
    have hmax : max (0 : ℝ) (|x| - 2) = 0 := max_eq_left (by linarith)
    simp [distIcc2, hmax]

/-- Bounded continuous penalty detecting mass outside `[-2, 2]` on coordinate `i : Fin 5`. -/
def coordDistBCF (i : Fin 5) : BoundedContinuousFunction (Fin 5 → ℝ) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v => distIcc2 (v i))
    (distIcc2_continuous.comp (continuous_apply i))
    1
    (fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (distIcc2_nonneg _)]
      exact distIcc2_le_one _)

/-- Bounded continuous penalty detecting mass outside `[-2, 2]` on `ℝ`. -/
def distIcc2BCF : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    distIcc2
    distIcc2_continuous
    1
    (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (distIcc2_nonneg _)]
      exact distIcc2_le_one _)

private lemma ae_eq_zero_of_integral_eq_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {η : Measure X} [IsProbabilityMeasure η]
    {f : X → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hint : ∫ x, f x ∂η = 0) : ∀ᵐ x ∂η, f x = 0 := by
  have hi : Integrable f η :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
        exact h1 x)
  have hlt : ∀ n : ℕ, ∀ᵐ x ∂η, f x < ((n : ℝ) + 1)⁻¹ := by
    intro n
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    let s : Set X := f ⁻¹' Ici ε
    have hms : MeasurableSet s := (isClosed_Ici.preimage hf).measurableSet
    have hz : η s = 0 := by
      by_contra hne
      have hp : 0 < η.real s := ENNReal.toReal_pos hne (measure_ne_top η s)
      have hle1 : η.real s * ε ≤ ∫ x in s, f x ∂η := by
        rw [← smul_eq_mul, ← setIntegral_const]
        refine integral_mono_ae (integrable_const ε) hi.restrict ?_
        filter_upwards [ae_restrict_mem hms] with x hx
        exact hx
      have hle2 : ∫ x in s, f x ∂η ≤ ∫ x, f x ∂η :=
        setIntegral_le_integral hi (Eventually.of_forall h0)
      nlinarith [mul_pos hp hε]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
    exact lt_of_not_ge hx
  filter_upwards [ae_all_iff.mpr hlt] with x hx
  refine le_antisymm ?_ (h0 x)
  by_contra hpos
  push Not at hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (f x)⁻¹
  have hlt1 : ((n : ℝ) + 1)⁻¹ < f x := inv_lt_of_inv_lt₀ hpos (by linarith)
  linarith [hx n]

private lemma continuousOn_cube2_coord {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2))
    (i : Fin 5) : ContinuousOn (fun v : Fin 5 → ℝ => a (v i)) cube2 :=
  ha.comp (continuous_apply i).continuousOn fun _ hv => hv i (Set.mem_univ _)

/-- A sequence of admissible prime fields `ZMod (p k)` (`p k ≡ 1 (mod 4)`) carrying projective
cliques `S k` of size at least `5` with `|S k| → ∞`. -/
structure PrimeCliqueSeq where
  p : ℕ → ℕ
  prime : ∀ k, Fact (p k).Prime
  mod_four : ∀ k, p k % 4 = 1
  S : ∀ k, Finset (Option (ZMod (p k)))
  clique : ∀ k,
    have : Fact (p k).Prime := prime k
    ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → Spectral.projConfR (ZMod (p k)) x y = 1
  card_ge_five : ∀ k, 5 ≤ (S k).card
  card_tendsto : Tendsto (fun k => (S k).card) atTop atTop

namespace PrimeCliqueSeq

variable (seq : PrimeCliqueSeq)

/-- The empirical five-face measure at step `k`. -/
def fiveFace (k : ℕ) : Measure (Fin 5 → ℝ) :=
  have : Fact (seq.p k).Prime := seq.prime k
  fiveFaceMeasure (ZMod (seq.p k)) (seq.S k)

/-- The empirical one-face marginal measure at step `k`. -/
def oneFace (k : ℕ) : Measure ℝ :=
  have : Fact (seq.p k).Prime := seq.prime k
  oneFaceMeasure (ZMod (seq.p k)) (seq.S k)

theorem fiveFace_isProbabilityMeasure (k : ℕ) : IsProbabilityMeasure (seq.fiveFace k) := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact fiveFaceMeasure_probability (ZMod (seq.p k)) (seq.S k) (seq.card_ge_five k)

theorem oneFace_isProbabilityMeasure (k : ℕ) : IsProbabilityMeasure (seq.oneFace k) := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact oneFaceMeasure_probability (ZMod (seq.p k)) (seq.S k) (seq.card_ge_five k)

/-- The empirical five-face measure at step `k` as a `ProbabilityMeasure`. -/
def fiveFaceProb (k : ℕ) : ProbabilityMeasure (Fin 5 → ℝ) :=
  ⟨seq.fiveFace k, seq.fiveFace_isProbabilityMeasure k⟩

/-- The empirical one-face measure at step `k` as a `ProbabilityMeasure`. -/
def oneFaceProb (k : ℕ) : ProbabilityMeasure ℝ :=
  ⟨seq.oneFace k, seq.oneFace_isProbabilityMeasure k⟩

theorem fiveFace_ae_mem_Icc (k : ℕ) :
    ∀ᵐ v ∂seq.fiveFace k, ∀ i, v i ∈ Icc (-2 : ℝ) 2 := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact fiveFaceMeasure_ae_mem_Icc (seq.mod_four k) (seq.clique k)

theorem oneFace_ae_mem_Icc (k : ℕ) :
    ∀ᵐ x ∂seq.oneFace k, x ∈ Icc (-2 : ℝ) 2 := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact oneFaceMeasure_ae_mem_Icc (seq.mod_four k) (seq.clique k)

theorem integral_fiveFace_perm (k : ℕ) (π : Equiv.Perm (Fin 5)) (φ : (Fin 5 → ℝ) → ℝ) :
    ∫ v, φ (v ∘ π) ∂seq.fiveFace k = ∫ v, φ v ∂seq.fiveFace k := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact integral_fiveFaceMeasure_perm (seq.S k) π φ

theorem integral_fiveFace_coord (k : ℕ) (a : ℝ → ℝ) (i : Fin 5) :
    ∫ v, a (v i) ∂seq.fiveFace k = ∫ x, a x ∂seq.oneFace k := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact integral_fiveFaceMeasure_coord (seq.S k) a i

theorem integral_fiveFace_pair (k : ℕ) (a b : ℝ → ℝ) {i j : Fin 5} (hij : i ≠ j) :
    ∫ v, a (v i) * b (v j) ∂seq.fiveFace k = ∫ v, a (v 0) * b (v 1) ∂seq.fiveFace k := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact integral_fiveFaceMeasure_pair (seq.S k) a b hij

theorem integral_fiveFace_triple (k : ℕ) (f : ℝ → ℝ) {i j r : Fin 5}
    (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    ∫ v, v i * f (v j) * f (v r) ∂seq.fiveFace k =
      ∫ v, f (v 0) * f (v 1) * v 2 ∂seq.fiveFace k := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact integral_fiveFaceMeasure_triple (seq.S k) f hij hir hjr

theorem fiveFace_pair_nonneg (k : ℕ) (f : ℝ → ℝ) :
    0 ≤ (∫ v, f (v 0) * f (v 1) ∂seq.fiveFace k) +
      1 / (((seq.S k).card : ℝ) - 4) * ∫ x, f x ^ 2 ∂seq.oneFace k := by
  have : Fact (seq.p k).Prime := seq.prime k
  exact fiveFaceMeasure_pair_nonneg (seq.S k) (seq.card_ge_five k) f

theorem integral_oneFace_id_ge (k : ℕ) :
    (((seq.S k).card : ℝ) - 4) / Real.sqrt (seq.p k : ℝ) -
      (6 * ((seq.S k).card : ℝ) - 8) * Real.sqrt (seq.p k : ℝ) /
        ((((seq.S k).card : ℝ) - 1) * (((seq.S k).card : ℝ) - 2) *
          (((seq.S k).card : ℝ) - 3)) ≤
      ∫ x, x ∂seq.oneFace k := by
  have : Fact (seq.p k).Prime := seq.prime k
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by simpa [ZMod.card] using seq.mod_four k
  simpa [oneFace, ZMod.card] using
    integral_oneFaceMeasure_id_ge hq (seq.clique k) (seq.card_ge_five k)

/-- Weak convergence of the empirical five-face measures `seq.fiveFace k` to `ν` against all
bounded continuous functions on `Fin 5 → ℝ`. -/
def WeaklyConvergesTo (ν : Measure (Fin 5 → ℝ)) : Prop :=
  ∀ φ : BoundedContinuousFunction (Fin 5 → ℝ) ℝ,
    Tendsto (fun k => ∫ v, φ v ∂seq.fiveFace k) atTop (𝓝 (∫ v, φ v ∂ν))

theorem weaklyConvergesTo_iff_tendsto (ν : ProbabilityMeasure (Fin 5 → ℝ)) :
    seq.WeaklyConvergesTo (ν : Measure (Fin 5 → ℝ)) ↔
      Tendsto seq.fiveFaceProb atTop (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  rfl

theorem card_real_tendsto : Tendsto (fun k => ((seq.S k).card : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp seq.card_tendsto

theorem inv_card_tendsto : Tendsto (fun k => ((seq.S k).card : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp seq.card_real_tendsto

theorem inv_sqrt_p_tendsto {c : ℝ}
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun k => (Real.sqrt (seq.p k : ℝ))⁻¹) atTop (𝓝 0) := by
  refine (hratio.div_atTop seq.card_real_tendsto).congr fun k => ?_
  have h5 : (5 : ℝ) ≤ (seq.S k).card := by exact_mod_cast seq.card_ge_five k
  have hn0 : ((seq.S k).card : ℝ) ≠ 0 := by linarith
  rw [div_right_comm, div_self hn0, one_div]

theorem sub_four_div_sqrt_tendsto {c : ℝ}
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun k => (((seq.S k).card : ℝ) - 4) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c) := by
  have hsub := hratio.sub ((seq.inv_sqrt_p_tendsto hratio).const_mul 4)
  rw [mul_zero, sub_zero] at hsub
  refine hsub.congr fun k => ?_
  rw [sub_div, div_eq_mul_inv (4 : ℝ)]

theorem fourth_moment_err_tendsto {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun k =>
      (6 * ((seq.S k).card : ℝ) - 8) * Real.sqrt (seq.p k : ℝ) /
        ((((seq.S k).card : ℝ) - 1) * (((seq.S k).card : ℝ) - 2) *
          (((seq.S k).card : ℝ) - 3))) atTop (𝓝 0) := by
  have hinv := seq.inv_card_tendsto
  have hnum : Tendsto (fun k => 6 - 8 * ((seq.S k).card : ℝ)⁻¹) atTop (𝓝 6) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul 8)
  have hd1 : Tendsto (fun k => 1 - ((seq.S k).card : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hd2 : Tendsto (fun k => 1 - 2 * ((seq.S k).card : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul 2)
  have hd3 : Tendsto (fun k => 1 - 3 * ((seq.S k).card : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul 3)
  have hden : Tendsto (fun k =>
      (1 - ((seq.S k).card : ℝ)⁻¹) * (1 - 2 * ((seq.S k).card : ℝ)⁻¹) *
        (1 - 3 * ((seq.S k).card : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa using (hd1.mul hd2).mul hd3
  have hquot : Tendsto (fun k =>
      (6 - 8 * ((seq.S k).card : ℝ)⁻¹) /
        ((1 - ((seq.S k).card : ℝ)⁻¹) * (1 - 2 * ((seq.S k).card : ℝ)⁻¹) *
          (1 - 3 * ((seq.S k).card : ℝ)⁻¹))) atTop (𝓝 6) := by
    simpa only [div_one] using (hnum.div hden one_ne_zero).congr fun k =>
      (Pi.div_apply (fun k => (6 : ℝ) - 8 * ((seq.S k).card : ℝ)⁻¹)
        (fun k => (1 - ((seq.S k).card : ℝ)⁻¹) * (1 - 2 * ((seq.S k).card : ℝ)⁻¹) *
          (1 - 3 * ((seq.S k).card : ℝ)⁻¹)) k)
  have hprod : Tendsto (fun k =>
      ((6 - 8 * ((seq.S k).card : ℝ)⁻¹) /
        ((1 - ((seq.S k).card : ℝ)⁻¹) * (1 - 2 * ((seq.S k).card : ℝ)⁻¹) *
          (1 - 3 * ((seq.S k).card : ℝ)⁻¹))) *
        (((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))⁻¹ *
        ((seq.S k).card : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (hquot.mul (hratio.inv₀ hc.ne')).mul hinv
  refine hprod.congr fun k => ?_
  set n : ℝ := ((seq.S k).card : ℝ)
  set s : ℝ := Real.sqrt (seq.p k : ℝ)
  have h5 : (5 : ℝ) ≤ n := Nat.cast_le.mpr (seq.card_ge_five k)
  have hn0 : n ≠ 0 := by linarith
  have he1 : (1 : ℝ) - n⁻¹ = (n - 1) / n := by rw [sub_div, div_self hn0, one_div]
  have he2 : (1 : ℝ) - 2 * n⁻¹ = (n - 2) / n := by rw [sub_div, div_self hn0, div_eq_mul_inv]
  have he3 : (1 : ℝ) - 3 * n⁻¹ = (n - 3) / n := by rw [sub_div, div_self hn0, div_eq_mul_inv]
  have he6 : (6 : ℝ) - 8 * n⁻¹ = (6 * n - 8) / n := by
    rw [sub_div, mul_div_cancel_right₀ _ hn0, div_eq_mul_inv]
  have hden_eq : (n - 1) / n * ((n - 2) / n) * ((n - 3) / n) =
      ((n - 1) * (n - 2) * (n - 3)) / n ^ 3 := by ring
  have hstep : (6 * n - 8) / n / (((n - 1) * (n - 2) * (n - 3)) / n ^ 3) =
      (6 * n - 8) * n ^ 2 / ((n - 1) * (n - 2) * (n - 3)) := by
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, show n ^ 3 = n ^ 2 * n by ring,
      ← mul_assoc, mul_div_cancel_right₀ _ hn0]
  rw [he1, he2, he3, he6, inv_div, hden_eq, hstep]
  calc (6 * n - 8) * n ^ 2 / ((n - 1) * (n - 2) * (n - 3)) * (s / n) * n⁻¹
      = (6 * n - 8) * s / ((n - 1) * (n - 2) * (n - 3)) * (n * n⁻¹) * (n * n⁻¹) := by ring
    _ = (6 * n - 8) * s / ((n - 1) * (n - 2) * (n - 3)) := by
        rw [mul_inv_cancel₀ hn0, mul_one, mul_one]

end PrimeCliqueSeq

/-- Any weak limit of empirical five-face measures of prime-field cliques is supported on
`[-2, 2]^5` almost everywhere. -/
theorem limit_fiveFace_support (seq : PrimeCliqueSeq) {ν : Measure (Fin 5 → ℝ)}
    [IsProbabilityMeasure ν] (hν : seq.WeaklyConvergesTo ν) :
    ∀ᵐ v ∂ν, ∀ i : Fin 5, v i ∈ Icc (-2 : ℝ) 2 := by
  refine ae_all_iff.mpr fun i => ?_
  have hzero : ∫ v, coordDistBCF i v ∂ν = 0 := by
    have hlim := hν (coordDistBCF i)
    have hconst : Tendsto (fun k => ∫ v, coordDistBCF i v ∂seq.fiveFace k) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun k => ?_
      symm
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [seq.fiveFace_ae_mem_Icc k] with v hv
      exact (distIcc2_eq_zero_iff (v i)).mpr (hv i)
    exact tendsto_nhds_unique hlim hconst
  have hae := ae_eq_zero_of_integral_eq_zero (η := ν)
    (distIcc2_continuous.comp (continuous_apply i))
    (fun v => distIcc2_nonneg (v i))
    (fun v => distIcc2_le_one (v i))
    hzero
  filter_upwards [hae] with v hv
  exact (distIcc2_eq_zero_iff (v i)).mp hv

/-- Weak convergence of the five-face measures implies weak convergence of the one-face
marginals. -/
theorem limit_oneFace_weaklyConverges (seq : PrimeCliqueSeq) {μ : Measure ℝ}
    {ν : Measure (Fin 5 → ℝ)} (hν : seq.WeaklyConvergesTo ν)
    (hμ : ∀ a : BoundedContinuousFunction ℝ ℝ, ∫ x, a x ∂μ = ∫ v, a (v 0) ∂ν)
    (a : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun k => ∫ x, a x ∂seq.oneFace k) atTop (𝓝 (∫ x, a x ∂μ)) := by
  rw [hμ a]
  refine (hν (coordBCF 0 a)).congr fun k => ?_
  exact seq.integral_fiveFace_coord k a 0

/-- The limiting one-face marginal `μ` is supported on `[-2, 2]` almost everywhere. -/
theorem limit_oneFace_support (seq : PrimeCliqueSeq) {μ : Measure ℝ}
    {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure μ] (hν : seq.WeaklyConvergesTo ν)
    (hμ : ∀ a : BoundedContinuousFunction ℝ ℝ, ∫ x, a x ∂μ = ∫ v, a (v 0) ∂ν) :
    ∀ᵐ x ∂μ, x ∈ Icc (-2 : ℝ) 2 := by
  have hzero : ∫ x, distIcc2BCF x ∂μ = 0 := by
    have hlim := limit_oneFace_weaklyConverges seq hν hμ distIcc2BCF
    have hconst : Tendsto (fun k => ∫ x, distIcc2BCF x ∂seq.oneFace k) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun k => ?_
      symm
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [seq.oneFace_ae_mem_Icc k] with x hx
      exact (distIcc2_eq_zero_iff x).mpr hx
    exact tendsto_nhds_unique hlim hconst
  have hae := ae_eq_zero_of_integral_eq_zero (η := μ) distIcc2_continuous
    distIcc2_nonneg distIcc2_le_one hzero
  filter_upwards [hae] with x hx
  exact (distIcc2_eq_zero_iff x).mp hx

/-- Convergence of integrals against `seq.fiveFace k` for every function continuous on
`[-2, 2]^5`. -/
theorem limit_tendsto_continuousOn_cube2 (seq : PrimeCliqueSeq) {ν : Measure (Fin 5 → ℝ)}
    [IsProbabilityMeasure ν] (hν : seq.WeaklyConvergesTo ν)
    {φ : (Fin 5 → ℝ) → ℝ} (hφ : ContinuousOn φ cube2) :
    Tendsto (fun k => ∫ v, φ v ∂seq.fiveFace k) atTop (𝓝 (∫ v, φ v ∂ν)) := by
  have hlim := hν (extendOnCube2 φ hφ)
  rw [integral_extendOnCube2_eq (limit_fiveFace_support seq hν) φ hφ] at hlim
  exact hlim.congr fun k => integral_extendOnCube2_eq (seq.fiveFace_ae_mem_Icc k) φ hφ

/-- Convergence of integrals against `seq.oneFace k` for every function continuous on
`[-2, 2]`. -/
theorem limit_tendsto_continuousOn_Icc (seq : PrimeCliqueSeq) {μ : Measure ℝ}
    {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure μ] (hν : seq.WeaklyConvergesTo ν)
    (hμ : ∀ a : BoundedContinuousFunction ℝ ℝ, ∫ x, a x ∂μ = ∫ v, a (v 0) ∂ν)
    {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    Tendsto (fun k => ∫ x, a x ∂seq.oneFace k) atTop (𝓝 (∫ x, a x ∂μ)) := by
  have hlim := limit_oneFace_weaklyConverges seq hν hμ (extendOnIcc2 a ha)
  rw [integral_extendOnIcc2_eq (limit_oneFace_support seq hν hμ) a ha] at hlim
  exact hlim.congr fun k => integral_extendOnIcc2_eq (seq.oneFace_ae_mem_Icc k) a ha

/-- Coordinate-permutation invariance of integrals against the weak limit `ν` on all functions
continuous on `[-2, 2]^5`. -/
theorem limit_perm_integral (seq : PrimeCliqueSeq) {ν : Measure (Fin 5 → ℝ)}
    [IsProbabilityMeasure ν] (hν : seq.WeaklyConvergesTo ν)
    (π : Equiv.Perm (Fin 5)) {φ : (Fin 5 → ℝ) → ℝ} (hφ : ContinuousOn φ cube2) :
    ∫ v, φ (v ∘ π) ∂ν = ∫ v, φ v ∂ν := by
  have hperm : Continuous (fun v : Fin 5 → ℝ => v ∘ π) :=
    continuous_pi fun i => continuous_apply (π i)
  have hφπ : ContinuousOn (fun v => φ (v ∘ π)) cube2 :=
    hφ.comp hperm.continuousOn fun v hv i _ => hv (π i) (Set.mem_univ _)
  have h1 := limit_tendsto_continuousOn_cube2 seq hν hφπ
  have h2 := (limit_tendsto_continuousOn_cube2 seq hν hφ).congr
    fun k => (seq.integral_fiveFace_perm k π φ).symm
  exact tendsto_nhds_unique h1 h2

/-- Weak-limit pair positivity for every test function continuous on `[-2, 2]`, obtained by
passing `1 / (|S_k| - 4) → 0` in `fiveFaceMeasure_pair_covariance_lower`. -/
theorem limit_pair_nonneg (seq : PrimeCliqueSeq) {ν : Measure (Fin 5 → ℝ)}
    [IsProbabilityMeasure ν] (hν : seq.WeaklyConvergesTo ν)
    {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    0 ≤ ∫ v, a (v 0) * a (v 1) ∂ν := by
  have hpair := limit_tendsto_continuousOn_cube2 seq hν
    ((continuousOn_cube2_coord ha 0).mul (continuousOn_cube2_coord ha 1))
  have hsq_five := limit_tendsto_continuousOn_cube2 seq hν
    ((continuousOn_cube2_coord ha 0).pow 2)
  have hsq : Tendsto (fun k => ∫ x, a x ^ 2 ∂seq.oneFace k) atTop
      (𝓝 (∫ v, a (v 0) ^ 2 ∂ν)) :=
    hsq_five.congr fun k => seq.integral_fiveFace_coord k (fun x => a x ^ 2) 0
  have hsub4 : Tendsto (fun k => ((seq.S k).card : ℝ) - 4) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-4 : ℝ) seq.card_real_tendsto).congr
      fun _ => (sub_eq_add_neg _ _).symm
  have hinv : Tendsto (fun k => 1 / (((seq.S k).card : ℝ) - 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsub4
  have hsum : Tendsto (fun k =>
      (∫ v, a (v 0) * a (v 1) ∂seq.fiveFace k) +
        1 / (((seq.S k).card : ℝ) - 4) * ∫ x, a x ^ 2 ∂seq.oneFace k)
      atTop (𝓝 (∫ v, a (v 0) * a (v 1) ∂ν)) := by
    simpa only [Pi.mul_apply, zero_mul, add_zero] using hpair.add (hinv.mul hsq)
  exact ge_of_tendsto' hsum fun k => seq.fiveFace_pair_nonneg k a

/-- Specialization of `limit_pair_nonneg` to globally continuous test functions `f : ℝ → ℝ`. -/
theorem limit_pair_nonneg_continuous (seq : PrimeCliqueSeq) {ν : Measure (Fin 5 → ℝ)}
    [IsProbabilityMeasure ν] (hν : seq.WeaklyConvergesTo ν)
    {f : ℝ → ℝ} (hf : Continuous f) :
    0 ≤ ∫ v, f (v 0) * f (v 1) ∂ν :=
  limit_pair_nonneg seq hν hf.continuousOn

/-- Specialization of `limit_pair_nonneg` to bounded continuous functions. -/
theorem limit_pair_nonneg_bcf (seq : PrimeCliqueSeq) {ν : Measure (Fin 5 → ℝ)}
    [IsProbabilityMeasure ν] (hν : seq.WeaklyConvergesTo ν)
    (f : BoundedContinuousFunction ℝ ℝ) :
    0 ≤ ∫ v, f (v 0) * f (v 1) ∂ν :=
  limit_pair_nonneg_continuous seq hν f.continuous

/-- The weak limit `ν` of empirical five-face measures with one-face marginal `μ` satisfies
`Tree.ExchangeableFaces μ ν`. -/
theorem limit_exchangeableFaces (seq : PrimeCliqueSeq) {μ : Measure ℝ}
    {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : seq.WeaklyConvergesTo ν)
    (hμ : ∀ a : BoundedContinuousFunction ℝ ℝ, ∫ x, a x ∂μ = ∫ v, a (v 0) ∂ν) :
    ExchangeableFaces μ ν where
  support := limit_fiveFace_support seq hν
  marginal a ha i := by
    have h1 := limit_tendsto_continuousOn_cube2 seq hν (continuousOn_cube2_coord ha i)
    have h2 := (limit_tendsto_continuousOn_Icc seq hν hμ ha).congr
      fun k => (seq.integral_fiveFace_coord k a i).symm
    exact tendsto_nhds_unique h1 h2
  pair a b ha hb i j hij := by
    have h1 := limit_tendsto_continuousOn_cube2 seq hν
      ((continuousOn_cube2_coord ha i).mul (continuousOn_cube2_coord hb j))
    have h2 := (limit_tendsto_continuousOn_cube2 seq hν
      ((continuousOn_cube2_coord ha 0).mul (continuousOn_cube2_coord hb 1))).congr
      fun k => (seq.integral_fiveFace_pair k a b hij).symm
    exact tendsto_nhds_unique h1 h2
  triple f hf i j k hij hik hjk := by
    have h1 := limit_tendsto_continuousOn_cube2 seq hν
      (((continuous_apply i).continuousOn.mul (continuousOn_cube2_coord hf j)).mul
        (continuousOn_cube2_coord hf k))
    have h2 := (limit_tendsto_continuousOn_cube2 seq hν
      (((continuousOn_cube2_coord hf 0).mul (continuousOn_cube2_coord hf 1)).mul
        (continuous_apply 2).continuousOn)).congr
      fun n => (seq.integral_fiveFace_triple n f hij hik hjk).symm
    exact tendsto_nhds_unique h1 h2
  pair_nonneg a ha := limit_pair_nonneg seq hν ha

/-- Pushing a probability measure on `Fin 5 → ℝ` forward along coordinate `0` yields a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_marginal0 (ν : Measure (Fin 5 → ℝ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.map (fun v => v 0)) := by
  constructor
  rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ]
  simp

/-- Integral identity for the coordinate-`0` marginal against bounded continuous functions. -/
theorem integral_marginal0_bcf (ν : Measure (Fin 5 → ℝ)) (a : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, a x ∂(ν.map (fun v => v 0)) = ∫ v, a (v 0) ∂ν :=
  integral_map (measurable_pi_apply 0).aemeasurable a.continuous.aestronglyMeasurable

/-- `limit_exchangeableFaces` specialized to the canonical marginal `μ = ν.map (fun v => v 0)`. -/
theorem limit_exchangeableFaces_marginal (seq : PrimeCliqueSeq) {ν : Measure (Fin 5 → ℝ)}
    [IsProbabilityMeasure ν] (hν : seq.WeaklyConvergesTo ν) :
    ExchangeableFaces (ν.map (fun v => v 0)) ν := by
  have : IsProbabilityMeasure (ν.map (fun v => v 0)) := isProbabilityMeasure_marginal0 ν
  exact limit_exchangeableFaces seq hν (integral_marginal0_bcf ν)

/-- `limit_exchangeableFaces` directly from weak convergence in
`ProbabilityMeasure (Fin 5 → ℝ)`. -/
theorem limit_exchangeableFaces_of_weak_tendsto (seq : PrimeCliqueSeq)
    {ν : ProbabilityMeasure (Fin 5 → ℝ)} (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) :
    ExchangeableFaces ((ν : Measure (Fin 5 → ℝ)).map (fun v => v 0)) (ν : Measure (Fin 5 → ℝ)) :=
  limit_exchangeableFaces_marginal seq ((seq.weaklyConvergesTo_iff_tendsto ν).mpr hν)

/-- Combining the finite-`q` fourth-moment identity (`lem:mu` / `clique_mean_quartetV_ge`) with
Hasse support yields `Tree.CliqueFaceLaw μ c` whenever `|S_k| / √(p_k) → c > 0`. -/
theorem limit_cliqueFaceLaw_fourthMoment (seq : PrimeCliqueSeq) {μ : Measure ℝ}
    {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : seq.WeaklyConvergesTo ν)
    (hμ : ∀ a : BoundedContinuousFunction ℝ ℝ, ∫ x, a x ∂μ = ∫ v, a (v 0) ∂ν)
    {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
      atTop (𝓝 c)) :
    CliqueFaceLaw μ c where
  positive := hc
  support := limit_oneFace_support seq hν hμ
  mean := by
    have hlow : Tendsto (fun k =>
        (((seq.S k).card : ℝ) - 4) / Real.sqrt (seq.p k : ℝ) -
          (6 * ((seq.S k).card : ℝ) - 8) * Real.sqrt (seq.p k : ℝ) /
            ((((seq.S k).card : ℝ) - 1) * (((seq.S k).card : ℝ) - 2) *
              (((seq.S k).card : ℝ) - 3))) atTop (𝓝 c) := by
      simpa only [sub_zero] using
        (seq.sub_four_div_sqrt_tendsto hratio).sub (seq.fourth_moment_err_tendsto hc hratio)
    have hint : Tendsto (fun k => ∫ x, x ∂seq.oneFace k) atTop (𝓝 (∫ x, x ∂μ)) :=
      limit_tendsto_continuousOn_Icc seq hν hμ continuousOn_id
    exact le_of_tendsto_of_tendsto hlow hint (Eventually.of_forall seq.integral_oneFace_id_ge)

/-- `limit_cliqueFaceLaw_fourthMoment` specialized to `μ = ν.map (fun v => v 0)`. -/
theorem limit_cliqueFaceLaw_fourthMoment_marginal (seq : PrimeCliqueSeq)
    {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure ν] (hν : seq.WeaklyConvergesTo ν)
    {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
      atTop (𝓝 c)) :
    @CliqueFaceLaw (ν.map (fun v => v 0)) (isProbabilityMeasure_marginal0 ν) c := by
  have : IsProbabilityMeasure (ν.map (fun v => v 0)) := isProbabilityMeasure_marginal0 ν
  exact limit_cliqueFaceLaw_fourthMoment seq hν (integral_marginal0_bcf ν) hc hratio

/-- `limit_cliqueFaceLaw_fourthMoment` directly from weak convergence in
`ProbabilityMeasure (Fin 5 → ℝ)`. -/
theorem limit_cliqueFaceLaw_fourthMoment_of_weak_tendsto (seq : PrimeCliqueSeq)
    {ν : ProbabilityMeasure (Fin 5 → ℝ)} (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν))
    {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
      atTop (𝓝 c)) :
    @CliqueFaceLaw ((ν : Measure (Fin 5 → ℝ)).map (fun v => v 0))
      (isProbabilityMeasure_marginal0 (ν : Measure (Fin 5 → ℝ))) c :=
  limit_cliqueFaceLaw_fourthMoment_marginal seq
    ((seq.weaklyConvergesTo_iff_tendsto ν).mpr hν) hc hratio

end WeakLimitFaces

/-! ## Finite-`q` chart perturbations, `FaceLimits`, and end-to-end Row 9 / Row 11 bridges -/

section Row9And11Bridge

/-- Replacing `opB0 K` with `localX K ^ 2 - (1/4) • 1` inside a marked-pair clique-frame trace
incurs at most `9 / (4 q)` times the operator norm of the cyclic remainder. -/
theorem abs_normTrace_cliqueFrame_opB0_sub_centered_sq_le
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) (a b : ℝ → ℝ) :
    |normTrace (Spectral.cliqueFrame S * diagF K a * Quartet.opB0 K * diagF K b) -
      normTrace (Spectral.cliqueFrame S * diagF K a *
        (Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1) * diagF K b)| ≤
      ‖diagF K b * Spectral.cliqueFrame S * diagF K a‖ * (9 / (4 * Fintype.card K : ℝ)) := by
  have hdiff :
      normTrace (Spectral.cliqueFrame S * diagF K a * Quartet.opB0 K * diagF K b) -
        normTrace (Spectral.cliqueFrame S * diagF K a *
          (Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1) * diagF K b) =
      normTrace ((Quartet.opB0 K - (Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1)) *
        (diagF K b * Spectral.cliqueFrame S * diagF K a)) := by
    simp only [normTrace, ← sub_div, ← Matrix.trace_sub]
    congr 1
    rw [← Matrix.sub_mul, ← Matrix.mul_sub,
      Matrix.mul_assoc (Spectral.cliqueFrame S * diagF K a),
      Matrix.trace_mul_comm (Spectral.cliqueFrame S * diagF K a),
      Matrix.mul_assoc (Quartet.opB0 K - (Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1)),
      ← Matrix.mul_assoc (diagF K b) (Spectral.cliqueFrame S) (diagF K a)]
  rw [hdiff]
  exact normTrace_opB0_step hq (diagF K b * Spectral.cliqueFrame S * diagF K a)

/-- Along any sequence of prime fields `p_k → ∞` (`p_k ≡ 1 (mod 4)`), replacing `opB0` by
`localX^2 - (1/4) • 1` in words of bounded length and uniformly bounded letter norms changes
the normalized trace by `o(1)`. -/
theorem tendsto_normTrace_word_opB0_sub_zero
    {p : ℕ → ℕ} [∀ k, Fact (p k).Prime] (hp4 : ∀ k, p k % 4 = 1)
    (hp_top : Tendsto p atTop atTop) {L : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (A B : ∀ k, List (Matrix (Spectral.localSet (ZMod (p k)))
      (Spectral.localSet (ZMod (p k))) ℝ))
    (hrep : ∀ k, Replaces (Quartet.opB0 (ZMod (p k)))
      (Spectral.localX (ZMod (p k)) ^ 2 - (1 / 4 : ℝ) • 1) (A k) (B k))
    (hlen : ∀ k, (A k).length ≤ L)
    (ha : ∀ k, ∀ a ∈ A k, ‖a‖ ≤ M) (hb : ∀ k, ∀ b ∈ B k, ‖b‖ ≤ M) :
    Tendsto (fun k => normTrace (A k).prod - normTrace (B k).prod) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hbound : Tendsto (fun k =>
      (L : ℝ) * max M 1 ^ L * (9 / (4 * (p k : ℝ)))) atTop (𝓝 0) := by
    have hden : Tendsto (fun k => 4 * (p k : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hp_top).const_mul_atTop (by norm_num : (0 : ℝ) < 4)
    simpa only [mul_zero] using (tendsto_const_nhds.div_atTop hden).const_mul
      ((L : ℝ) * max M 1 ^ L)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hbound
  have hq : Fintype.card (ZMod (p k)) % 4 = 1 := by simpa [ZMod.card] using hp4 k
  have hstep := normTrace_word_opB0_sub_le hq hM (hrep k) (ha k) (hb k)
  rw [ZMod.card] at hstep
  rw [Real.norm_eq_abs]
  refine hstep.trans ?_
  have hlen' : ((A k).length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hlen k
  have hM1 : 1 ≤ max M 1 := le_max_right M 1
  have hpow : M ^ ((A k).length - 1) ≤ max M 1 ^ L :=
    (pow_le_pow_left₀ hM (le_max_left M 1) _).trans
      (pow_le_pow_right₀ hM1 ((Nat.sub_le _ _).trans (hlen k)))
  have hcoef : (A k).length * M ^ ((A k).length - 1) ≤ (L : ℝ) * max M 1 ^ L :=
    mul_le_mul hlen' hpow (pow_nonneg hM _) (by positivity)
  exact mul_le_mul_of_nonneg_right hcoef (by positivity)

namespace PrimeCliqueSeq

variable (seq : PrimeCliqueSeq)

/-- Finite-`q` clique-frame vertex trace `normTrace (cliqueFrame S_k * diagF a)`. -/
def vertexTrace (k : ℕ) (a : ℝ → ℝ) : ℝ :=
  have : Fact (seq.p k).Prime := seq.prime k
  normTrace (Spectral.cliqueFrame (seq.S k) * diagF (ZMod (seq.p k)) a)

/-- Finite-`q` clique-frame edge trace `normTrace (cliqueFrame S_k * diagF a * X * diagF b)`. -/
def edgeTrace (k : ℕ) (a b : ℝ → ℝ) : ℝ :=
  have : Fact (seq.p k).Prime := seq.prime k
  normTrace (Spectral.cliqueFrame (seq.S k) * diagF (ZMod (seq.p k)) a *
    Spectral.localX (ZMod (seq.p k)) * diagF (ZMod (seq.p k)) b)

/-- Finite-`q` clique-frame marked-pair trace
`normTrace (cliqueFrame S_k * diagF a * opBb β * diagF b)`. -/
def markedTrace (k : ℕ) (β : ℝ) (a b : ℝ → ℝ) : ℝ :=
  have : Fact (seq.p k).Prime := seq.prime k
  normTrace (Spectral.cliqueFrame (seq.S k) * diagF (ZMod (seq.p k)) a *
    Quartet.opBb (ZMod (seq.p k)) β * diagF (ZMod (seq.p k)) b)

/-- Finite-`q` clique-frame centered-square trace
`normTrace (cliqueFrame S_k * diagF a * (X^2 - (1/4)•1) * diagF b)`. -/
def centeredSqTrace (k : ℕ) (a b : ℝ → ℝ) : ℝ :=
  have : Fact (seq.p k).Prime := seq.prime k
  normTrace (Spectral.cliqueFrame (seq.S k) * diagF (ZMod (seq.p k)) a *
    (Spectral.localX (ZMod (seq.p k)) ^ 2 - (1 / 4 : ℝ) • 1) *
    diagF (ZMod (seq.p k)) b)

theorem vertexTrace_eq (k : ℕ) (a : ℝ → ℝ) :
    seq.vertexTrace k a = ∫ x, a x ∂seq.oneFace k := by
  have : Fact (seq.p k).Prime := seq.prime k
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by simpa [ZMod.card] using seq.mod_four k
  unfold vertexTrace oneFace
  rw [integral_oneFaceMeasure, cliqueFrame_vertex hq (seq.clique k) (seq.card_ge_five k) a]

theorem edgeTrace_eq (k : ℕ) (a b : ℝ → ℝ) :
    seq.edgeTrace k a b =
      (((seq.S k).card : ℝ) - 4) / Real.sqrt (seq.p k : ℝ) *
        ∫ v, a (v 0) * b (v 1) ∂seq.fiveFace k := by
  have : Fact (seq.p k).Prime := seq.prime k
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by simpa [ZMod.card] using seq.mod_four k
  unfold edgeTrace fiveFace
  rw [integral_fiveFaceMeasure, cliqueFrame_edge hq (seq.clique k) (seq.card_ge_five k) a b,
    ZMod.card]

theorem markedTrace_eq (k : ℕ) (β : ℝ) (a b : ℝ → ℝ) :
    seq.markedTrace k β a b =
      (3 / 4 : ℝ) * ((((seq.S k).card : ℝ) - 4) / Real.sqrt (seq.p k : ℝ)) *
        ∫ v, a (v 0) * b (v 1) * v 2 ∂seq.fiveFace k := by
  have : Fact (seq.p k).Prime := seq.prime k
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by simpa [ZMod.card] using seq.mod_four k
  unfold markedTrace fiveFace
  rw [integral_fiveFaceMeasure,
    cliqueFrame_markedPair hq (seq.clique k) (seq.card_ge_five k) β a b, ZMod.card]
  ring

theorem abs_markedTrace_zero_sub_centeredSqTrace_le (k : ℕ) (a b : ℝ → ℝ) :
    |seq.markedTrace k 0 a b - seq.centeredSqTrace k a b| ≤
      (have : Fact (seq.p k).Prime := seq.prime k
       ‖diagF (ZMod (seq.p k)) b * Spectral.cliqueFrame (seq.S k) *
         diagF (ZMod (seq.p k)) a‖) * (9 / (4 * (seq.p k : ℝ))) := by
  have : Fact (seq.p k).Prime := seq.prime k
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by simpa [ZMod.card] using seq.mod_four k
  have hop : Quartet.opBb (ZMod (seq.p k)) 0 = Quartet.opB0 (ZMod (seq.p k)) := by
    simp [Quartet.opBb]
  simpa [markedTrace, centeredSqTrace, hop, ZMod.card] using
    abs_normTrace_cliqueFrame_opB0_sub_centered_sq_le hq (seq.S k) a b

theorem tendsto_vertexTrace {μ : Measure ℝ} {ν : Measure (Fin 5 → ℝ)}
    [IsProbabilityMeasure μ] (hν : seq.WeaklyConvergesTo ν)
    (hμ : ∀ a : BoundedContinuousFunction ℝ ℝ, ∫ x, a x ∂μ = ∫ v, a (v 0) ∂ν)
    {a : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2)) :
    Tendsto (fun k => seq.vertexTrace k a) atTop (𝓝 (∫ x, a x ∂μ)) :=
  (limit_tendsto_continuousOn_Icc seq hν hμ ha).congr fun k => (seq.vertexTrace_eq k a).symm

theorem tendsto_edgeTrace {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure ν]
    (hν : seq.WeaklyConvergesTo ν) {c : ℝ}
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2))
    (hb : ContinuousOn b (Icc (-2 : ℝ) 2)) :
    Tendsto (fun k => seq.edgeTrace k a b) atTop
      (𝓝 (c * ∫ v, a (v 0) * b (v 1) ∂ν)) := by
  have hint := limit_tendsto_continuousOn_cube2 seq hν
    ((continuousOn_cube2_coord ha 0).mul (continuousOn_cube2_coord hb 1))
  exact ((seq.sub_four_div_sqrt_tendsto hratio).mul hint).congr
    fun k => (seq.edgeTrace_eq k a b).symm

theorem tendsto_markedTrace {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure ν]
    (hν : seq.WeaklyConvergesTo ν) {c : ℝ}
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (β : ℝ) {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc (-2 : ℝ) 2))
    (hb : ContinuousOn b (Icc (-2 : ℝ) 2)) :
    Tendsto (fun k => seq.markedTrace k β a b) atTop
      (𝓝 (3 / 4 * c * ∫ v, a (v 0) * b (v 1) * v 2 ∂ν)) := by
  have hint := limit_tendsto_continuousOn_cube2 seq hν
    (((continuousOn_cube2_coord ha 0).mul (continuousOn_cube2_coord hb 1)).mul
      (continuous_apply 2).continuousOn)
  have hcoef : Tendsto (fun k =>
      (3 / 4 : ℝ) * ((((seq.S k).card : ℝ) - 4) / Real.sqrt (seq.p k : ℝ)))
      atTop (𝓝 (3 / 4 * c)) :=
    (seq.sub_four_div_sqrt_tendsto hratio).const_mul (3 / 4 : ℝ)
  exact (hcoef.mul hint).congr fun k => (seq.markedTrace_eq k β a b).symm

end PrimeCliqueSeq

/-- A matrix-frame family `F` asymptotically matches the finite-field clique-frame traces along
`seq : PrimeCliqueSeq` on the vertex, edge, and marked-pair tests for two interpolation
parameters `β₀, β₁`. -/
structure CliqueFrameMatching {P H : Type*} [AddCommGroup P] [Module ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (seq : PrimeCliqueSeq) (F : MatrixFrames P) (L : P →ₗ[ℝ] (H →L[ℝ] H))
    (Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)) (X B₀ B : H →L[ℝ] H)
    (β₀ β₁ : ℝ) : Prop where
  vertex : ∀ (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2)),
    ∃ x : P, L x = Z (vertexFn a ha) ∧
      Tendsto (fun k => F.sample (seq.p k) x - seq.vertexTrace k a) atTop (𝓝 0)
  edge : ∀ (a b : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2))
    (hb : ContinuousOn b (Icc (-2 : ℝ) 2)),
    ∃ x : P, L x = Z (vertexFn a ha) * X * Z (vertexFn b hb) ∧
      Tendsto (fun k => F.sample (seq.p k) x - seq.edgeTrace k a b) atTop (𝓝 0)
  marked₀ : ∀ (a b : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2))
    (hb : ContinuousOn b (Icc (-2 : ℝ) 2)),
    ∃ x : P, L x = Z (vertexFn a ha) * B₀ * Z (vertexFn b hb) ∧
      Tendsto (fun k => F.sample (seq.p k) x - seq.markedTrace k β₀ a b) atTop (𝓝 0)
  marked₁ : ∀ (a b : ℝ → ℝ) (ha : ContinuousOn a (Icc (-2 : ℝ) 2))
    (hb : ContinuousOn b (Icc (-2 : ℝ) 2)),
    ∃ x : P, L x = Z (vertexFn a ha) * B * Z (vertexFn b hb) ∧
      Tendsto (fun k => F.sample (seq.p k) x - seq.markedTrace k β₁ a b) atTop (𝓝 0)

/-- `CliqueFrameMatching` upgrades directly to `MatrixFrames.FaceLimits` along the pushforward
filter `Filter.map seq.p atTop`. -/
theorem faceLimits_of_cliqueFrameMatching {P H : Type*} [AddCommGroup P] [Module ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (seq : PrimeCliqueSeq) {μ : Measure ℝ} {ν : Measure (Fin 5 → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : seq.WeaklyConvergesTo ν)
    (hμ : ∀ a : BoundedContinuousFunction ℝ ℝ, ∫ x, a x ∂μ = ∫ v, a (v 0) ∂ν)
    {c : ℝ}
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    {F : MatrixFrames P} {L : P →ₗ[ℝ] (H →L[ℝ] H)}
    {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)} {X B₀ B : H →L[ℝ] H} {β₀ β₁ : ℝ}
    (hmatch : CliqueFrameMatching seq F L Z X B₀ B β₀ β₁) :
    F.FaceLimits (Filter.map seq.p atTop) L μ ν c Z X B₀ B where
  vertex a ha := by
    obtain ⟨x, hx, hdiff⟩ := hmatch.vertex a ha
    refine ⟨x, hx, tendsto_map'_iff.mpr ?_⟩
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      hdiff.add (seq.tendsto_vertexTrace hν hμ ha)
  edge a b ha hb := by
    obtain ⟨x, hx, hdiff⟩ := hmatch.edge a b ha hb
    refine ⟨x, hx, tendsto_map'_iff.mpr ?_⟩
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      hdiff.add (seq.tendsto_edgeTrace hν hratio ha hb)
  marked Y hY a b ha hb := by
    rcases hY with rfl | rfl
    · obtain ⟨x, hx, hdiff⟩ := hmatch.marked₀ a b ha hb
      refine ⟨x, hx, tendsto_map'_iff.mpr ?_⟩
      simpa only [Function.comp_def, sub_add_cancel, zero_add] using
        hdiff.add (seq.tendsto_markedTrace hν hratio β₀ ha hb)
    · obtain ⟨x, hx, hdiff⟩ := hmatch.marked₁ a b ha hb
      refine ⟨x, hx, tendsto_map'_iff.mpr ?_⟩
      simpa only [Function.comp_def, sub_add_cancel, zero_add] using
        hdiff.add (seq.tendsto_markedTrace hν hratio β₁ ha hb)

/-- Extract a global positive state satisfying `Tree.FaceIdentities` from `MomentBounds` and
`CliqueFrameMatching` along a finite-field clique sequence `seq`. -/
theorem exists_state_with_face_identities_of_cliqueFrameMatching
    {P H : Type*} [AddCommGroup P] [Module ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (seq : PrimeCliqueSeq) {μ : Measure ℝ} {ν : Measure (Fin 5 → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : seq.WeaklyConvergesTo ν)
    (hμ : ∀ a : BoundedContinuousFunction ℝ ℝ, ∫ x, a x ∂μ = ∫ v, a (v 0) ∂ν)
    {c : ℝ}
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    {F : MatrixFrames P} {l : Filter ℕ} {u : P} {L : P →ₗ[ℝ] (H →L[ℝ] H)}
    [SeparableSpace (LinearMap.range L)]
    (hM : F.MomentBounds l u L) (hl : l ≤ atTop) (hp : Tendsto seq.p atTop l)
    {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)} {X B₀ B : H →L[ℝ] H} {β₀ β₁ : ℝ}
    (hmatch : CliqueFrameMatching seq F L Z X B₀ B β₀ β₁) :
    ∃ ρ : (H →L[ℝ] H) →L[ℝ] ℝ, ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T) ∧
      FaceIdentities μ ν c ρ.toLinearMap Z X B₀ B := by
  obtain ⟨σ, ρ, hσ, hu, hn, hpos, ht⟩ := MatrixFrames.exists_subseq_state_of_frames hM hl hp
  have hfl := faceLimits_of_cliqueFrameMatching seq hν hμ hratio hmatch
  have he {T : H →L[ℝ] H} {b : ℝ}
      (hb : F.HasLimit (Filter.map seq.p atTop) L T b) : ρ T = b := by
    obtain ⟨x, rfl, hx⟩ := hb
    exact tendsto_nhds_unique (ht x) ((tendsto_map'_iff.mp hx).comp hσ.tendsto_atTop)
  exact ⟨ρ, hu, hn, hpos, fun a ha => he (hfl.vertex a ha),
    fun a b ha hb => he (hfl.edge a b ha hb),
    fun Y hY a b ha hb => he (hfl.marked Y hY a b ha hb)⟩

section Contradictions

open Realization

/-- End-to-end Row 11 (`0.63299`) contradiction directly from a finite-field clique sequence,
a weak-limit five-face measure, `MomentBounds`, and `CliqueFrameMatching` on the semicircle
comparison space. -/
theorem row11_contradiction_of_cliqueSeq
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    (seq : PrimeCliqueSeq) {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure ν]
    (hν : seq.WeaklyConvergesTo ν)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
      atTop (𝓝 (63299 / 100000)))
    {F : MatrixFrames P} {l : Filter ℕ} {u : P}
    {L : P →ₗ[ℝ] (Realization.H semicircle →L[ℝ] Realization.H semicircle)}
    [SeparableSpace (LinearMap.range L)]
    (hM : F.MomentBounds l u L) (hl : l ≤ atTop) (hp : Tendsto seq.p atTop l)
    {β₀ β₁ : ℝ}
    (hmatch : CliqueFrameMatching seq F L (Realization.Z semicircle)
      (Realization.Xlift semicircle) (Realization.B₀lift semicircle)
      Realization.semiweightB β₀ β₁) : False := by
  have : IsProbabilityMeasure (ν.map (fun v => v 0)) := isProbabilityMeasure_marginal0 ν
  have hfaces := limit_exchangeableFaces seq hν (integral_marginal0_bcf ν)
  have hlaw := limit_cliqueFaceLaw_fourthMoment seq hν (integral_marginal0_bcf ν)
    (by norm_num) hratio
  obtain ⟨ρ, _, _, hpos, hid⟩ :=
    exists_state_with_face_identities_of_cliqueFrameMatching seq hν (integral_marginal0_bcf ν)
      hratio hM hl hp hmatch
  exact Realization.semiweight_two_projections_contradiction
    (ρ := ρ.toLinearMap) hpos hlaw hfaces hid

/-- End-to-end Row 9 (`0.65785`) contradiction directly from a finite-field clique sequence,
a weak-limit five-face measure, `MomentBounds`, and `CliqueFrameMatching` on the cubic
comparison space. -/
theorem row9_contradiction_of_cliqueSeq
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    (seq : PrimeCliqueSeq) {ν : Measure (Fin 5 → ℝ)} [IsProbabilityMeasure ν]
    (hν : seq.WeaklyConvergesTo ν)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
      atTop (𝓝 (65785 / 100000)))
    {F : MatrixFrames P} {l : Filter ℕ} {u : P}
    {L : P →ₗ[ℝ] (Realization.H cubicLaw →L[ℝ] Realization.H cubicLaw)}
    [SeparableSpace (LinearMap.range L)]
    (hM : F.MomentBounds l u L) (hl : l ≤ atTop) (hp : Tendsto seq.p atTop l)
    {β₀ β₁ : ℝ}
    (hmatch : CliqueFrameMatching seq F L (Realization.Z cubicLaw)
      (Realization.Xlift cubicLaw) (Realization.B₀lift cubicLaw)
      Realization.weightedB β₀ β₁) : False := by
  have : IsProbabilityMeasure (ν.map (fun v => v 0)) := isProbabilityMeasure_marginal0 ν
  have hfaces := limit_exchangeableFaces seq hν (integral_marginal0_bcf ν)
  have hlaw := limit_cliqueFaceLaw_fourthMoment seq hν (integral_marginal0_bcf ν)
    (by norm_num) hratio
  obtain ⟨ρ, _, _, hpos, hid⟩ :=
    exists_state_with_face_identities_of_cliqueFrameMatching seq hν (integral_marginal0_bcf ν)
      hratio hM hl hp hmatch
  exact Realization.weighted_two_projections_contradiction
    (ρ := ρ.toLinearMap) hpos hlaw hfaces hid

/-- End-to-end Row 11 (`0.63299`) contradiction stated with `ProbabilityMeasure` weak
convergence `Tendsto seq.fiveFaceProb atTop (𝓝 ν)`. -/
theorem row11_contradiction_of_weak_limit
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    (seq : PrimeCliqueSeq) {ν : ProbabilityMeasure (Fin 5 → ℝ)}
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν))
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
      atTop (𝓝 (63299 / 100000)))
    {F : MatrixFrames P} {l : Filter ℕ} {u : P}
    {L : P →ₗ[ℝ] (Realization.H semicircle →L[ℝ] Realization.H semicircle)}
    [SeparableSpace (LinearMap.range L)]
    (hM : F.MomentBounds l u L) (hl : l ≤ atTop) (hp : Tendsto seq.p atTop l)
    {β₀ β₁ : ℝ}
    (hmatch : CliqueFrameMatching seq F L (Realization.Z semicircle)
      (Realization.Xlift semicircle) (Realization.B₀lift semicircle)
      Realization.semiweightB β₀ β₁) : False :=
  row11_contradiction_of_cliqueSeq seq ((seq.weaklyConvergesTo_iff_tendsto ν).mpr hν)
    hratio hM hl hp hmatch

/-- End-to-end Row 9 (`0.65785`) contradiction stated with `ProbabilityMeasure` weak
convergence `Tendsto seq.fiveFaceProb atTop (𝓝 ν)`. -/
theorem row9_contradiction_of_weak_limit
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    (seq : PrimeCliqueSeq) {ν : ProbabilityMeasure (Fin 5 → ℝ)}
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν))
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
      atTop (𝓝 (65785 / 100000)))
    {F : MatrixFrames P} {l : Filter ℕ} {u : P}
    {L : P →ₗ[ℝ] (Realization.H cubicLaw →L[ℝ] Realization.H cubicLaw)}
    [SeparableSpace (LinearMap.range L)]
    (hM : F.MomentBounds l u L) (hl : l ≤ atTop) (hp : Tendsto seq.p atTop l)
    {β₀ β₁ : ℝ}
    (hmatch : CliqueFrameMatching seq F L (Realization.Z cubicLaw)
      (Realization.Xlift cubicLaw) (Realization.B₀lift cubicLaw)
      Realization.weightedB β₀ β₁) : False :=
  row9_contradiction_of_cliqueSeq seq ((seq.weaklyConvergesTo_iff_tendsto ν).mpr hν)
    hratio hM hl hp hmatch

/-- Row 11 (`0.63299`) contradiction supplying `CliqueFaceLaw` and `ExchangeableFaces` from
`seq : PrimeCliqueSeq` into `MatrixFrames.semiweight_two_projections_contradiction_of_frames`. -/
theorem row11_contradiction_of_cliqueSeq_faceLimits
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    (seq : PrimeCliqueSeq) {μ : Measure ℝ} {ν : Measure (Fin 5 → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : seq.WeaklyConvergesTo ν)
    (hμ : ∀ a : BoundedContinuousFunction ℝ ℝ, ∫ x, a x ∂μ = ∫ v, a (v 0) ∂ν)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
      atTop (𝓝 (63299 / 100000)))
    {F : MatrixFrames P} {l : Filter ℕ} [l.IsCountablyGenerated] [l.NeBot] {u : P}
    {L : P →ₗ[ℝ] (Realization.H semicircle →L[ℝ] Realization.H semicircle)}
    [SeparableSpace (LinearMap.range L)]
    (hM : F.MomentBounds l u L) (hl : l ≤ atTop)
    (hf : F.FaceLimits l L μ ν (63299 / 100000) (Realization.Z semicircle)
      (Realization.Xlift semicircle) (Realization.B₀lift semicircle)
      Realization.semiweightB) : False :=
  MatrixFrames.semiweight_two_projections_contradiction_of_frames hM hl
    (limit_cliqueFaceLaw_fourthMoment seq hν hμ (by norm_num) hratio)
    (limit_exchangeableFaces seq hν hμ) hf

/-- Row 9 (`0.65785`) contradiction supplying `CliqueFaceLaw` and `ExchangeableFaces` from
`seq : PrimeCliqueSeq` into `MatrixFrames.weighted_two_projections_contradiction_of_frames`. -/
theorem row9_contradiction_of_cliqueSeq_faceLimits
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    (seq : PrimeCliqueSeq) {μ : Measure ℝ} {ν : Measure (Fin 5 → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : seq.WeaklyConvergesTo ν)
    (hμ : ∀ a : BoundedContinuousFunction ℝ ℝ, ∫ x, a x ∂μ = ∫ v, a (v 0) ∂ν)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ))
      atTop (𝓝 (65785 / 100000)))
    {F : MatrixFrames P} {l : Filter ℕ} [l.IsCountablyGenerated] [l.NeBot] {u : P}
    {L : P →ₗ[ℝ] (Realization.H cubicLaw →L[ℝ] Realization.H cubicLaw)}
    [SeparableSpace (LinearMap.range L)]
    (hM : F.MomentBounds l u L) (hl : l ≤ atTop)
    (hf : F.FaceLimits l L μ ν (65785 / 100000) (Realization.Z cubicLaw)
      (Realization.Xlift cubicLaw) (Realization.B₀lift cubicLaw)
      Realization.weightedB) : False :=
  MatrixFrames.weighted_two_projections_contradiction_of_frames hM hl
    (limit_cliqueFaceLaw_fourthMoment seq hν hμ (by norm_num) hratio)
    (limit_exchangeableFaces seq hν hμ) hf

end Contradictions

end Row9And11Bridge

end Paley.FreeProb.FiveFaceCliqueBridge
