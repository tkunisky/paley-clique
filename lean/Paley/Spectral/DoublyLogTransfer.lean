/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity

/-!
# Chebyshev Tail Bounds and Doubly-Logarithmic Moment Transfer (`prop:transfer`)

Proves the deterministic Chebyshev-polynomial eigenvalue tail bound and its doubly-logarithmic
asymptotic form (`prop:transfer`):
- `chebyshev_T_eval_cos` and `chebyshev_T_eval_cosh`: evaluation of `Polynomial.Chebyshev.T ℝ n`
 at `cos θ` and `cosh θ`, giving `|T_n(x)| ≤ 1` on `[-1, 1]` and `T_n(x) ≥ exp(n θ) / 2` for
 `x ≥ cosh θ`.
- `polyL1Norm`: coefficient `ℓ¹`-norm on `ℝ[X]` (subadditive and submultiplicative), bounding
 `polyL1Norm (T_n ∘ affine)` by `(2 + 2 (1 + |m|) / R)^n`.
- `chebyshev_moment_tail_bound`: deterministic finite-`n` tail bound on `|{i | λ i ≥ h}| / N`
 from moment accuracy `ε` up to degree `2 n`.
- `doublyLog_moment_transfer`: Proposition `prop:transfer` — moment accuracy
 `p^{-1/2} exp(C (1 + j)^A)` up to `j ≤ K log log p` implies eigenvalue fraction above `h > e`
 is `o(1 / log p)`.
-/

public section

namespace Paley.Spectral

open Finset Polynomial Filter

/-! ### Part 1: Chebyshev polynomial evaluation and coefficient `ℓ¹`-norm -/

/-- Evaluation of Chebyshev polynomials at `Real.cos θ`: `T_n(cos θ) = cos (n θ)`. -/
lemma chebyshev_T_eval_cos (n : ℕ) (θ : ℝ) :
    (Chebyshev.T ℝ (n : ℤ)).eval (Real.cos θ) = Real.cos (n * θ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Chebyshev.T_zero]
    | 1 => simp [Chebyshev.T_one]
    | k + 2 =>
      have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      rw [hcast, Chebyshev.T_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
      have ih1 : (Chebyshev.T ℝ ((k : ℤ) + 1)).eval (Real.cos θ) = Real.cos ((k + 1 : ℕ) * θ) := by
        simpa [Nat.cast_add, Nat.cast_one] using ih (k + 1) (by omega)
      have ih0 : (Chebyshev.T ℝ (k : ℤ)).eval (Real.cos θ) = Real.cos ((k : ℕ) * θ) :=
        ih k (by omega)
      rw [ih1, ih0]
      have hcos : Real.cos ((k + 2 : ℕ) * θ) + Real.cos ((k : ℕ) * θ) =
          2 * Real.cos ((k + 1 : ℕ) * θ) * Real.cos θ := by
        have h1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        have h2 : ((k : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      linarith

/-- Evaluation of Chebyshev polynomials at `Real.cosh θ`: `T_n(cosh θ) = cosh (n θ)`. -/
lemma chebyshev_T_eval_cosh (n : ℕ) (θ : ℝ) :
    (Chebyshev.T ℝ (n : ℤ)).eval (Real.cosh θ) = Real.cosh (n * θ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Chebyshev.T_zero]
    | 1 => simp [Chebyshev.T_one]
    | k + 2 =>
      have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      rw [hcast, Chebyshev.T_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
      have ih1 : (Chebyshev.T ℝ ((k : ℤ) + 1)).eval (Real.cosh θ) =
          Real.cosh ((k + 1 : ℕ) * θ) := by
        simpa [Nat.cast_add, Nat.cast_one] using ih (k + 1) (by omega)
      have ih0 : (Chebyshev.T ℝ (k : ℤ)).eval (Real.cosh θ) = Real.cosh ((k : ℕ) * θ) :=
        ih k (by omega)
      rw [ih1, ih0]
      have hcosh : Real.cosh ((k + 2 : ℕ) * θ) + Real.cosh ((k : ℕ) * θ) =
          2 * Real.cosh ((k + 1 : ℕ) * θ) * Real.cosh θ := by
        have h1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        have h2 : ((k : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        rw [h1, h2, Real.cosh_add, Real.cosh_sub]
        ring
      linarith

/-- On `[-1, 1]`, `|T_n(x)| ≤ 1`. -/
lemma abs_chebyshev_T_eval_le_one (n : ℕ) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    |(Chebyshev.T ℝ (n : ℤ)).eval x| ≤ 1 := by
  rw [← Real.cos_arccos hx1 hx2, chebyshev_T_eval_cos]
  exact Real.abs_cos_le_one _

/-- For `1 ≤ x`, `T_n` is monotone nondecreasing on `[1, ∞)` and satisfies
`T_n(x) ≥ exp(n * θ) / 2` whenever `x ≥ cosh θ` with `0 ≤ θ`. -/
lemma chebyshev_T_eval_ge_half_exp (n : ℕ) {x θ : ℝ} (hθ : 0 ≤ θ) (hx : Real.cosh θ ≤ x) :
    Real.exp (n * θ) / 2 ≤ (Chebyshev.T ℝ (n : ℤ)).eval x := by
  have h1 : 1 ≤ Real.cosh θ := by
    rw [Real.cosh_eq]
    have h1a := Real.add_one_le_exp θ
    have h1b := Real.add_one_le_exp (-θ)
    linarith
  have hx1 : 1 ≤ x := le_trans h1 hx
  let t : ℝ := Real.log (x + Real.sqrt (x ^ 2 - 1))
  have hsq : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hsqrt_ge : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
  have hsum_pos : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith
  have hprod : (x + Real.sqrt (x ^ 2 - 1)) * (x - Real.sqrt (x ^ 2 - 1)) = 1 := by
    have : x ^ 2 - (Real.sqrt (x ^ 2 - 1)) ^ 2 = 1 := by
      rw [Real.sq_sqrt hsq]; ring
    linarith
  have hinv : (x + Real.sqrt (x ^ 2 - 1))⁻¹ = x - Real.sqrt (x ^ 2 - 1) :=
    (eq_inv_of_mul_eq_one_right hprod).symm
  have hcosh_t : Real.cosh t = x := by
    rw [Real.cosh_eq, Real.exp_log hsum_pos, Real.exp_neg, Real.exp_log hsum_pos, hinv]
    ring
  have ht_ge : θ ≤ t := by
    have hexp_le : Real.exp θ ≤ x + Real.sqrt (x ^ 2 - 1) := by
      have hsh : 0 ≤ Real.sinh θ := by
        rw [Real.sinh_eq]
        have : Real.exp (-θ) ≤ Real.exp θ := Real.exp_le_exp.mpr (by linarith)
        linarith
      have hsh_sq : (Real.sinh θ) ^ 2 ≤ x ^ 2 - 1 := by
        have hch2 := Real.cosh_sq_sub_sinh_sq θ
        nlinarith
      have hsh_le : Real.sinh θ ≤ Real.sqrt (x ^ 2 - 1) := by
        rw [← Real.sqrt_sq hsh]
        exact Real.sqrt_le_sqrt hsh_sq
      have hexp : Real.exp θ = Real.cosh θ + Real.sinh θ := by
        rw [Real.cosh_eq, Real.sinh_eq]; ring
      linarith
    rw [← Real.log_exp θ]
    exact Real.log_le_log (Real.exp_pos θ) hexp_le
  rw [← hcosh_t, chebyshev_T_eval_cosh, Real.cosh_eq]
  have hnt : (n : ℝ) * θ ≤ (n : ℝ) * t := mul_le_mul_of_nonneg_left ht_ge (Nat.cast_nonneg n)
  have hexp_mono : Real.exp ((n : ℝ) * θ) ≤ Real.exp ((n : ℝ) * t) := Real.exp_le_exp.mpr hnt
  have hpos : 0 < Real.exp (-((n : ℝ) * t)) := Real.exp_pos _
  linarith

/-- Coefficient `ℓ¹`-norm of a real polynomial `f ∈ ℝ[X]`. -/
noncomputable def polyL1Norm (f : ℝ[X]) : ℝ :=
  ∑ j ∈ f.support, |f.coeff j|

lemma polyL1Norm_eq_sum_range (f : ℝ[X]) {N : ℕ} (hN : f.natDegree < N) :
    polyL1Norm f = ∑ j ∈ Finset.range N, |f.coeff j| := by
  rw [polyL1Norm]
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    rw [Finset.mem_range]
    have hle := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  · intro j _ hnot
    simp [Polynomial.notMem_support_iff.mp hnot]

lemma polyL1Norm_nonneg (f : ℝ[X]) : 0 ≤ polyL1Norm f :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma polyL1Norm_zero : polyL1Norm 0 = 0 := by simp [polyL1Norm]

lemma polyL1Norm_one : polyL1Norm 1 = 1 := by
  rw [polyL1Norm_eq_sum_range 1 (by simp : (1 : ℝ[X]).natDegree < 1)]
  simp

lemma polyL1Norm_C (a : ℝ) : polyL1Norm (Polynomial.C a) = |a| := by
  rw [polyL1Norm_eq_sum_range (Polynomial.C a) (by simp : (Polynomial.C a).natDegree < 1)]
  simp

lemma polyL1Norm_X : polyL1Norm Polynomial.X = 1 := by
  rw [polyL1Norm_eq_sum_range Polynomial.X (by simp : (Polynomial.X : ℝ[X]).natDegree < 2)]
  simp [Finset.sum_range_succ]

lemma polyL1Norm_neg (f : ℝ[X]) : polyL1Norm (-f) = polyL1Norm f := by
  simp [polyL1Norm, Polynomial.support_neg]

lemma polyL1Norm_add_le (f g : ℝ[X]) : polyL1Norm (f + g) ≤ polyL1Norm f + polyL1Norm g := by
  let N := max (max f.natDegree g.natDegree) (f + g).natDegree + 1
  have h1 : (f + g).natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  have h2 : f.natDegree < N := Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_left _ _))
  have h3 : g.natDegree < N := Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_left _ _))
  rw [polyL1Norm_eq_sum_range (f + g) h1,
    polyL1Norm_eq_sum_range f h2, polyL1Norm_eq_sum_range g h3,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [Polynomial.coeff_add]
  exact abs_add_le _ _

lemma polyL1Norm_sub_le (f g : ℝ[X]) : polyL1Norm (f - g) ≤ polyL1Norm f + polyL1Norm g := by
  rw [sub_eq_add_neg, ← polyL1Norm_neg g]
  exact polyL1Norm_add_le f (-g)

lemma polyL1Norm_mul_le (f g : ℝ[X]) : polyL1Norm (f * g) ≤ polyL1Norm f * polyL1Norm g := by
  let N := f.natDegree + g.natDegree + 1
  have hfg : (f * g).natDegree < N :=
    Nat.lt_succ_of_le (Polynomial.natDegree_mul_le (p := f) (q := g))
  have hfN : f.natDegree < N := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  have hgN : g.natDegree < N := Nat.lt_succ_of_le (Nat.le_add_left _ _)
  rw [polyL1Norm_eq_sum_range (f * g) hfg,
    polyL1Norm_eq_sum_range f hfN, polyL1Norm_eq_sum_range g hgN]
  calc ∑ j ∈ Finset.range N, |(f * g).coeff j|
      = ∑ j ∈ Finset.range N, |∑ p ∈ Finset.antidiagonal j, f.coeff p.1 * g.coeff p.2| := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Polynomial.coeff_mul]
    _ ≤ ∑ j ∈ Finset.range N, ∑ p ∈ Finset.antidiagonal j, |f.coeff p.1| * |g.coeff p.2| := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl (fun p _ => abs_mul _ _)
    _ ≤ ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, |f.coeff a| * |g.coeff b| := by
          rw [← Finset.sum_product']
          have hsub : (Finset.range N).biUnion Finset.antidiagonal ⊆
              Finset.range N ×ˢ Finset.range N := by
            intro p hp
            rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpa⟩
            rw [Finset.mem_range] at hj
            rw [Finset.mem_antidiagonal] at hpa
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
            omega
          have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) Finset.antidiagonal := by
            intro j₁ _ j₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            rw [Finset.mem_antidiagonal] at hp1 hp2
            exact hne (hp1.symm.trans hp2)
          rw [← Finset.sum_biUnion hdisj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ a ∈ Finset.range N, |f.coeff a|) * (∑ b ∈ Finset.range N, |g.coeff b|) := by
          symm
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]

/-- `ℓ¹`-norm bound for composed Chebyshev polynomial `(T_n).comp L`:
`polyL1Norm ((T_n).comp L) ≤ (2 * polyL1Norm L + 1)^n`. -/
lemma polyL1Norm_chebyshev_comp_le (L : ℝ[X]) (n : ℕ) :
    polyL1Norm ((Chebyshev.T ℝ (n : ℤ)).comp L) ≤ (2 * polyL1Norm L + 1) ^ n := by
  have hB : 1 ≤ 2 * polyL1Norm L + 1 := by linarith [polyL1Norm_nonneg L]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [Nat.cast_zero, Chebyshev.T_zero, Polynomial.one_comp, polyL1Norm_one, pow_zero]
    | 1 =>
      rw [Nat.cast_one, Chebyshev.T_one, Polynomial.X_comp, pow_one]
      linarith [polyL1Norm_nonneg L]
    | k + 2 =>
      have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      rw [hcast, Chebyshev.T_add_two, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp]
      have ih1 : polyL1Norm ((Chebyshev.T ℝ ((k : ℤ) + 1)).comp L) ≤
          (2 * polyL1Norm L + 1) ^ (k + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using ih (k + 1) (by omega)
      have ih0 : polyL1Norm ((Chebyshev.T ℝ (k : ℤ)).comp L) ≤
          (2 * polyL1Norm L + 1) ^ k := ih k (by omega)
      have htwo : polyL1Norm ((2 : ℝ[X]) * L) ≤ 2 * polyL1Norm L := by
        have h2 : (2 : ℝ[X]) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
        rw [h2]
        refine (polyL1Norm_mul_le _ _).trans ?_
        rw [polyL1Norm_C, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc polyL1Norm ((2 * L) * (Chebyshev.T ℝ ((k : ℤ) + 1)).comp L -
              (Chebyshev.T ℝ (k : ℤ)).comp L)
          ≤ polyL1Norm ((2 * L) * (Chebyshev.T ℝ ((k : ℤ) + 1)).comp L) +
              polyL1Norm ((Chebyshev.T ℝ (k : ℤ)).comp L) := polyL1Norm_sub_le _ _
        _ ≤ polyL1Norm (2 * L) * polyL1Norm ((Chebyshev.T ℝ ((k : ℤ) + 1)).comp L) +
              polyL1Norm ((Chebyshev.T ℝ (k : ℤ)).comp L) :=
            add_le_add (polyL1Norm_mul_le _ _) le_rfl
        _ ≤ (2 * polyL1Norm L) * (2 * polyL1Norm L + 1) ^ (k + 1) +
              (2 * polyL1Norm L + 1) ^ k := by
            have hnn1 : 0 ≤ polyL1Norm ((Chebyshev.T ℝ ((k : ℤ) + 1)).comp L) :=
              polyL1Norm_nonneg _
            have hnn2 : 0 ≤ 2 * polyL1Norm L := by linarith [polyL1Norm_nonneg L]
            nlinarith
        _ ≤ (2 * polyL1Norm L) * (2 * polyL1Norm L + 1) ^ (k + 1) +
              1 * (2 * polyL1Norm L + 1) ^ (k + 1) := by
            have hpow : (2 * polyL1Norm L + 1) ^ k ≤ (2 * polyL1Norm L + 1) ^ (k + 1) := by
              rw [pow_succ]
              nlinarith [pow_nonneg (by linarith : 0 ≤ 2 * polyL1Norm L + 1) k]
            linarith
        _ = (2 * polyL1Norm L + 1) ^ (k + 2) := by ring

/-! ### Part 2: Deterministic Chebyshev tail bound and `prop:transfer` -/

/-- **Deterministic finite-degree Chebyshev tail bound**:
given eigenvalues `λ : Fin N → ℝ` (`0 < N`), an interval `[l, e]` (`l < e`) with midpoint
`m = (l + e) / 2` and half-width `R = (e - l) / 2`, a threshold `h > e` with
`cosh θ = (h - m) / R` (`0 < θ`), and a reference moment sequence `M : ℕ → ℝ` (`M 0 = 1`)
whose polynomial expectation of `P_n(x) = T_n((x - m) / R)^2` is at most `1`:
if every moment `1 ≤ j ≤ 2 n` differs by at most `ε ≥ 0`, then
`|{i | h ≤ λ i}| / N ≤ 4 exp(-2 n θ) * (1 + ε * (2 * (1 + |m|) / R + 1)^(2 n))`. -/
theorem chebyshev_moment_tail_bound {N : ℕ} (hN : 0 < N) (ev : Fin N → ℝ)
    {l e h θ ε : ℝ} (hle : l < e) (hθ : 0 < θ)
    (hcosh : Real.cosh θ = (h - (l + e) / 2) / ((e - l) / 2))
    (hε : 0 ≤ ε) (n : ℕ) (M : ℕ → ℝ) (hM0 : M 0 = 1)
    (hM_poly :
      let m := (l + e) / 2
      let R := (e - l) / 2
      let L : ℝ[X] := Polynomial.C (1 / R) * (Polynomial.X - Polynomial.C m)
      let P : ℝ[X] := ((Chebyshev.T ℝ (n : ℤ)).comp L) ^ 2
      ∑ j ∈ Finset.range (2 * n + 1), P.coeff j * M j ≤ 1)
    (hmom : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * n →
      |(∑ i : Fin N, (ev i) ^ j) / (N : ℝ) - M j| ≤ ε) :
    let m := (l + e) / 2
    let R := (e - l) / 2
    (((Finset.univ.filter (fun i : Fin N => h ≤ ev i)).card : ℝ) / (N : ℝ)) ≤
      4 * Real.exp (-(2 * (n : ℝ) * θ)) *
        (1 + ε * (2 * ((1 + |m|) / R) + 1) ^ (2 * n)) := by
  classical
  dsimp only
  set m := (l + e) / 2
  set R := (e - l) / 2
  have hRpos : 0 < R := by simp only [R]; linarith
  let L : ℝ[X] := Polynomial.C (1 / R) * (Polynomial.X - Polynomial.C m)
  let Q : ℝ[X] := (Chebyshev.T ℝ (n : ℤ)).comp L
  let P : ℝ[X] := Q ^ 2
  have hLdeg : L.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp
  have hQdeg : Q.natDegree ≤ n := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    rw [Chebyshev.natDegree_T]
    simp only [Int.natAbs_natCast]
    nlinarith
  have hPdeg : P.natDegree ≤ 2 * n := by
    have h1 : (Q ^ 2).natDegree ≤ 2 * Q.natDegree := Polynomial.natDegree_pow_le
    exact h1.trans (Nat.mul_le_mul_left 2 hQdeg)
  have hLnorm : polyL1Norm L ≤ (1 + |m|) / R := by
    have h1 : polyL1Norm (Polynomial.X - Polynomial.C m) ≤ 1 + |m| := by
      refine (polyL1Norm_sub_le _ _).trans ?_
      rw [polyL1Norm_X, polyL1Norm_C]
    calc polyL1Norm L ≤ polyL1Norm (Polynomial.C (1 / R)) *
            polyL1Norm (Polynomial.X - Polynomial.C m) := polyL1Norm_mul_le _ _
      _ = |1 / R| * polyL1Norm (Polynomial.X - Polynomial.C m) := by rw [polyL1Norm_C]
      _ = (1 / R) * polyL1Norm (Polynomial.X - Polynomial.C m) := by
            rw [abs_of_pos (one_div_pos.mpr hRpos)]
      _ ≤ (1 / R) * (1 + |m|) := mul_le_mul_of_nonneg_left h1 (le_of_lt (one_div_pos.mpr hRpos))
      _ = (1 + |m|) / R := by ring
  have hPnorm : polyL1Norm P ≤ (2 * ((1 + |m|) / R) + 1) ^ (2 * n) := by
    have hQnorm : polyL1Norm Q ≤ (2 * ((1 + |m|) / R) + 1) ^ n := by
      refine (polyL1Norm_chebyshev_comp_le L n).trans ?_
      exact pow_le_pow_left₀ (by linarith [polyL1Norm_nonneg L]) (by linarith) n
    calc polyL1Norm P = polyL1Norm (Q * Q) := by simp [P, sq]
      _ ≤ polyL1Norm Q * polyL1Norm Q := polyL1Norm_mul_le Q Q
      _ ≤ (2 * ((1 + |m|) / R) + 1) ^ n * (2 * ((1 + |m|) / R) + 1) ^ n :=
          mul_le_mul hQnorm hQnorm (polyL1Norm_nonneg Q)
            (pow_nonneg (by positivity) n)
      _ = (2 * ((1 + |m|) / R) + 1) ^ (2 * n) := by rw [← pow_add]; congr 1; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hemp : (∑ i : Fin N, P.eval (ev i)) / (N : ℝ) =
      ∑ j ∈ Finset.range (2 * n + 1), P.coeff j * ((∑ i : Fin N, (ev i) ^ j) / (N : ℝ)) := by
    have heval : ∀ x : ℝ, P.eval x = ∑ j ∈ Finset.range (2 * n + 1), P.coeff j * x ^ j := by
      intro x
      exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg) x
    simp_rw [heval]
    rw [Finset.sum_comm]
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hdiff_le : (∑ i : Fin N, P.eval (ev i)) / (N : ℝ) -
      ∑ j ∈ Finset.range (2 * n + 1), P.coeff j * M j ≤ ε * polyL1Norm P := by
    rw [hemp, ← Finset.sum_sub_distrib, polyL1Norm_eq_sum_range P (Nat.lt_succ_of_le hPdeg),
      Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    rw [← mul_sub]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, div_self (ne_of_gt hNpos), hM0, sub_self, mul_zero]
      exact mul_nonneg hε (abs_nonneg _)
    · have h1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have h2 : j ≤ 2 * n := by omega
      calc P.coeff j * ((∑ i : Fin N, (ev i) ^ j) / (N : ℝ) - M j)
          ≤ |P.coeff j * ((∑ i : Fin N, (ev i) ^ j) / (N : ℝ) - M j)| := le_abs_self _
        _ = |P.coeff j| * |(∑ i : Fin N, (ev i) ^ j) / (N : ℝ) - M j| := abs_mul _ _
        _ ≤ |P.coeff j| * ε := mul_le_mul_of_nonneg_left (hmom j h1 h2) (abs_nonneg _)
        _ = ε * |P.coeff j| := mul_comm _ _
  have hemp_ub : (∑ i : Fin N, P.eval (ev i)) / (N : ℝ) ≤
      1 + ε * (2 * ((1 + |m|) / R) + 1) ^ (2 * n) := by
    have h1 : (∑ i : Fin N, P.eval (ev i)) / (N : ℝ) ≤ 1 + ε * polyL1Norm P := by
      linarith [hM_poly, hdiff_le]
    have h2 : ε * polyL1Norm P ≤ ε * (2 * ((1 + |m|) / R) + 1) ^ (2 * n) :=
      mul_le_mul_of_nonneg_left hPnorm hε
    linarith
  have hP_nonneg : ∀ x : ℝ, 0 ≤ P.eval x := fun x => by
    simp only [P, Polynomial.eval_pow]; exact sq_nonneg _
  have hP_tail : ∀ x : ℝ, h ≤ x → Real.exp (2 * (n : ℝ) * θ) / 4 ≤ P.eval x := by
    intro x hx
    have hLx : Real.cosh θ ≤ L.eval x := by
      have hL_eval : L.eval x = (x - m) / R := by
        simp only [L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_X]
        ring
      rw [hL_eval, hcosh]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hRpos)
    have hQx : Real.exp ((n : ℝ) * θ) / 2 ≤ Q.eval x := by
      rw [Polynomial.eval_comp]
      exact chebyshev_T_eval_ge_half_exp n (le_of_lt hθ) hLx
    have hexp_pos : 0 ≤ Real.exp ((n : ℝ) * θ) / 2 := by positivity
    have hsq : (Real.exp ((n : ℝ) * θ) / 2) ^ 2 ≤ (Q.eval x) ^ 2 :=
      pow_le_pow_left₀ hexp_pos hQx 2
    have hsq_eq : (Real.exp ((n : ℝ) * θ) / 2) ^ 2 = Real.exp (2 * (n : ℝ) * θ) / 4 := by
      rw [div_pow, ← Real.exp_natCast_mul]
      norm_num
      ring_nf
    simpa [P, Polynomial.eval_pow, hsq_eq] using hsq
  let S := Finset.univ.filter (fun i : Fin N => h ≤ ev i)
  have hmarkov : (S.card : ℝ) * (Real.exp (2 * (n : ℝ) * θ) / 4) ≤ ∑ i : Fin N, P.eval (ev i) := by
    calc (S.card : ℝ) * (Real.exp (2 * (n : ℝ) * θ) / 4)
        = ∑ _i ∈ S, (Real.exp (2 * (n : ℝ) * θ) / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, P.eval (ev i) :=
          Finset.sum_le_sum (fun i hi => hP_tail (ev i) (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i ∈ Finset.univ, P.eval (ev i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hP_nonneg _)
  have hdiv : ((S.card : ℝ) / (N : ℝ)) * (Real.exp (2 * (n : ℝ) * θ) / 4) ≤
      1 + ε * (2 * ((1 + |m|) / R) + 1) ^ (2 * n) := by
    calc ((S.card : ℝ) / (N : ℝ)) * (Real.exp (2 * (n : ℝ) * θ) / 4)
        = ((S.card : ℝ) * (Real.exp (2 * (n : ℝ) * θ) / 4)) / (N : ℝ) := by ring
      _ ≤ (∑ i : Fin N, P.eval (ev i)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hmarkov (le_of_lt hNpos)
      _ ≤ 1 + ε * (2 * ((1 + |m|) / R) + 1) ^ (2 * n) := hemp_ub
  have hmul_pos : 0 < 4 * Real.exp (-(2 * (n : ℝ) * θ)) := by positivity
  have hcancel : (Real.exp (2 * (n : ℝ) * θ) / 4) * (4 * Real.exp (-(2 * (n : ℝ) * θ))) = 1 := by
    have : Real.exp (2 * (n : ℝ) * θ) * Real.exp (-(2 * (n : ℝ) * θ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [show (Real.exp (2 * (n : ℝ) * θ) / 4) * (4 * Real.exp (-(2 * (n : ℝ) * θ))) =
      Real.exp (2 * (n : ℝ) * θ) * Real.exp (-(2 * (n : ℝ) * θ)) by ring]
  calc ((S.card : ℝ) / (N : ℝ))
      = ((S.card : ℝ) / (N : ℝ)) * (Real.exp (2 * (n : ℝ) * θ) / 4) *
          (4 * Real.exp (-(2 * (n : ℝ) * θ))) := by rw [mul_assoc, hcancel, mul_one]
    _ ≤ (1 + ε * (2 * ((1 + |m|) / R) + 1) ^ (2 * n)) * (4 * Real.exp (-(2 * (n : ℝ) * θ))) :=
        mul_le_mul_of_nonneg_right hdiv (le_of_lt hmul_pos)
    _ = 4 * Real.exp (-(2 * (n : ℝ) * θ)) *
          (1 + ε * (2 * ((1 + |m|) / R) + 1) ^ (2 * n)) := by ring

/-- Auxiliary bound: for `u = log p` large enough and `2 n ≤ K log u`, the moment-error factor
`p^(-1/2) * exp (C * (1 + 2 n)^A) * B^(2 n)` is at most `1`. -/
private lemma doublyLog_err_le_one {C A K B u p : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hK : 0 < K)
    (hB : 1 < B) (hp : 0 < p) (hu_eq : u = Real.log p)
    (hpu : max 16 ((4 * (C * (1 + K / (1 / (2 * (A + 1)))) ^ A +
      Real.log B * (1 + K / (1 / (2 * (A + 1))))) + 1) ^ 2) ≤ u)
    {n : ℕ} (h2n_le : (2 * n : ℝ) ≤ K * Real.log u) :
    (p ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (2 * n : ℝ)) ^ A)) * B ^ (2 * n) ≤ 1 := by
  set δ := 1 / (2 * (A + 1))
  have hδ_pos : 0 < δ := by positivity
  set D₁ := 1 + K / δ
  have hD₁_pos : 0 < D₁ := by positivity
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB
  set M_const := C * D₁ ^ A + Real.log B * D₁
  have hM_nonneg : 0 ≤ M_const := by positivity
  have hu16 : 16 ≤ u := le_trans (le_max_left _ _) hpu
  have hu_pos : 0 < u := by linarith
  have hu_ge1 : 1 ≤ u := by linarith
  have huδ_ge1 : 1 ≤ u ^ δ := Real.one_le_rpow hu_ge1 (le_of_lt hδ_pos)
  have hlog_le_rpow : Real.log u ≤ u ^ δ / δ := by
    have h1 : Real.log (u ^ δ) ≤ u ^ δ := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos δ)]
    rw [Real.log_rpow hu_pos] at h1
    exact (le_div_iff₀' hδ_pos).mpr h1
  have h1_2n_le : 1 + (2 * n : ℝ) ≤ D₁ * u ^ δ := by
    calc 1 + (2 * n : ℝ) ≤ 1 + K * Real.log u := by linarith
      _ ≤ 1 + K * (u ^ δ / δ) := by
          linarith [mul_le_mul_of_nonneg_left hlog_le_rpow (le_of_lt hK)]
      _ = 1 + (K / δ) * u ^ δ := by ring
      _ ≤ 1 * u ^ δ + (K / δ) * u ^ δ := by linarith
      _ = D₁ * u ^ δ := by simp only [D₁]; ring
  have hpowA : (1 + (2 * n : ℝ)) ^ A ≤ D₁ ^ A * u ^ (1 / 2 : ℝ) := by
    have h1 : (1 + (2 * n : ℝ)) ^ A ≤ (D₁ * u ^ δ) ^ A :=
      Real.rpow_le_rpow (by positivity) h1_2n_le hA
    rw [Real.mul_rpow (le_of_lt hD₁_pos) (by positivity),
      ← Real.rpow_mul (le_of_lt hu_pos)] at h1
    have hδA : δ * A ≤ 1 / 2 := by
      simp only [δ]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : u ^ (δ * A) ≤ u ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu_ge1 hδA
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hlin : (2 * n : ℝ) ≤ D₁ * u ^ (1 / 2 : ℝ) := by
    have hδ_le : δ ≤ 1 / 2 := by
      simp only [δ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h1 : u ^ δ ≤ u ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu_ge1 hδ_le
    calc (2 * n : ℝ) ≤ 1 + (2 * n : ℝ) := by linarith
      _ ≤ D₁ * u ^ δ := h1_2n_le
      _ ≤ D₁ * u ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left h1 (le_of_lt hD₁_pos)
  have hexp_le : C * (1 + (2 * n : ℝ)) ^ A + (2 * n : ℝ) * Real.log B ≤ u / 2 := by
    have hsqrt : u ^ (1 / 2 : ℝ) = Real.sqrt u := (Real.sqrt_eq_rpow u).symm
    have h1 : C * (1 + (2 * n : ℝ)) ^ A + (2 * n : ℝ) * Real.log B ≤
        M_const * Real.sqrt u := by
      rw [← hsqrt]
      have ha := mul_le_mul_of_nonneg_left hpowA hC
      have hb := mul_le_mul_of_nonneg_left hlin (le_of_lt hlogB_pos)
      simp only [M_const]
      linarith
    have h2 : 4 * M_const ≤ Real.sqrt u := by
      have hsq : (4 * M_const + 1) ^ 2 ≤ u := le_trans (le_max_right _ _) hpu
      have hle_rt : 4 * M_const + 1 ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * M_const + 1)]
        exact Real.sqrt_le_sqrt hsq
      linarith
    have h3 : M_const * Real.sqrt u ≤ u / 4 := by
      have hsq_u : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (le_of_lt hu_pos)
      nlinarith [Real.sqrt_nonneg u]
    linarith
  have hBpow : B ^ (2 * n) = Real.exp ((2 * n : ℝ) * Real.log B) := by
    rw [← Real.rpow_natCast B (2 * n), Real.rpow_def_of_pos (by linarith : 0 < B)]
    simp [mul_comm]
  have hprpow : p ^ (-(1 / 2 : ℝ)) = Real.exp (-(u / 2)) := by
    rw [Real.rpow_def_of_pos hp, ← hu_eq]
    congr 1; ring
  calc (p ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (2 * n : ℝ)) ^ A)) * B ^ (2 * n)
      = Real.exp (-(u / 2)) * Real.exp (C * (1 + (2 * n : ℝ)) ^ A) *
          Real.exp ((2 * n : ℝ) * Real.log B) := by rw [hprpow, hBpow]
    _ = Real.exp (-(u / 2) + (C * (1 + (2 * n : ℝ)) ^ A + (2 * n : ℝ) * Real.log B)) := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

/-- Transfer at doubly logarithmic degree (`prop:transfer`):
if a sequence of eigenvalue multisets `ev p : Fin (N p) → ℝ` has normalized moments within
`p^(-1/2) * exp (C * (1 + j)^A)` of a moment sequence `M` on `[l, e]` (meaning `M 0 = 1` and
every Chebyshev-square polynomial on `[l, e]` has `M`-expectation `≤ 1`) for all
`1 ≤ j ≤ K * log (log p)` (for every fixed `K > 0` and large `p`), then for every `h > e`,
the fraction of eigenvalues `≥ h` is `o(1 / log p)`. -/
theorem doublyLog_moment_transfer {l e h : ℝ} (hle : l < e) (heh : e < h)
    {M : ℕ → ℝ} (hM0 : M 0 = 1)
    (hM_cheb : ∀ n : ℕ,
      let m := (l + e) / 2
      let R := (e - l) / 2
      let L : ℝ[X] := Polynomial.C (1 / R) * (Polynomial.X - Polynomial.C m)
      let P : ℝ[X] := ((Chebyshev.T ℝ (n : ℤ)).comp L) ^ 2
      ∑ j ∈ Finset.range (2 * n + 1), P.coeff j * M j ≤ 1)
    {N : ℕ → ℕ} (ev : ∀ p, Fin (N p) → ℝ)
    (hN_pos : ∀ᶠ p : ℕ in Filter.atTop, 0 < N p)
    (hmom : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ p : ℕ in Filter.atTop,
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          |(∑ i : Fin (N p), (ev p i) ^ j) / (N p : ℝ) - M j| ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (j : ℝ)) ^ A)) :
    Filter.Tendsto
      (fun p : ℕ => Real.log (p : ℝ) *
        (((Finset.univ.filter (fun i : Fin (N p) => h ≤ ev p i)).card : ℝ) / (N p : ℝ)))
      Filter.atTop (nhds 0) := by
  set m := (l + e) / 2
  set R := (e - l) / 2
  have hRpos : 0 < R := by simp only [R]; linarith
  set y := (h - m) / R
  have hy1 : 1 < y := by
    simp only [y]
    rw [one_lt_div hRpos]
    simp only [m, R]
    linarith
  have hy_sq_pos : 0 < y ^ 2 - 1 := by nlinarith
  set s := Real.sqrt (y ^ 2 - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy_sq_pos
  have hs_sq : s ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (le_of_lt hy_sq_pos)
  set θ := Real.log (y + s)
  have hys_gt1 : 1 < y + s := by linarith
  have hθ_pos : 0 < θ := Real.log_pos hys_gt1
  have hcosh : Real.cosh θ = y := by
    rw [Real.cosh_eq, Real.exp_log (by linarith : 0 < y + s),
      Real.exp_neg, Real.exp_log (by linarith : 0 < y + s)]
    have hinv : (y + s)⁻¹ = y - s := by
      have hmul : (y + s) * (y - s) = 1 := by nlinarith [hs_sq]
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    rw [hinv]
    ring
  set K := 2 / θ
  have hK_pos : 0 < K := div_pos (by norm_num) hθ_pos
  rcases hmom K hK_pos with ⟨C, hC, A, hA, hmomK⟩
  set B := 2 * ((1 + |m|) / R) + 1
  have hB_gt1 : 1 < B := by
    have : 0 < (1 + |m|) / R := div_pos (by positivity) hRpos
    linarith
  set δ := 1 / (2 * (A + 1))
  set D₁ := 1 + K / δ
  set M_const := C * D₁ ^ A + Real.log B * D₁
  -- Threshold `U₀` so that for `u = log p ≥ U₀`, the moment error times `B^(2n)` is `≤ 1`.
  set U₀ := max 16 ((4 * M_const + 1) ^ 2)
  have hU₀_pos : 0 < U₀ := by positivity
  have hlog_tendsto : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_u : ∀ᶠ p : ℕ in Filter.atTop, U₀ ≤ Real.log (p : ℝ) :=
    hlog_tendsto.eventually (Filter.eventually_ge_atTop U₀)
  have hupper : ∀ᶠ p : ℕ in Filter.atTop,
      Real.log (p : ℝ) *
          (((Finset.univ.filter (fun i : Fin (N p) => h ≤ ev p i)).card : ℝ) / (N p : ℝ)) ≤
        8 * Real.exp (2 * θ) / Real.log (p : ℝ) := by
    filter_upwards [hN_pos, hmomK, hev_u] with p hpN hpmom hpu
    set u := Real.log (p : ℝ)
    have hu16 : 16 ≤ u := le_trans (le_max_left _ _) hpu
    have hu_pos : 0 < u := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      by_contra hle0
      push Not at hle0
      have hp0 : (p : ℝ) = 0 := le_antisymm hle0 (Nat.cast_nonneg p)
      have : u = 0 := by simp [u, hp0]
      linarith
    have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
    set n : ℕ := Nat.floor ((K / 2) * Real.log u)
    have h2n_le : (2 * n : ℝ) ≤ K * Real.log u := by
      have hfl : (n : ℝ) ≤ (K / 2) * Real.log u := Nat.floor_le (by positivity)
      linarith
    have h2n_ge : K * Real.log u - 2 ≤ (2 * n : ℝ) := by
      have hlt : (K / 2) * Real.log u < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    set ε := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C * (1 + (2 * n : ℝ)) ^ A)
    have hε_nonneg : 0 ≤ ε := by positivity
    have hmom_n : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * n →
        |(∑ i : Fin (N p), (ev p i) ^ j) / (N p : ℝ) - M j| ≤ ε := by
      intro j hj1 hj2
      have hj_le_K : (j : ℝ) ≤ K * Real.log u := by
        have : (j : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast hj2
        linarith
      refine (hpmom j hj1 hj_le_K).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ hC
      have h1j : (1 + (j : ℝ)) ≤ 1 + (2 * n : ℝ) := by
        have : (j : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast hj2
        linarith
      exact Real.rpow_le_rpow (by positivity) h1j hA
    have hbound := chebyshev_moment_tail_bound hpN (ev p) hle hθ_pos hcosh hε_nonneg n M hM0
      (hM_cheb n) hmom_n
    -- Show `ε * B ^ (2 * n) ≤ 1`.
    have herr_le_one : ε * B ^ (2 * n) ≤ 1 :=
      doublyLog_err_le_one hC hA hK_pos hB_gt1 hp_pos rfl hpu h2n_le
    -- Show `exp (-(2 * n * θ)) ≤ exp (2 * θ) / u ^ 2`.
    have hexp_tail : Real.exp (-(2 * (n : ℝ) * θ)) ≤ Real.exp (2 * θ) / u ^ 2 := by
      have harg : -(2 * (n : ℝ) * θ) ≤ 2 * θ - 2 * Real.log u := by
        have hKθ : K * θ = 2 := by
          simp only [K]; exact div_mul_cancel₀ 2 (ne_of_gt hθ_pos)
        have h1 : (K * Real.log u - 2) * θ ≤ (2 * (n : ℝ)) * θ :=
          mul_le_mul_of_nonneg_right h2n_ge (le_of_lt hθ_pos)
        nlinarith [show (K * Real.log u - 2) * θ = (K * θ) * Real.log u - 2 * θ by ring, hKθ]
      calc Real.exp (-(2 * (n : ℝ) * θ))
          ≤ Real.exp (2 * θ - 2 * Real.log u) := Real.exp_le_exp.mpr harg
        _ = Real.exp (2 * θ) / Real.exp (2 * Real.log u) := Real.exp_sub _ _
        _ = Real.exp (2 * θ) / u ^ 2 := by
            congr 1
            rw [show (2 : ℝ) * Real.log u = ((2 : ℕ) : ℝ) * Real.log u by norm_num,
              Real.exp_natCast_mul, Real.exp_log hu_pos]
    -- Combine `hbound`, `herr_le_one`, and `hexp_tail`.
    have hfrac_le :
        (((Finset.univ.filter (fun i : Fin (N p) => h ≤ ev p i)).card : ℝ) / (N p : ℝ)) ≤
          8 * Real.exp (2 * θ) / u ^ 2 := by
      have h1 : 1 + ε * B ^ (2 * n) ≤ 2 := by linarith
      have h2 := mul_le_mul hexp_tail h1 (by positivity) (by positivity)
      calc (((Finset.univ.filter (fun i : Fin (N p) => h ≤ ev p i)).card : ℝ) / (N p : ℝ))
          ≤ 4 * Real.exp (-(2 * (n : ℝ) * θ)) * (1 + ε * B ^ (2 * n)) := by
              simpa [m, R, B] using hbound
        _ = 4 * (Real.exp (-(2 * (n : ℝ) * θ)) * (1 + ε * B ^ (2 * n))) := by ring
        _ ≤ 4 * ((Real.exp (2 * θ) / u ^ 2) * 2) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 8 * Real.exp (2 * θ) / u ^ 2 := by ring
    calc u * (((Finset.univ.filter (fun i : Fin (N p) => h ≤ ev p i)).card : ℝ) / (N p : ℝ))
        ≤ u * (8 * Real.exp (2 * θ) / u ^ 2) :=
            mul_le_mul_of_nonneg_left hfrac_le (le_of_lt hu_pos)
      _ = 8 * Real.exp (2 * θ) / u := by
            field_simp [ne_of_gt hu_pos]
  have hlower : ∀ᶠ p : ℕ in Filter.atTop,
      (0 : ℝ) ≤ Real.log (p : ℝ) *
        (((Finset.univ.filter (fun i : Fin (N p) => h ≤ ev p i)).card : ℝ) / (N p : ℝ)) := by
    filter_upwards [hev_u] with p hpu
    have hu_nonneg : 0 ≤ Real.log (p : ℝ) := le_trans (le_of_lt hU₀_pos) hpu
    positivity
  have htendsto_ub : Filter.Tendsto (fun p : ℕ => 8 * Real.exp (2 * θ) / Real.log (p : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htendsto_ub hlower hupper

end Paley.Spectral

end
