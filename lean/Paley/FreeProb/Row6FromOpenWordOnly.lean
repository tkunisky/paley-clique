/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row6AmalgArithmeticBridge
public import Paley.FreeProb.Row5FromOpenWordOnly
public import Paley.Higher.BernsteinMatrixCert
import Mathlib.Tactic

/-!
# Row 6 (`0.68030`, `thm:linear`) from `thm:open` and the model edge

(the manuscript lines 1420–1530).
`Row6AmalgArithmeticBridge.paleyCliqueConst_lt_68030_of_marginal_open_det_modelEdge` used
`lem:marginal` (`Mellin.MellinMarginalStmt`) and the non-retained deterministic paths
(`NonRetainedDetTraceStmt`) for the base, deterministic and Mellin marginals of the Row 5
symbolic system. `Row5FromOpenWordOnly` proves the base and deterministic marginals with no
hypothesis and the Mellin marginals from `thm:open` alone, so both inputs drop out of Row 6.

* Section 1 (`Comparison`): **`row6_moment_comparison_of_openWord`**, the word-by-word moment
 comparison of the Row 6 operator between the sine corner and `Row5AmalgAlg`, from
 `Rows6To23.OpenWordCancellationStmt` alone, with common budget
 `B₀ = 12 + C_Q(det) + C_Q(alt) + C_Q(mel)`.
* Section 2 (`Shift`): the shifted comparison `row6_shift_comparison_of_moment`, for any
 moment comparison.
* Section 3 (`Row6`): **`paleyCliqueConst_lt_68030_of_openWord_and_modelEdge`**.
* Section 4 (`Parameters`): the scalar data of the verification certificate as exact
 rationals, kernel-checked: `0 < b < 1`, `δ > 0`, the source scale is positive, the forcing
 margin `3 c² / 4 + λ c - z > 0` at `c = 0.6803`, and the sign pattern of the branch kernel
 coefficients. They agree with `row6B`, `row6Lam` and `row6Edge`.
* Section 5 (`Stiffness`): the `58 × 58` branch stiffness matrix of the certificate, at
 precision `10^12`, satisfies `K ⪰ 0.12 I` (`stiffness_sub_floor_posDef`), by strict
 diagonal dominance of `K - 0.12 I` checked with `decide +kernel`.

What is not proved here. `Row6ModelEdgeStmt` remains a hypothesis. Discharging it needs
(a) Test 1 of `lem:branch` at degree twenty, a `175 × 175` positivity test whose certified
lower bound in the verification certificate is only `5.3e-8`; (b) the fiber test of
`lem:edge` at `898` nodes, each a complex Hermitian `235 × 235` positivity test together with
a Cauchy-transform bound; and (c) a bridge from the tree inequalities to the corner moments of
`row6ModelOp` in `Row5AmalgAlg`. The formalized branch wiring (`Tree.ConcreteBranchWiring`)
is specific to the degree-eight separator of 22 coordinates, and no Lean file relates
`Row5AmalgAlg` to the four-involutions tree. Only the stiffness block of (a) is verified here.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row6FromOpenWordOnly

open Paley.FreeProb.AmalgamatedCentering Paley.FreeProb.Row5SineSpaceModel
open Paley.FreeProb.Row5SineDiagonalization Paley.FreeProb.Row5FiniteFieldChart
open Paley.FreeProb.Row5TrueSymbolicBridge Paley.FreeProb.Row5AmalgFreeProduct
open Paley.FreeProb.Row5ModelRealization Paley.FreeProb.Row5CenteringAndRule
open Paley.FreeProb.Rows6And8And10ChartBridge Paley.FreeProb.Row6AmalgArithmeticBridge
open Paley.FreeProb.Row5FromOpenWordOnly

/-! ## Section 1: moment comparison from `thm:open` alone -/

section Comparison

/-- **Moment comparison for Row 6 from `thm:open` alone.** The sine-corner moments of
`A₆ + λ X + Y₆` in `primeRow5TrueRealization` are within `C B^j / √p` of the moments of the same
polynomial in `Row5AmalgAlg`. Base marginals come from `abs_base_sub_le_unconditional`,
deterministic marginals from `abs_det_sub_le_unconditional`, Mellin marginals from
`abs_mel_sub_le_of_openWord`, and centered alternating words from `thm:open` through the
unconditional open-path lift. -/
theorem row6_moment_comparison_of_openWord (hopen : Rows6To23.OpenWordCancellationStmt) :
    ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ j : ℕ, |6 * sineCornerTrace p hp (row6Op (primeRow5TrueRealization p hp) ^ j) -
        6 * amalgTrace (row6Op row5AmalgTrueRealization ^ j)| ≤ C * B ^ j / Real.sqrt p := by
  have hCb := baseC_pos
  obtain ⟨Cd, CQd, hCd, hCQd, hd⟩ := abs_det_sub_le_unconditional
  obtain ⟨Cm, CQm, hCm, hCQm, hm⟩ := abs_mel_sub_le_of_openWord hopen
  obtain ⟨Ca, CQa, hCa, hCQa, ha⟩ := abs_trace_centeredWord_le
    (centeredAltWordStmt_of_openPathLift hopen
      Row5DetRuleAndCenterComplete.centeredOpenPathLiftStmt_unconditional)
  set B₀ : ℝ := 12 + CQd + CQa + CQm with hB₀
  set Cs : ℝ := baseC + Cm + Cd + Ca with hCs
  have h12B : (12 : ℝ) ≤ B₀ := by rw [hB₀]; linarith
  have hB1 : (1 : ℝ) ≤ B₀ := by linarith
  have hQd : CQd ≤ B₀ := by rw [hB₀]; linarith
  have hQa : CQa ≤ B₀ := by rw [hB₀]; linarith
  have hQm : CQm ≤ B₀ := by rw [hB₀]; linarith
  have hB7 : (1 : ℝ) ≤ 3000 * B₀ ^ 7 := by
    have := one_le_pow₀ (n := 7) hB1
    linarith
  have hCs0 : 0 < Cs := by rw [hCs]; positivity
  clear_value B₀ Cs
  refine ⟨36 * Cs, 3000 * B₀ ^ 7, by linarith, hB7, fun p _ hp hp13 j => ?_⟩
  set Rq := primeRow5TrueRealization p hp
  set Rm := row5AmalgTrueRealization
  set ε : ℝ := Cs * B₀ ^ (7 * j) / Real.sqrt p with hε
  have hε0 : 0 ≤ ε :=
    div_nonneg (mul_nonneg hCs0.le (pow_nonneg (by linarith) _)) (Real.sqrt_nonneg _)
  have hword : ∀ w : Fin j → Fin 3,
      |sineCornerTrace p hp (evalRaw Rq (row6SymList (List.ofFn w))) -
        amalgTrace (evalRaw Rm (row6SymList (List.ofFn w)))| ≤ 6 * 1000 ^ j * ε := by
    intro w
    set u := row6SymList (List.ofFn w)
    have hlen : u.length ≤ 3 * j := by
      simpa only [List.length_ofFn] using row6SymList_length_le (List.ofFn w)
    have hdeg : totalDeg row5TrueSymbolicSystem u ≤ 4 * j := by
      simpa only [List.length_ofFn] using row6SymList_totalDeg_le (List.ofFn w)
    have hcmp := abs_trace_sub_model_le_of_marginal_and_alt Rq (sineCornerTrace p hp)
      (sineCornerTrace_tracial p hp) Rm amalgTrace row5Amalg_tracial row5Amalg_hmod_single
      row5Amalg_hmod_free u hε0 hε0
      (fun k hk => by
        rw [amalgTrace_apply, row5Amalg_trace_evalB]
        have hk' : k ≤ 7 * j := (hk.trans hdeg).trans (by omega)
        exact (abs_base_sub_le_unconditional p hp hp13 k).trans
          (div_sqrt_le_of_pow_le p (by linarith) hCb.le (by norm_num) h12B hB1 hk'))
      (fun s g hg => by
        rw [amalgTrace_apply, row5Amalg_trace_evalG]
        cases s with
        | det =>
          have hg' : DetWord.deg g ≤ 7 * j := (hg.trans hdeg).trans (by omega)
          exact (hd p hp hp13 g).trans
            (div_sqrt_le_of_pow_le p (by linarith) hCd.le (by linarith) hQd hB1 hg')
        | mel =>
          have hg' : MelWord.deg g ≤ 7 * j := (hg.trans hdeg).trans (by omega)
          exact (hm p hp hp13 g).trans
            (div_sqrt_le_of_pow_le p (by linarith) hCm.le (by linarith) hQm hB1 hg'))
      (fun v hv hlv hdv => by
        have hn : v.length + totalDeg row5TrueSymbolicSystem v ≤ 7 * j := by omega
        exact (ha p hp hp13 v hv).trans
          (div_sqrt_le_of_pow_le p (by linarith) hCa.le (by linarith) hQa hB1 hn))
    refine hcmp.trans ?_
    have h10 : (10 : ℝ) ^ u.length ≤ 1000 ^ j := by
      calc (10 : ℝ) ^ u.length ≤ 10 ^ (3 * j) := pow_le_pow_right₀ (by norm_num) hlen
        _ = 1000 ^ j := by rw [pow_mul]; norm_num
    nlinarith
  rw [row6Op_pow, row6Op_pow, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ w : Fin j → Fin 3,
      |6 * sineCornerTrace p hp (((List.ofFn w).map row6Coeff).prod •
          evalRaw Rq (row6SymList (List.ofFn w))) -
        6 * amalgTrace (((List.ofFn w).map row6Coeff).prod •
          evalRaw Rm (row6SymList (List.ofFn w)))| ≤ 6 * (6 * 1000 ^ j * ε) := by
    intro w
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hc := abs_prod_row6Coeff_le_one (List.ofFn w)
    have hw := hword w
    have h0 : 0 ≤ |sineCornerTrace p hp (evalRaw Rq (row6SymList (List.ofFn w))) -
        amalgTrace (evalRaw Rm (row6SymList (List.ofFn w)))| := abs_nonneg _
    have hc0 := abs_nonneg ((List.ofFn w).map row6Coeff).prod
    nlinarith
  refine (Finset.sum_le_sum fun w _ => hterm w).trans_eq ?_
  have e : (3000 * B₀ ^ 7) ^ j = (3 : ℝ) ^ j * 1000 ^ j * B₀ ^ (7 * j) := by
    rw [mul_pow, ← pow_mul, show (3000 : ℝ) = 3 * 1000 by norm_num, mul_pow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, hε, e]
  push_cast
  ring

end Comparison

/-! ## Section 2: the shifted comparison -/

section Shift

/-- The Row 6 moment comparison, as a proposition. -/
def Row6MomentComparison : Prop :=
  ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
    ∀ j : ℕ, |6 * sineCornerTrace p hp (row6Op (primeRow5TrueRealization p hp) ^ j) -
      6 * amalgTrace (row6Op row5AmalgTrueRealization ^ j)| ≤ C * B ^ j / Real.sqrt p

/-- **Shifted moment comparison for Row 6** from any moment comparison: for every shift
`M ≥ 0`, `|6 τ_p((M + L_p)^k) - 5 M^k - 6 τ((M P + op)^k)| ≤ C (M + B)^k / √p` for all
`k ≥ 1`. -/
theorem row6_shift_comparison_of_moment (hmom : Row6MomentComparison) :
    ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → 13 ≤ p →
      ∀ M : ℝ, 0 ≤ M → ∀ k : ℕ, 1 ≤ k →
        |6 * (((M • 1 + row6CleanMat p) ^ k).trace / (Spectral.localSet (ZMod p)).card) -
            5 * M ^ k - 6 * amalgTrace ((M • row6ModelP + row6ModelOp) ^ k)| ≤
          C * (M + B) ^ k / Real.sqrt p := by
  obtain ⟨C, B, hC, hB, hcmp⟩ := hmom
  refine ⟨C, B, hC, hB, fun p _ hp hp13 M hM k hk => ?_⟩
  rw [six_trace_shift_row6CleanMat hp hp13, six_amalgTrace_shift_row6ModelOp M hk]
  have e : 6 * M ^ k + ∑ m ∈ Finset.range k, (k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) *
        (6 * ((row6CleanMat p ^ (m + 1)).trace / (Spectral.localSet (ZMod p)).card)) -
      5 * M ^ k - (M ^ k + ∑ m ∈ Finset.range k, (k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) *
        (6 * amalgTrace (row6ModelOp ^ (m + 1)))) =
      ∑ m ∈ Finset.range k, (k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) *
        (6 * sineCornerTrace p hp (row6Op (primeRow5TrueRealization p hp) ^ (m + 1)) -
          6 * amalgTrace (row6ModelOp ^ (m + 1))) := by
    simp only [sineCornerTrace_row6Op_pow hp (Nat.succ_pos _), mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ Finset.range k, |(k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) *
        (6 * sineCornerTrace p hp (row6Op (primeRow5TrueRealization p hp) ^ (m + 1)) -
          6 * amalgTrace (row6ModelOp ^ (m + 1)))|
      ≤ ∑ m ∈ Finset.range k, (k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) *
          (C * B ^ (m + 1) / Real.sqrt p) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hcmp p hp hp13 (m + 1)) (by positivity)
    _ = C / Real.sqrt p * ∑ m ∈ Finset.range k,
          (k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) * B ^ (m + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    _ ≤ C / Real.sqrt p * (M + B) ^ k :=
        mul_le_mul_of_nonneg_left (sum_choose_succ_le_add_pow B hM k) (by positivity)
    _ = C * (M + B) ^ k / Real.sqrt p := by ring

end Shift

/-! ## Section 3: Row 6 from `thm:open` and the model edge -/

section Row6

/-- The shifted sign-chart moments of Row 6 at the certified edge `0.35211`, from any moment
comparison and the model edge. -/
theorem signChartMoments_row6_of_moment (hmom : Row6MomentComparison)
    (hedge : Row6ModelEdgeStmt) :
    SignChartMoments row6B row6Lam 0 0 row6Radius row6Edge := by
  obtain ⟨C, B, hC, hB, hcmp⟩ := row6_shift_comparison_of_moment hmom
  set M : ℝ := row6Radius with hMdef
  have hM : 0 ≤ M := signRadius_nonneg _ _ _ _
  have hz : (0 : ℝ) ≤ row6Edge := by norm_num
  set R : ℝ := M + row6Radius + 1 with hR
  have hR0 : 0 ≤ R := by linarith
  set C' : ℝ := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  refine ⟨C' * (M + B) + 2 * R, by nlinarith, fun K _ => ⟨13, fun p _ hp13 hp => ?_⟩⟩
  intro k
  have hn := card_localSet_pos hp hp13
  have hsq0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p))
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · rw [hk0, pow_zero, pow_zero, pow_zero, Matrix.trace_one, Fintype.card_coe, div_self hn.ne']
    have : 0 < 1 / Real.sqrt p := by positivity
    linarith
  have hshift := abs_trace_row6SignOp_sub_clean_le hp hp13 hM k
  have hc := hcmp p hp hp13 M hM k hk
  have he := hedge k hk
  set F := ((M • 1 + row6SignOp p) ^ k).trace / (Spectral.localSet (ZMod p)).card
  set FL := ((M • 1 + row6CleanMat p) ^ k).trace / (Spectral.localSet (ZMod p)).card
  set G := 6 * amalgTrace ((M • row6ModelP + row6ModelOp) ^ k)
  have hMz : M ^ k ≤ (M + row6Edge) ^ k := pow_le_pow_left₀ hM (by linarith) k
  have hFL : FL ≤ (M + row6Edge) ^ k + C * (M + B) ^ k / Real.sqrt p := by
    have h1 := (abs_le.mp hc).2
    have h2 : 0 ≤ C * (M + B) ^ k / Real.sqrt p := by
      have : 0 ≤ M + B := by linarith
      positivity
    linarith
  have hF : F ≤ FL + (2 * R) ^ k / Real.sqrt p := by
    have := (abs_le.mp hshift).2
    linarith
  have hCk : C * (M + B) ^ k ≤ (C' * (M + B)) ^ k := by
    rw [mul_pow]
    have h1 : C ≤ C' ^ k := (le_max_left C 1).trans (le_self_pow₀ hC'1 (by omega))
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) k)
  have hsum : (C' * (M + B)) ^ k + (2 * R) ^ k ≤ (C' * (M + B) + 2 * R) ^ k :=
    pow_add_pow_le (by nlinarith) (by linarith) (by omega)
  change F ≤ (row6Radius + row6Edge) ^ k + (C' * (M + B) + 2 * R) ^ k / Real.sqrt p
  calc F ≤ (M + row6Edge) ^ k + C * (M + B) ^ k / Real.sqrt p + (2 * R) ^ k / Real.sqrt p := by
        linarith
    _ = (M + row6Edge) ^ k + (C * (M + B) ^ k + (2 * R) ^ k) / Real.sqrt p := by ring
    _ ≤ (row6Radius + row6Edge) ^ k + (C' * (M + B) + 2 * R) ^ k / Real.sqrt p := by
        gcongr
        linarith

/-- The Row 6 chart-moment hypothesis from `thm:open` and the model edge. -/
theorem row6ChartMomentHypothesis_of_openWord_and_modelEdge
    (hopen : Rows6To23.OpenWordCancellationStmt) (hedge : Row6ModelEdgeStmt) :
    Row6ChartMomentHypothesis := fun δ hδ =>
  (signChartMoments_row6_of_moment (row6_moment_comparison_of_openWord hopen) hedge).mono
    (add_nonneg (signRadius_nonneg _ _ _ _) (by norm_num)) (by linarith)

/-- **Row 6 (`0.68030`, `thm:linear`) from `thm:open` and the model edge.** Compared with
`paleyCliqueConst_lt_68030_of_marginal_open_det_modelEdge`, neither `lem:marginal` nor the
non-retained deterministic paths are assumed: the base and deterministic marginals hold
unconditionally and the Mellin marginals follow from `thm:open`. The remaining inputs are
`Rows6To23.OpenWordCancellationStmt` and the spectral edge `Row6ModelEdgeStmt` of `lem:edge`
at the Row 6 parameters. -/
theorem paleyCliqueConst_lt_68030_of_openWord_and_modelEdge
    (hopen : Rows6To23.OpenWordCancellationStmt) (hedge : Row6ModelEdgeStmt) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_68030_of_chart_moments
    (row6ChartMomentHypothesis_of_openWord_and_modelEdge hopen hedge)

end Row6


/-! ## Section 4: the scalar data of `certificate_68030.json` -/

namespace Cert68030

/-- The marked-letter parameter `b`. -/
def b : ℚ := 572792982099 / 1000000000000

/-- The coefficient `λ` of `X`. -/
def lam : ℚ := 7389505918 / 1000000000000

/-- The certified edge `z`. -/
def z : ℚ := 35211 / 100000

/-- The branch floor `δ`. -/
def delta : ℚ := 1 / 500000

/-- The forcing target `c`. -/
def target : ℚ := 6803 / 10000

/-- The scale of the source coordinate in the fiber test. -/
def scaleSource : ℚ := 3 / 20

/-- The degree-twenty polynomial `d_0, …, d_20`, extended by zero. -/
def d : ℕ → ℚ
  | 0 => 18052965987 / 250000000000
  | 1 => 9902013341 / 1000000000000
  | 2 => 515291143 / 20000000000
  | 3 => 451581767 / 125000000000
  | 4 => 1308237793 / 250000000000
  | 5 => 233286403 / 200000000000
  | 6 => 1213472673 / 1000000000000
  | 7 => 46944971 / 125000000000
  | 8 => 318606281 / 1000000000000
  | 9 => 124453453 / 1000000000000
  | 10 => 465273 / 5000000000
  | 11 => 669303 / 15625000000
  | 12 => 7435623 / 250000000000
  | 13 => 7661429 / 500000000000
  | 14 => 5075027 / 500000000000
  | 15 => 5538827 / 1000000000000
  | 16 => 1830633 / 500000000000
  | 17 => 2128393 / 1000000000000
  | 18 => 1251207 / 1000000000000
  | 19 => 446619 / 500000000000
  | 20 => 458649 / 500000000000
  | _ => 0

/-- The kernel of the alternating paths in the branch and fiber tests, by path length, as in
the verification certificate. -/
def coeff : ℕ → ℚ
  | 0 => z - d 0
  | 1 => -(lam + d 1) / 4
  | 2 => -(3 * (1 - b) / 4 + d 2) / 12
  | k => -d k / 12

end Cert68030

open Cert68030

/-- **The scalar checks of the verification certificate**, by kernel evaluation: `0 < b < 1`, `δ > 0`,
a positive source scale, `λ ≥ 0`, a positive target, and the forcing margin
`3 c² / 4 + λ c - z > 0` at `c = 0.6803`. -/
theorem cert68030_params_valid :
    0 < b ∧ b < 1 ∧ 0 < delta ∧ 0 < scaleSource ∧ 0 ≤ lam ∧ 0 < target ∧
      0 < 3 * target ^ 2 / 4 + lam * target - z := by
  decide +kernel

/-- The exact forcing margin at `c = 0.6803`, about `2.31484e-5` as logged in
the verification certificate. -/
theorem cert68030_forcing_margin :
    3 * target ^ 2 / 4 + lam * target - z = 115741880077 / 5000000000000000 := by
  decide +kernel

/-- Every coefficient `d_k` is positive, so the kernel is positive at length zero and negative
at every length from one to twenty, and vanishes beyond. -/
theorem cert68030_coeff_signs :
    (∀ k : Fin 21, 0 < d k) ∧ 0 < coeff 0 ∧ (∀ k : Fin 20, coeff (k + 1) < 0) ∧
      ∀ k : ℕ, 21 ≤ k → coeff k = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun k hk => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 21 := ⟨k - 21, by omega⟩
  simp [coeff, d]

/-- The certificate's `b`, `λ` and `z` are the Lean constants `row6B`, `row6Lam`, `row6Edge`. -/
theorem cert68030_matches :
    (b : ℝ) = row6B ∧ (lam : ℝ) = row6Lam ∧ (z : ℝ) = row6Edge := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [b, lam, z, row6B, row6Lam, row6Edge] <;> push_cast <;> rfl

/-! ## Section 5: the branch stiffness `K ⪰ 0.12 I` -/

section Stiffness

open Matrix Paley.Tree Paley.Tree.Cholesky Paley.Tree.Degree8

/-- The lower triangle of the `58 × 58` branch stiffness of the certificate, as numerators at
the precision `10^12` (`branch_precision`). -/
def stiffLower : Table := readTable [
    [255557302437],
    [-7065423517, 242702085056],
    [-7065423517, -29033333456, 242702085056],
    [-7065423517, -29033333456, -29033333456, 242702085056],
    [-36984086107, -9611236870, -53881925, -53881925, 234557024609],
    [-36984086107, -53881925, -9611236870, -53881925, -9532330, 234557024609],
    [-36984086107, -53881925, -53881925, -9611236870, -9532330, -9532330, 234557024609],
    [-316320296, -36991954799, -120903, -120903, -9626537313, -18552, -18552, 234556187832],
    [-316320296, -120903, -36991954799, -120903, -18552, -9626537313, -18552, -36, 234556187832],
    [-316320296, -120903, -120903, -36991954799, -18552, -18552, -9626537313, -36, -36,
     234556187832],
    [-436113469, -316337092, -265, -265, -36992021807, -41, -41, -9626583152, 0, 0,
     234555380425],
    [-436113469, -265, -316337092, -265, -41, -36992021807, -41, 0, -9626583152, 0, 0,
     234555380425],
    [-436113469, -265, -265, -316337092, -41, -41, -36992021807, 0, 0, -9626583152, 0, 0,
     234555380425],
    [-97202743, -436113507, -1, -1, -316337317, 0, 0, -36992054628, 0, 0, -9626628915, 0, 0,
     234554573038],
    [-97202743, -1, -436113507, -1, 0, -316337317, 0, 0, -36992054628, 0, 0, -9626628915, 0, 0,
     234554573038],
    [-97202743, -1, -1, -436113507, 0, 0, -316337317, 0, 0, -36992054628, 0, 0, -9626628915, 0,
     0, 234554573038],
    [-101122723, -97202743, 0, 0, -436113508, 0, 0, -316337467, 0, 0, -36992087446, 0, 0,
     -9626674659, 0, 0, 234553765712],
    [-101122723, 0, -97202743, 0, 0, -436113508, 0, 0, -316337467, 0, 0, -36992087446, 0, 0,
     -9626674659, 0, 0, 234553765712],
    [-101122723, 0, 0, -97202743, 0, 0, -436113508, 0, 0, -316337467, 0, 0, -36992087446, 0, 0,
     -9626674659, 0, 0, 234553765712],
    [-31296648, -101122724, 0, 0, -97202744, 0, 0, -436113509, 0, 0, -316337619, 0, 0,
     -36992120263, 0, 0, -9626720370, 0, 0, 234552958441],
    [-31296648, 0, -101122724, 0, 0, -97202744, 0, 0, -436113509, 0, 0, -316337619, 0, 0,
     -36992120263, 0, 0, -9626720370, 0, 0, 234552958441],
    [-31296648, 0, 0, -101122724, 0, 0, -97202744, 0, 0, -436113509, 0, 0, -316337619, 0, 0,
     -36992120263, 0, 0, -9626720370, 0, 0, 234552958441],
    [-26550524, -31296649, 0, 0, -101122725, 0, 0, -97202747, 0, 0, -436113514, 0, 0,
     -316337774, 0, 0, -36992153077, 0, 0, -9626766030, 0, 0, 234552151363],
    [-26550524, 0, -31296649, 0, 0, -101122725, 0, 0, -97202747, 0, 0, -436113514, 0, 0,
     -316337774, 0, 0, -36992153077, 0, 0, -9626766030, 0, 0, 234552151363],
    [-26550524, 0, 0, -31296649, 0, 0, -101122725, 0, 0, -97202747, 0, 0, -436113514, 0, 0,
     -316337774, 0, 0, -36992153077, 0, 0, -9626766030, 0, 0, 234552151363],
    [-10371122, -26550526, 0, 0, -31296651, 0, 0, -101122729, 0, 0, -97202752, 0, 0,
     -436113523, 0, 0, -316337940, 0, 0, -36992185895, 0, 0, -9626811610, 0, 0, 234551344419],
    [-10371122, 0, -26550526, 0, 0, -31296651, 0, 0, -101122729, 0, 0, -97202752, 0, 0,
     -436113523, 0, 0, -316337940, 0, 0, -36992185895, 0, 0, -9626811610, 0, 0, 234551344419],
    [-10371122, 0, 0, -26550526, 0, 0, -31296651, 0, 0, -101122729, 0, 0, -97202752, 0, 0,
     -436113523, 0, 0, -316337940, 0, 0, -36992185895, 0, 0, -9626811610, 0, 0, 234551344419],
    [-7754553, -10371125, 0, 0, -26550530, 0, 0, -31296658, 0, 0, -101122741, 0, 0, -97202771,
     0, 0, -436113558, 0, 0, -316338141, 0, 0, -36992218752, 0, 0, -9626857099, 0, 0,
     234550537967],
    [-7754553, 0, -10371125, 0, 0, -26550530, 0, 0, -31296658, 0, 0, -101122741, 0, 0,
     -97202771, 0, 0, -436113558, 0, 0, -316338141, 0, 0, -36992218752, 0, 0, -9626857099, 0,
     0, 234550537967],
    [-7754553, 0, 0, -10371125, 0, 0, -26550530, 0, 0, -31296658, 0, 0, -101122741, 0, 0,
     -97202771, 0, 0, -436113558, 0, 0, -316338141, 0, 0, -36992218752, 0, 0, -9626857099, 0,
     0, 234550537967],
    [-3569620, -7754557, 0, 0, -10371131, 0, 0, -26550540, 0, 0, -31296675, 0, 0, -101122767,
     0, 0, -97202818, 0, 0, -436113629, 0, 0, -316338425, 0, 0, -36992251681, 0, 0,
     -9626902535, 0, 0, 234549731692],
    [-3569620, 0, -7754557, 0, 0, -10371131, 0, 0, -26550540, 0, 0, -31296675, 0, 0,
     -101122767, 0, 0, -97202818, 0, 0, -436113629, 0, 0, -316338425, 0, 0, -36992251681, 0, 0,
     -9626902535, 0, 0, 234549731692],
    [-3569620, 0, 0, -7754557, 0, 0, -10371131, 0, 0, -26550540, 0, 0, -31296675, 0, 0,
     -101122767, 0, 0, -97202818, 0, 0, -436113629, 0, 0, -316338425, 0, 0, -36992251681, 0, 0,
     -9626902535, 0, 0, 234549731692],
    [-2478551, -3569630, 0, 0, -7754572, 0, 0, -10371156, 0, 0, -26550582, 0, 0, -31296739, 0,
     0, -101122882, 0, 0, -97202994, 0, 0, -436113968, 0, 0, -316339066, 0, 0, -36992285336, 0,
     0, -9626948423, 0, 0, 234548924972],
    [-2478551, 0, -3569630, 0, 0, -7754572, 0, 0, -10371156, 0, 0, -26550582, 0, 0, -31296739,
     0, 0, -101122882, 0, 0, -97202994, 0, 0, -436113968, 0, 0, -316339066, 0, 0, -36992285336,
     0, 0, -9626948423, 0, 0, 234548924972],
    [-2478551, 0, 0, -3569630, 0, 0, -7754572, 0, 0, -10371156, 0, 0, -26550582, 0, 0,
     -31296739, 0, 0, -101122882, 0, 0, -97202994, 0, 0, -436113968, 0, 0, -316339066, 0, 0,
     -36992285336, 0, 0, -9626948423, 0, 0, 234548924972],
    [-1276916, -2478562, 0, 0, -3569648, 0, 0, -7754602, 0, 0, -10371207, 0, 0, -26550660, 0,
     0, -31296880, 0, 0, -101123096, 0, 0, -97203404, 0, 0, -436114567, 0, 0, -316340490, 0, 0,
     -36992319617, 0, 0, -9626996248, 0, 0, 234548117610],
    [-1276916, 0, -2478562, 0, 0, -3569648, 0, 0, -7754602, 0, 0, -10371207, 0, 0, -26550660,
     0, 0, -31296880, 0, 0, -101123096, 0, 0, -97203404, 0, 0, -436114567, 0, 0, -316340490, 0,
     0, -36992319617, 0, 0, -9626996248, 0, 0, 234548117610],
    [-1276916, 0, 0, -2478562, 0, 0, -3569648, 0, 0, -7754602, 0, 0, -10371207, 0, 0,
     -26550660, 0, 0, -31296880, 0, 0, -101123096, 0, 0, -97203404, 0, 0, -436114567, 0, 0,
     -316340490, 0, 0, -36992319617, 0, 0, -9626996248, 0, 0, 234548117610],
    [-845874, -1276953, 0, 0, -2478619, 0, 0, -3569741, 0, 0, -7754760, 0, 0, -10371448, 0, 0,
     -26551097, 0, 0, -31297544, 0, 0, -101124372, 0, 0, -97205263, 0, 0, -436118531, 0, 0,
     -316346037, 0, 0, -36992365164, 0, 0, -9627054505, 0, 0, 234547273826],
    [-845874, 0, -1276953, 0, 0, -2478619, 0, 0, -3569741, 0, 0, -7754760, 0, 0, -10371448, 0,
     0, -26551097, 0, 0, -31297544, 0, 0, -101124372, 0, 0, -97205263, 0, 0, -436118531, 0, 0,
     -316346037, 0, 0, -36992365164, 0, 0, -9627054505, 0, 0, 234547273826],
    [-845874, 0, 0, -1276953, 0, 0, -2478619, 0, 0, -3569741, 0, 0, -7754760, 0, 0, -10371448,
     0, 0, -26551097, 0, 0, -31297544, 0, 0, -101124372, 0, 0, -97205263, 0, 0, -436118531, 0,
     0, -316346037, 0, 0, -36992365164, 0, 0, -9627054505, 0, 0, 234547273826],
    [-461605, -845911, 0, 0, -1277011, 0, 0, -2478713, 0, 0, -3569900, 0, 0, -7755003, 0, 0,
     -10371889, 0, 0, -26551766, 0, 0, -31298829, 0, 0, -101126245, 0, 0, -97209257, 0, 0,
     -436123974, 0, 0, -316359736, 0, 0, -36992413584, 0, 0, -9627144897, 0, 0, 234546431443],
    [-461605, 0, -845911, 0, 0, -1277011, 0, 0, -2478713, 0, 0, -3569900, 0, 0, -7755003, 0, 0,
     -10371889, 0, 0, -26551766, 0, 0, -31298829, 0, 0, -101126245, 0, 0, -97209257, 0, 0,
     -436123974, 0, 0, -316359736, 0, 0, -36992413584, 0, 0, -9627144897, 0, 0, 234546431443],
    [-461605, 0, 0, -845911, 0, 0, -1277011, 0, 0, -2478713, 0, 0, -3569900, 0, 0, -7755003, 0,
     0, -10371889, 0, 0, -26551766, 0, 0, -31298829, 0, 0, -101126245, 0, 0, -97209257, 0, 0,
     -436123974, 0, 0, -316359736, 0, 0, -36992413584, 0, 0, -9627144897, 0, 0, 234546431443],
    [-305260, -461763, 0, 0, -846154, 0, 0, -1277406, 0, 0, -2479388, 0, 0, -3570929, 0, 0,
     -7756870, 0, 0, -10374726, 0, 0, -26557212, 0, 0, -31306765, 0, 0, -101143167, 0, 0,
     -97232319, 0, 0, -436181421, 0, 0, -316429648, 0, 0, -36992660625, 0, 0, -9627398362, 0,
     0, 234544748675],
    [-305260, 0, -461763, 0, 0, -846154, 0, 0, -1277406, 0, 0, -2479388, 0, 0, -3570929, 0, 0,
     -7756870, 0, 0, -10374726, 0, 0, -26557212, 0, 0, -31306765, 0, 0, -101143167, 0, 0,
     -97232319, 0, 0, -436181421, 0, 0, -316429648, 0, 0, -36992660625, 0, 0, -9627398362, 0,
     0, 234544748675],
    [-305260, 0, 0, -461763, 0, 0, -846154, 0, 0, -1277406, 0, 0, -2479388, 0, 0, -3570929, 0,
     0, -7756870, 0, 0, -10374726, 0, 0, -26557212, 0, 0, -31306765, 0, 0, -101143167, 0, 0,
     -97232319, 0, 0, -436181421, 0, 0, -316429648, 0, 0, -36992660625, 0, 0, -9627398362, 0,
     0, 234544748675],
    [-177486, -305382, 0, 0, -461952, 0, 0, -846462, 0, 0, -1277932, 0, 0, -2480189, 0, 0,
     -3572383, 0, 0, -7759079, 0, 0, -10378965, 0, 0, -26563390, 0, 0, -31319940, 0, 0,
     -101161123, 0, 0, -97277045, 0, 0, -436235745, 0, 0, -316598506, 0, 0, -36992860707, 0, 0,
     -9628147258, 0, 0, 234543433722],
    [-177486, 0, -305382, 0, 0, -461952, 0, 0, -846462, 0, 0, -1277932, 0, 0, -2480189, 0, 0,
     -3572383, 0, 0, -7759079, 0, 0, -10378965, 0, 0, -26563390, 0, 0, -31319940, 0, 0,
     -101161123, 0, 0, -97277045, 0, 0, -436235745, 0, 0, -316598506, 0, 0, -36992860707, 0, 0,
     -9628147258, 0, 0, 234543433722],
    [-177486, 0, 0, -305382, 0, 0, -461952, 0, 0, -846462, 0, 0, -1277932, 0, 0, -2480189, 0,
     0, -3572383, 0, 0, -7759079, 0, 0, -10378965, 0, 0, -26563390, 0, 0, -31319940, 0, 0,
     -101161123, 0, 0, -97277045, 0, 0, -436235745, 0, 0, -316598506, 0, 0, -36992860707, 0, 0,
     -9628147258, 0, 0, 234543433722],
    [-116705, -190229, 0, 0, -325019, 0, 0, -493902, 0, 0, -900969, 0, 0, -1361063, 0, 0,
     -2631009, 0, 0, -3801502, 0, 0, -8198810, 0, 0, -11019841, 0, 0, -27929977, 0, 0,
     -33182383, 0, 0, -105800243, 0, 0, -102911741, 0, 0, -453736887, 0, 0, -334232075, 0, 0,
     -37067608849, 0, 0, -9686343739, 0, 0, 228508447369],
    [-116705, 0, -190229, 0, 0, -325019, 0, 0, -493902, 0, 0, -900969, 0, 0, -1361063, 0, 0,
     -2631009, 0, 0, -3801502, 0, 0, -8198810, 0, 0, -11019841, 0, 0, -27929977, 0, 0,
     -33182383, 0, 0, -105800243, 0, 0, -102911741, 0, 0, -453736887, 0, 0, -334232075, 0, 0,
     -37067608849, 0, 0, -9686343739, 0, 0, 228508447369],
    [-116705, 0, 0, -190229, 0, 0, -325019, 0, 0, -493902, 0, 0, -900969, 0, 0, -1361063, 0, 0,
     -2631009, 0, 0, -3801502, 0, 0, -8198810, 0, 0, -11019841, 0, 0, -27929977, 0, 0,
     -33182383, 0, 0, -105800243, 0, 0, -102911741, 0, 0, -453736887, 0, 0, -334232075, 0, 0,
     -37067608849, 0, 0, -9686343739, 0, 0, 228508447369],
    [-78317, -120680, 0, 0, -196355, 0, 0, -334985, 0, 0, -510905, 0, 0, -926901, 0, 0,
     -1408111, 0, 0, -2702481, 0, 0, -3938674, 0, 0, -8398728, 0, 0, -11446142, 0, 0,
     -28510958, 0, 0, -34629536, 0, 0, -107557961, 0, 0, -108371143, 0, 0, -459237565, 0, 0,
     -357542043, 0, 0, -37085780592, 0, 0, -11568742742, 0, 0, 227920620159],
    [-78317, 0, -120680, 0, 0, -196355, 0, 0, -334985, 0, 0, -510905, 0, 0, -926901, 0, 0,
     -1408111, 0, 0, -2702481, 0, 0, -3938674, 0, 0, -8398728, 0, 0, -11446142, 0, 0,
     -28510958, 0, 0, -34629536, 0, 0, -107557961, 0, 0, -108371143, 0, 0, -459237565, 0, 0,
     -357542043, 0, 0, -37085780592, 0, 0, -11568742742, 0, 0, 227920620159],
    [-78317, 0, 0, -120680, 0, 0, -196355, 0, 0, -334985, 0, 0, -510905, 0, 0, -926901, 0, 0,
     -1408111, 0, 0, -2702481, 0, 0, -3938674, 0, 0, -8398728, 0, 0, -11446142, 0, 0,
     -28510958, 0, 0, -34629536, 0, 0, -107557961, 0, 0, -108371143, 0, 0, -459237565, 0, 0,
     -357542043, 0, 0, -37085780592, 0, 0, -11568742742, 0, 0, 227920620159]]

/-- The symmetric stiffness table. -/
def stiffTable : Table := fun i j => if j ≤ i then stiffLower i j else stiffLower j i

/-- The floor `0.12` at precision `10^12`. -/
def stiffFloor : ℤ := 120000000000

/-- The numerators of `K - 0.12 I`. -/
def shiftedStiff : Table := fun i j => stiffTable i j - if i = j then stiffFloor else 0

/-- Strict diagonal dominance of row `i` of `K - 0.12 I`, in integers. -/
def stiffDomRow (i : ℕ) : Bool :=
  decide (total 58 (fun j => ((shiftedStiff i j).natAbs : ℤ)) < 2 * shiftedStiff i i)

theorem stiffDom_check : every 58 stiffDomRow = true := by
  decide +kernel

theorem every_spec' {n : ℕ} {p : ℕ → Bool} (h : every n p = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (every n p && p n) = true at h
    rw [Nat.forall_lt_succ_right]
    exact (Bool.and_eq_true _ _ |>.mp h).imp_left ih

theorem total_cast' {n : ℕ} (f : ℕ → ℤ) :
    (total n f : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (f i : ℝ))]
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change ((total n f + f n : ℤ) : ℝ) = _
    rw [Int.cast_add, ih, Finset.sum_range_succ]

/-- The stiffness `K` of the certificate as a real matrix. -/
def stiffMat : Matrix (Fin 58) (Fin 58) ℝ := of fun i j => (stiffTable i j : ℝ) / 10 ^ 12

/-- **The branch stiffness satisfies `K - 0.12 I ≻ 0`**, by strict diagonal dominance checked
in the kernel. -/
theorem stiffness_sub_floor_posDef : (stiffMat - (12 / 100 : ℝ) • 1).PosDef := by
  set A : Matrix (Fin 58) (Fin 58) ℝ := of fun i j => (shiftedStiff i j : ℝ)
  have hsym : A.IsSymm := IsSymm.ext fun i j => by
    simp only [A, of_apply, shiftedStiff, stiffTable]
    have e : (j : ℕ) = i ↔ (i : ℕ) = j := eq_comm
    by_cases hij : (i : ℕ) = j
    · rw [hij]
    · rcases Nat.lt_or_gt_of_ne hij with h | h
      · simp [h.le, h.not_ge, hij, Ne.symm hij]
      · simp [h.le, h.not_ge, hij, Ne.symm hij]
  have hA : A.PosDef := by
    refine Paley.Higher.posDef_of_strictDiagDom hsym fun i => ?_
    have h := of_decide_eq_true (every_spec' stiffDom_check i i.isLt)
    have hr : ((total 58 (fun j => ((shiftedStiff i j).natAbs : ℤ)) : ℤ) : ℝ) <
        ((2 * shiftedStiff i i : ℤ) : ℝ) := by exact_mod_cast h
    rw [total_cast'] at hr
    simpa [A, Int.natCast_natAbs, Int.cast_abs] using hr
  have e : stiffMat - (12 / 100 : ℝ) • 1 = (10 ^ 12 : ℝ)⁻¹ • A := by
    ext i j
    simp only [stiffMat, A, shiftedStiff, stiffFloor, Matrix.sub_apply, Matrix.smul_apply,
      of_apply, Matrix.one_apply, smul_eq_mul, Fin.val_inj]
    split_ifs <;> push_cast <;> ring
  rw [e]
  exact hA.smul (by positivity)

/-- **The quadratic form of the branch stiffness is at least `0.12 ‖v‖²`.** -/
theorem stiffness_quad_ge (v : Fin 58 → ℝ) :
    12 / 100 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (stiffMat *ᵥ v) := by
  have h := stiffness_sub_floor_posDef.posSemidef.dotProduct_mulVec_nonneg v
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h
  linarith

end Stiffness

end Paley.FreeProb.Row6FromOpenWordOnly
