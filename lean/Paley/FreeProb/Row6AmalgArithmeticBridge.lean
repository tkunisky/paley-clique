/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row5DetRuleAndCenterComplete
public import Paley.FreeProb.Rows6And8And10ChartBridge
import Mathlib.Tactic

/-!
# Row 6 (`0.68030`, `thm:linear`) in the Row 5 amalgamated model

(the manuscript lines 1261–1328 and 1520–1529). On the sine
corner, `X = P s P = P T₁(s) P`, `B_0 = (3/4) P (T₂(s) + 1/q) P` and `B_1 = (3/2) P Φ_{1,0} P`
(`eq:corner`), so the Row 6 forcing operator `P (B_b + λ X) P` is, up to the scalar
`(1 - b) 3 / (4 p) · P`, the polynomial
`(3 (1 - b) / 4) P T₂ P + λ P T₁ P + P ((3 b / 2) Φ_{1,0}) P` in the generators of the Row 5
symbolic system `row5TrueSymbolicSystem`. Every free-probability and arithmetic tool built for
Row 5 therefore applies to Row 6 unchanged.

* Sections 1–3 (`WordExpansion`, `Letters`, `Operator`): the noncommutative expansion of
 `(∑ i, a i)^j` over words `Fin j → ι`, the three Row 6 letters as symbolic words
 (`P T₂ P`, `P T₁ P` with `detWordPT1P = (0, [1, 0])`, and `P Φ_{1,0} P`), and the operator
 `row6Op R` of any realization `R`, with `row6Op_pow` expanding its powers into `3^j` symbolic
 words of length `≤ 3 j`, degree `≤ 4 j` and coefficient `≤ 1` in absolute value.
* Section 4 (`Comparison`): **`row6_moment_comparison`**: `|6 τ_p(op_p^j) - 6 τ(op^j)| ≤ C B^j / √p`
 between `primeRow5TrueRealization` on the sine corner and `row5AmalgTrueRealization` in
 `Row5AmalgAlg`, for all `j` and `13 ≤ p`, from `MellinMarginalStmt`,
 `OpenWordCancellationStmt` and `NonRetainedDetTraceStmt` alone, word by word through
 `abs_trace_sub_model_le_of_marginal_and_alt`.
* Section 5 (`FiniteField`): `row6Op_prime_val`: the sine-corner operator is the zero-extension of
 `row6CleanMat p = cleanSignOp b + λ P X P`, and `row6SignOp_eq`:
 `row6SignOp p = row6CleanMat p + (1 - b) 3 / (4 p) · P`, both exact.
* Section 6 (`Model`): `row6ModelOp_eq` writes the model operator as
 `(3 (1 - b) / 4) L(P T₂ P) + λ P s P + P ((3 b / 2) Φ_{1,0}) P`; it is fixed by `P` on both
 sides, and `τ(P) = 1/6`.
* Section 7 (`Shift`): **`row6_shift_comparison`**: for every shift `M ≥ 0`,
 `|6 τ_p((M + L_p)^k) - 5 M^k - 6 τ((M P + op)^k)| ≤ C (M + B)^k / √p` for `k ≥ 1`.
* Section 8 (`Row6`): the `O(1/p)` shift is absorbed unconditionally
 (`abs_trace_row6SignOp_sub_clean_le`), giving `SignChartMoments` at the certified edge
 `0.35211` (`signChartMoments_row6_of_marginal_open_det`) and
 **`paleyCliqueConst_lt_68030_of_marginal_open_det_modelEdge`**.

What is not proved here. The model edge `Row6ModelEdgeStmt`, that the corner moments of the
model operator satisfy `6 τ((M P + op)^k) ≤ (M + 0.35211)^k` at `M = row6Radius`, remains a
hypothesis. It is the content of `lem:edge` with the degree-twenty polynomial and branch matrix of
the verification certificate (`lem:branch`), and no Lean file certifies it: the formalized
branch certificates (`Tree.InnerBranchCert`, `Tree.ConcreteBranchWiring`) are for the
degree-eight Row 10 tree, not for Row 6. Beyond it, Row 6 rests on exactly the three arithmetic
statements of Row 5. The twisted variant (`_of_marginal_open_twisted`) is not stated, because it
would need `TwistedNonRetainedClosing`, which this module does not import.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row6AmalgArithmeticBridge

open Paley.FreeProb.AmalgamatedCentering Paley.FreeProb.Row5SineSpaceModel
open Paley.FreeProb.Row5SineDiagonalization Paley.FreeProb.Row5FiniteFieldChart
open Paley.FreeProb.Row5TrueSymbolicBridge Paley.FreeProb.Row5AmalgFreeProduct
open Paley.FreeProb.Row5ModelRealization Paley.FreeProb.Row5CenteringAndRule
open Paley.FreeProb.Rows6And8And10ChartBridge
open scoped Matrix

/-! ## Section 1: the three-letter word expansion -/

section WordExpansion

/-- Noncommutative multinomial expansion: `(∑ i, a i) ^ j` is the sum over all words
`w : Fin j → ι` of the ordered products `a (w 0) ⋯ a (w (j - 1))`. -/
theorem sum_pow_eq_sum_ofFn {α ι : Type*} [Semiring α] [Fintype ι] (a : ι → α) (j : ℕ) :
    (∑ i, a i) ^ j = ∑ w : Fin j → ι, (List.ofFn fun t => a (w t)).prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum]
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (j + 1) => ι), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ]

end WordExpansion

/-! ## Section 2: the Row 6 letters in the Row 5 symbolic system -/

section Letters

/-- The deterministic word `P T₁(s) P`, the sine-corner form of `X = P s P`. -/
def detWordPT1P : DetWord := (0, [1, 0])

/-- The symbolic word of each Row 6 letter: `P T₂ P`, `P T₁ P` and `P Φ_{1,0} P`. -/
def row6SymLetter : Fin 3 → List (Sigma row5TrueSymbolicSystem.Gen)
  | 0 => [⟨.det, detWordPT2P⟩]
  | 1 => [⟨.det, detWordPT1P⟩]
  | 2 => [⟨.det, detWordP⟩, ⟨.mel, melWordPhi10⟩, ⟨.det, detWordP⟩]

/-- The Row 6 coefficients `3 (1 - b) / 4`, `λ` and `3 b / 2` of the three letters. -/
def row6Coeff : Fin 3 → ℝ
  | 0 => row5ScaleA row6B
  | 1 => row6Lam
  | 2 => row5ScaleY row6B

/-- The symbolic word of a word in the three letters. -/
def row6SymList : List (Fin 3) → List (Sigma row5TrueSymbolicSystem.Gen)
  | [] => []
  | i :: l => row6SymLetter i ++ row6SymList l

theorem row6SymLetter_length_le (i : Fin 3) : (row6SymLetter i).length ≤ 3 := by
  fin_cases i <;> simp [row6SymLetter]

theorem row6SymLetter_totalDeg_le (i : Fin 3) :
    totalDeg row5TrueSymbolicSystem (row6SymLetter i) ≤ 4 := by
  fin_cases i <;> decide

theorem abs_row6Coeff_le_one (i : Fin 3) : |row6Coeff i| ≤ 1 := by
  fin_cases i <;> norm_num [row6Coeff, row5ScaleA, row5ScaleY, row6B, row6Lam, abs_le]

theorem row6SymList_length_le : ∀ l : List (Fin 3), (row6SymList l).length ≤ 3 * l.length
  | [] => by simp [row6SymList]
  | i :: l => by
    have h1 := row6SymLetter_length_le i
    have h2 := row6SymList_length_le l
    simp only [row6SymList, List.length_append, List.length_cons]
    omega

theorem row6SymList_totalDeg_le :
    ∀ l : List (Fin 3), totalDeg row5TrueSymbolicSystem (row6SymList l) ≤ 4 * l.length
  | [] => Nat.zero_le _
  | i :: l => by
    have h1 := row6SymLetter_totalDeg_le i
    have h2 := row6SymList_totalDeg_le l
    rw [row6SymList, totalDeg_append, List.length_cons]
    omega

theorem abs_prod_row6Coeff_le_one :
    ∀ l : List (Fin 3), |(l.map row6Coeff).prod| ≤ 1
  | [] => by simp
  | i :: l => by
    rw [List.map_cons, List.prod_cons, abs_mul]
    exact (mul_le_mul (abs_row6Coeff_le_one i) (abs_prod_row6Coeff_le_one l) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)

end Letters

/-! ## Section 3: the Row 6 operator of a realization and its word expansion -/

section Operator

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The value of a Row 6 letter in a realization. -/
def row6Letter (R : Realization row5TrueSymbolicSystem A) (i : Fin 3) : A :=
  row6Coeff i • evalRaw R (row6SymLetter i)

/-- The Row 6 operator `A₆ + λ X + Y₆ = (3 (1 - b) / 4) P T₂ P + λ P T₁ P + P (3 b / 2) Φ_{1,0} P`
of a realization of the Row 5 symbolic system. -/
def row6Op (R : Realization row5TrueSymbolicSystem A) : A := ∑ i, row6Letter R i

theorem prod_map_row6Letter (R : Realization row5TrueSymbolicSystem A) :
    ∀ l : List (Fin 3),
      (l.map (row6Letter R)).prod = (l.map row6Coeff).prod • evalRaw R (row6SymList l)
  | [] => by simp [row6SymList, evalRaw]
  | i :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_row6Letter R l, row6Letter, List.map_cons,
      List.prod_cons, row6SymList, evalRaw_append, smul_mul_smul_comm]

/-- The word expansion of the powers of the Row 6 operator in any realization. -/
theorem row6Op_pow (R : Realization row5TrueSymbolicSystem A) (j : ℕ) :
    row6Op R ^ j = ∑ w : Fin j → Fin 3,
      ((List.ofFn w).map row6Coeff).prod • evalRaw R (row6SymList (List.ofFn w)) := by
  rw [row6Op, sum_pow_eq_sum_ofFn]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← prod_map_row6Letter, List.map_ofFn]
  rfl

end Operator

/-! ## Section 4: moment comparison from the three arithmetic statements -/

section Comparison

/-- The trace `τ = quartetTau ∘ E ∘ C` of the concrete amalgamated free product. -/
def amalgTrace : Row5AmalgAlg →ₗ[ℝ] ℝ :=
  ((quartetTau.comp quartetSymModel.E).comp row5AmalgC).toLinearMap

theorem amalgTrace_apply (x : Row5AmalgAlg) :
    amalgTrace x = quartetTau (quartetSymModel.E (row5AmalgC x)) := rfl

/-- A bound `C X^n / √p` with `X ≤ B` and `n ≤ m` is at most `C' B^m / √p` for `C ≤ C'`. -/
theorem div_sqrt_le_of_pow_le {C C' X B : ℝ} {n m : ℕ} (p : ℕ) (hC : C ≤ C') (hC0 : 0 ≤ C)
    (hX : 0 ≤ X) (hXB : X ≤ B) (hB : 1 ≤ B) (hnm : n ≤ m) :
    C * X ^ n / Real.sqrt p ≤ C' * B ^ m / Real.sqrt p := by
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h1 : X ^ n ≤ B ^ m := (pow_le_pow_left₀ hX hXB n).trans (pow_le_pow_right₀ hB hnm)
  exact mul_le_mul hC h1 (pow_nonneg hX n) (hC0.trans hC)

/-- **Moment comparison for Row 6** (`thm:mellin` at the Row 6 operator): the sine-corner moments
of `A₆ + λ X + Y₆` in `primeRow5TrueRealization` are within `C B^j / √p` of the moments of the
same polynomial in the concrete amalgamated free product `Row5AmalgAlg`, for every `j` and every
prime `p ≡ 1 (mod 4)` with `13 ≤ p`. The only inputs are `lem:marginal`, `thm:open` and the
non-retained deterministic paths: `lem:rule` comes from `detWordRuleStmt_of_nonRetained`, the
open-path lift of `lem:center` from `centeredOpenPathLiftStmt_unconditional`, and the model side
from `row5Amalg_hmod_single` and `row5Amalg_hmod_free`. -/
theorem row6_moment_comparison (hmarg : Paley.Mellin.MellinMarginalStmt)
    (hopen : Rows6To23.OpenWordCancellationStmt)
    (hnr : Row5DetRuleAndCenterComplete.NonRetainedDetTraceStmt) :
    ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ j : ℕ, |6 * sineCornerTrace p hp (row6Op (primeRow5TrueRealization p hp) ^ j) -
        6 * amalgTrace (row6Op row5AmalgTrueRealization ^ j)| ≤ C * B ^ j / Real.sqrt p := by
  obtain ⟨Cb, hCb, hb⟩ := abs_base_sub_le_of_marginal hmarg
  obtain ⟨Cm, hCm, hm⟩ := abs_mel_sub_le_of_marginal hmarg
  obtain ⟨Cd, CQ, hCd, hCQ, hd⟩ := abs_det_sub_le_of_marginal_rule hmarg
    (Row5DetRuleAndCenterComplete.detWordRuleStmt_of_nonRetained hmarg hnr)
  obtain ⟨Ca, CQ', hCa, hCQ', ha⟩ := abs_trace_centeredWord_le
    (centeredAltWordStmt_of_openPathLift hopen
      Row5DetRuleAndCenterComplete.centeredOpenPathLiftStmt_unconditional)
  set B₀ : ℝ := 4 * CQ * CQ' with hB₀
  set Cs : ℝ := Cb + Cm + Cd + Ca with hCs
  have hQQ : 1 ≤ CQ * CQ' := one_le_mul_of_one_le_of_one_le hCQ hCQ'
  have h4B : (4 : ℝ) ≤ B₀ := by rw [hB₀, mul_assoc]; linarith
  have hB1 : (1 : ℝ) ≤ B₀ := by linarith
  have hQB : CQ ≤ B₀ := by rw [hB₀]; nlinarith
  have hQB' : CQ' ≤ B₀ := by rw [hB₀]; nlinarith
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
        exact (hb p hp hp13 k).trans
          (div_sqrt_le_of_pow_le p (by linarith) hCb.le (by norm_num) h4B hB1 hk'))
      (fun s g hg => by
        rw [amalgTrace_apply, row5Amalg_trace_evalG]
        cases s with
        | det =>
          have hg' : DetWord.deg g ≤ 7 * j := (hg.trans hdeg).trans (by omega)
          exact (hd p hp hp13 g).trans
            (div_sqrt_le_of_pow_le p (by linarith) hCd.le (by linarith) hQB hB1 hg')
        | mel =>
          have hg' : MelWord.deg g ≤ 7 * j := (hg.trans hdeg).trans (by omega)
          exact (hm p hp hp13 g).trans
            (div_sqrt_le_of_pow_le p (by linarith) hCm.le (by norm_num) h4B hB1 hg'))
      (fun v hv hlv hdv => by
        have hn : v.length + totalDeg row5TrueSymbolicSystem v ≤ 7 * j := by omega
        exact (ha p hp hp13 v hv).trans
          (div_sqrt_le_of_pow_le p (by linarith) hCa.le (by linarith) hQB' hB1 hn))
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

/-! ## Section 5: the finite-field Row 6 operator on the sine corner -/

section FiniteField

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- The clean Row 6 chart operator `P (B_b - (3 (1 - b) / (4 p)) + λ X) P` on the local set: the
sign operator `row6SignOp` without its `O(1/p)` scalar shift. -/
def row6CleanMat : Matrix (Spectral.localSet (ZMod p)) (Spectral.localSet (ZMod p)) ℝ :=
  QuartetWordExpansion.cleanSignOp (ZMod p) row6B +
    row6Lam • (Quartet.signProj (ZMod p) * Spectral.localX (ZMod p) * Quartet.signProj (ZMod p))

variable (p) in
/-- The scalar shift `(1 - b) · 3 / (4 p)` between `row6SignOp` and `row6CleanMat`. -/
def row6Shift : ℝ := (1 - row6B) * (3 / (4 * (p : ℝ)))

/-- `row6SignOp = row6CleanMat + (1 - b) 3 / (4 p) · P`, exactly. -/
theorem row6SignOp_eq (hp : p % 4 = 1) :
    row6SignOp p = row6CleanMat p + row6Shift p • Quartet.signProj (ZMod p) := by
  have h0 := QuartetWordExpansion.signOp_sub_cleanSignOp_eq_smul_signProj row6B p hp
  have h1 : Quartet.signOp row6B row6Lam 0 0 p = Quartet.signOp row6B 0 0 0 p +
      row6Lam • (Quartet.signProj (ZMod p) * Spectral.localX (ZMod p) *
        Quartet.signProj (ZMod p)) := by
    simp only [Quartet.signOp, Quartet.forcingY, zero_smul, add_zero, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [row6SignOp, h1, row6CleanMat, row6Shift, ← h0]
  abel

theorem abs_row6Shift_le : |row6Shift p| ≤ 1 / (p : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [row6Shift, abs_of_nonneg (by unfold row6B; positivity)]
  calc (1 - row6B) * (3 / (4 * (p : ℝ))) = (3 * (1 - row6B) / 4) * (1 / p) := by
        field_simp
    _ ≤ 1 * (1 / p) := mul_le_mul_of_nonneg_right (by norm_num [row6B]) (by positivity)
    _ = 1 / p := one_mul _

theorem primeRow5TrueRealization_PT1P (hp : p % 4 = 1) :
    (primeRow5TrueRealization p hp).evalG .det detWordPT1P =
      primeSineCornerSignProj p hp * primeSineCornerS p hp * primeSineCornerSignProj p hp := by
  rw [primeRow5TrueRealization_evalG_det]
  simp [evalDetWord, evalDetTail, detWordPT1P, evalChebT_zero, evalChebT_one', mul_assoc]

/-- On the sine corner, the Row 6 operator of `primeRow5TrueRealization` is the zero-extension
of `row6CleanMat`: `P T₂ P`, `P T₁ P = P s P` and `P Φ_{1,0} P` are the zero-extensions of
`(4/3) P (X² - 1/4) P`, `P X P` and `(2 / 3 b) P B₁ P`. -/
theorem row6Op_prime_val (hp : p % 4 = 1) :
    (row6Op (primeRow5TrueRealization p hp)).val = embedLocalToSquare (row6CleanMat p) := by
  have hq := card_zmod_mod_four p hp
  have hA : (row5ScaleA row6B • primeSineCornerPT2P p hp).val =
      embedLocalToSquare (QuartetWordExpansion.cleanQuartetA (ZMod p) row6B) := by
    rw [primeSineCornerPT2P, row5ScaleA_smul_sineCornerPT2P]
    rfl
  have hX : (primeSineCornerSignProj p hp * primeSineCornerS p hp *
      primeSineCornerSignProj p hp).val =
      embedLocalToSquare (Quartet.signProj (ZMod p) * Spectral.localX (ZMod p) *
        Quartet.signProj (ZMod p)) :=
    sineCornerSignProj_mul_S_mul_signProj_val hq
  have hY : (row5ScaleY row6B • (primeSineCornerSignProj p hp *
      (primeSineCornerPhi10 p hp * primeSineCornerSignProj p hp))).val =
      embedLocalToSquare (QuartetWordExpansion.cleanQuartetB (ZMod p) row6B) := by
    have e : row5ScaleY row6B • (primeSineCornerSignProj p hp *
        (primeSineCornerPhi10 p hp * primeSineCornerSignProj p hp)) =
        primeSineCornerSignProj p hp * (row5ScaleY row6B • primeSineCornerPhi10 p hp) *
          primeSineCornerSignProj p hp := by
      rw [mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [e, primeSineCornerPhi10, row5ScaleY_smul_sineCornerPhi10]
    exact ambientSignProj_mul_ambientMellinYSine_mul_ambientSignProj hq row6B
  rw [row6Op, Fin.sum_univ_three]
  simp only [row6Letter, row6SymLetter, row6Coeff, evalRaw, mul_one]
  rw [primeRow5TrueRealization_PT2P, primeRow5TrueRealization_PT1P,
    primeRow5TrueRealization_P, primeRow5TrueRealization_Phi10]
  rw [SineCorner.val_add, SineCorner.val_add, hA, SineCorner.val_smul, hX, hY, row6CleanMat,
    QuartetWordExpansion.cleanSignOp, embedLocalToSquare_add, embedLocalToSquare_add,
    embedLocalToSquare_smul]
  abel

theorem row6Op_prime_pow_val (hp : p % 4 = 1) {k : ℕ} (hk : 1 ≤ k) :
    (row6Op (primeRow5TrueRealization p hp) ^ k).val = embedLocalToSquare (row6CleanMat p ^ k) := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one, pow_one, row6Op_prime_val]
  | succ k _ ih =>
    rw [pow_succ, pow_succ, SineCorner.val_mul, ih, row6Op_prime_val, embedLocalToSquare_mul]

/-- **Finite-field identification**: for `k ≥ 1`, the sine-corner moments of the Row 6 operator
of `primeRow5TrueRealization` are the normalized chart traces of `row6CleanMat ^ k`. -/
theorem sineCornerTrace_row6Op_pow (hp : p % 4 = 1) {k : ℕ} (hk : 1 ≤ k) :
    sineCornerTrace p hp (row6Op (primeRow5TrueRealization p hp) ^ k) =
      (row6CleanMat p ^ k).trace / (Spectral.localSet (ZMod p)).card := by
  change (row6Op (primeRow5TrueRealization p hp) ^ k).val.trace / _ = _
  rw [row6Op_prime_pow_val hp hk, embedLocalToSquare_trace]

end FiniteField

/-! ## Section 6: the Row 6 operator in the amalgamated free product -/

section Model

/-- The projection `P` in `Row5AmalgAlg`. -/
abbrev row6ModelP : Row5AmalgAlg := row5AmalgL quartetSymModel.projection

/-- The Row 6 model operator `A₆ + λ X + Y₆` in `Row5AmalgAlg`. -/
def row6ModelOp : Row5AmalgAlg := row6Op row5AmalgTrueRealization

theorem row6ModelP_mul_self : row6ModelP * row6ModelP = row6ModelP := by
  rw [← map_mul]
  exact congrArg row5AmalgL (Subtype.ext quartetSymModel.proj)

theorem row5AmalgTrueRealization_PT1P :
    row5AmalgTrueRealization.evalG .det detWordPT1P = row6ModelP * row5AmalgU * row6ModelP := by
  change evalDetWord row5AmalgU row6ModelP detWordPT1P = _
  simp [evalDetWord, evalDetTail, detWordPT1P, evalChebT_zero, evalChebT_one', mul_assoc]

/-- The Row 6 model operator is
`(3 (1 - b) / 4) L(P T₂ P) + λ P s P + P ((3 b / 2) Φ_{1,0}) P` with `s = L(baseCoord)`. -/
theorem row6ModelOp_eq : row6ModelOp =
    row5ScaleA row6B • row5AmalgL quartetSymPT2P +
      row6Lam • (row6ModelP * row5AmalgU * row6ModelP) +
      row6ModelP * (row5ScaleY row6B • row5AmalgPhi10) * row6ModelP := by
  rw [row6ModelOp, row6Op, Fin.sum_univ_three]
  simp only [row6Letter, row6SymLetter, row6Coeff, evalRaw, mul_one]
  rw [row5AmalgTrueRealization_PT2P, row5AmalgTrueRealization_PT1P, row5AmalgTrueRealization_P,
    row5AmalgTrueRealization_Phi10]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]

theorem row6ModelP_mul_PT2P :
    row6ModelP * row5AmalgL quartetSymPT2P = row5AmalgL quartetSymPT2P := by
  rw [← map_mul, quartetSymPT2P_left]

theorem PT2P_mul_row6ModelP :
    row5AmalgL quartetSymPT2P * row6ModelP = row5AmalgL quartetSymPT2P := by
  rw [← map_mul, quartetSymPT2P_right]

theorem row6ModelP_mul_row6ModelOp : row6ModelP * row6ModelOp = row6ModelOp := by
  rw [row6ModelOp_eq]
  simp only [mul_add, mul_smul_comm, row6ModelP_mul_PT2P, ← mul_assoc, row6ModelP_mul_self]

theorem row6ModelOp_mul_row6ModelP : row6ModelOp * row6ModelP = row6ModelOp := by
  rw [row6ModelOp_eq]
  simp only [add_mul, smul_mul_assoc, PT2P_mul_row6ModelP, mul_assoc, row6ModelP_mul_self]

theorem amalgTrace_row6ModelP : amalgTrace row6ModelP = 1 / 6 := by
  rw [amalgTrace_apply, row5AmalgC_L, quartetSymE_projection, map_smul, quartetTau_one,
    smul_eq_mul, mul_one]

end Model

/-! ## Section 7: shifted moments -/

section Shift

/-- Binomial expansion of the shifted powers `(M e + x) ^ k` under a linear functional, for `x`
commuting with `e`. -/
theorem map_shift_pow {A : Type*} [Ring A] [Algebra ℝ A] (φ : A →ₗ[ℝ] ℝ) (e x : A)
    (hc : Commute x e) (M : ℝ) (k : ℕ) :
    φ ((M • e + x) ^ k) = ∑ m ∈ Finset.range (k + 1),
      (k.choose m : ℝ) * M ^ (k - m) * φ (x ^ m * e ^ (k - m)) := by
  rw [add_comm, (hc.smul_right M).add_pow, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_pow, mul_smul_comm, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, map_smul,
    smul_eq_mul]

/-- `∑_{m < k} C(k, m + 1) M^{k - m - 1} B^{m + 1} ≤ (M + B)^k`. -/
theorem sum_choose_succ_le_add_pow {M : ℝ} (B : ℝ) (hM : 0 ≤ M) (k : ℕ) :
    ∑ m ∈ Finset.range k, (k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) * B ^ (m + 1) ≤
      (M + B) ^ k := by
  rw [add_comm M B, add_pow, Finset.sum_range_succ']
  have h0 : 0 ≤ B ^ 0 * M ^ (k - 0) * (k.choose 0 : ℝ) := by positivity
  exact le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun m _ => by ring)) h0

theorem card_localSet_pos {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    (0 : ℝ) < (Spectral.localSet (ZMod p)).card := by
  have h := Spectral.four_mul_card_localSet (card_zmod_mod_four p hp)
  rw [ZMod.card] at h
  exact_mod_cast (by omega : 0 < (Spectral.localSet (ZMod p)).card)

/-- Finite side: `6 τ_p((M + L)^k) = 6 M^k + ∑_{m < k} C(k, m + 1) M^{k - m - 1} · 6 τ_p(L^{m + 1})`
for `L = row6CleanMat p`. -/
theorem six_trace_shift_row6CleanMat {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p)
    (M : ℝ) (k : ℕ) :
    6 * (((M • 1 + row6CleanMat p) ^ k).trace / (Spectral.localSet (ZMod p)).card) =
      6 * M ^ k + ∑ m ∈ Finset.range k, (k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) *
        (6 * ((row6CleanMat p ^ (m + 1)).trace / (Spectral.localSet (ZMod p)).card)) := by
  have hn := card_localSet_pos hp hp13
  have h := map_shift_pow (Matrix.traceLinearMap (Spectral.localSet (ZMod p)) ℝ ℝ) 1
    (row6CleanMat p) (Commute.one_right _) M k
  simp only [Matrix.traceLinearMap_apply, one_pow, mul_one] at h
  rw [h, Finset.sum_range_succ', add_div, Finset.sum_div, mul_add, Finset.mul_sum, pow_zero,
    Matrix.trace_one, Fintype.card_coe, Nat.choose_zero_right, Nat.sub_zero, add_comm]
  congr 1
  · rw [Nat.cast_one, one_mul, mul_div_assoc, div_self hn.ne', mul_one]
  · refine Finset.sum_congr rfl fun m _ => ?_
    ring

theorem row6ModelOp_pow_succ_mul_P_pow (n : ℕ) :
    ∀ j : ℕ, row6ModelOp ^ (n + 1) * row6ModelP ^ j = row6ModelOp ^ (n + 1)
  | 0 => by rw [pow_zero, mul_one]
  | j + 1 => by
    rw [pow_succ row6ModelP, ← mul_assoc, row6ModelOp_pow_succ_mul_P_pow n j, pow_succ,
      mul_assoc, row6ModelOp_mul_row6ModelP]

/-- Model side: `6 τ((M P + op)^k) = M^k + ∑_{m < k} C(k, m + 1) M^{k - m - 1} · 6 τ(op^{m + 1})`
for `k ≥ 1`, using `τ(P) = 1/6`. -/
theorem six_amalgTrace_shift_row6ModelOp (M : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    6 * amalgTrace ((M • row6ModelP + row6ModelOp) ^ k) =
      M ^ k + ∑ m ∈ Finset.range k, (k.choose (m + 1) : ℝ) * M ^ (k - (m + 1)) *
        (6 * amalgTrace (row6ModelOp ^ (m + 1))) := by
  have hc : Commute row6ModelOp row6ModelP :=
    row6ModelOp_mul_row6ModelP.trans row6ModelP_mul_row6ModelOp.symm
  have hP : IsIdempotentElem row6ModelP := row6ModelP_mul_self
  rw [map_shift_pow amalgTrace row6ModelP row6ModelOp hc M k, Finset.sum_range_succ', mul_add,
    Finset.mul_sum]
  simp only [row6ModelOp_pow_succ_mul_P_pow, pow_zero, one_mul, Nat.choose_zero_right,
    Nat.sub_zero, hP.pow_eq (show k ≠ 0 by omega), amalgTrace_row6ModelP]
  rw [add_comm, Nat.cast_one, one_mul]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun m _ => by ring

/-- **Shifted moment comparison for Row 6**: from `lem:marginal`, `thm:open` and the
non-retained deterministic paths, for every shift `M ≥ 0`,
`|6 τ_p((M + L_p)^k) - 5 M^k - 6 τ((M P + op)^k)| ≤ C (M + B)^k / √p` for all `k ≥ 1` and all
primes `p ≡ 1 (mod 4)` with `13 ≤ p`, where `L_p = row6CleanMat p` and `op = row6ModelOp`. The
`5 M^k` is the shift on the five-sixths of the chart outside the sign corner. -/
theorem row6_shift_comparison (hmarg : Paley.Mellin.MellinMarginalStmt)
    (hopen : Rows6To23.OpenWordCancellationStmt)
    (hnr : Row5DetRuleAndCenterComplete.NonRetainedDetTraceStmt) :
    ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → 13 ≤ p →
      ∀ M : ℝ, 0 ≤ M → ∀ k : ℕ, 1 ≤ k →
        |6 * (((M • 1 + row6CleanMat p) ^ k).trace / (Spectral.localSet (ZMod p)).card) -
            5 * M ^ k - 6 * amalgTrace ((M • row6ModelP + row6ModelOp) ^ k)| ≤
          C * (M + B) ^ k / Real.sqrt p := by
  obtain ⟨C, B, hC, hB, hcmp⟩ := row6_moment_comparison hmarg hopen hnr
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
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p))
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

/-! ## Section 8: Row 6 (`0.68030`, `thm:linear`) -/

section Row6

/-- The `O(1/p)` shift: `|τ_p((M + row6SignOp)^k) - τ_p((M + row6CleanMat)^k)| ≤ (2R)^k / √p`
with `R = M + row6Radius + 1`, unconditionally. -/
theorem abs_trace_row6SignOp_sub_clean_le {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (hp13 : 13 ≤ p) {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    |((M • 1 + row6SignOp p) ^ k).trace / (Spectral.localSet (ZMod p)).card -
        ((M • 1 + row6CleanMat p) ^ k).trace / (Spectral.localSet (ZMod p)).card| ≤
      (2 * (M + row6Radius + 1)) ^ k / Real.sqrt p := by
  have hq := card_zmod_mod_four p hp
  have hn := card_localSet_pos hp hp13
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  set R : ℝ := M + row6Radius + 1 with hR
  have hR1 : 1 ≤ R := by have := signRadius_nonneg row6B row6Lam 0 0; linarith
  have hc : |row6Shift p| ≤ 1 / (p : ℝ) := abs_row6Shift_le
  have hc1 : |row6Shift p| ≤ 1 := hc.trans (by rw [div_le_one hp0]; exact hp1)
  have hP : Quartet.matOpNormLe (Quartet.signProj (ZMod p)) 1 :=
    QuartetFreeMoments.matOpNormLe_of_isSymm_idempotent Quartet.signProj_isSymm
      (Quartet.signProj_mul_self hq)
  have hS : Quartet.matOpNormLe (row6SignOp p) row6Radius :=
    QuartetUnconditionalMellin.matOpNormLe_signOp_unconditional row6B row6Lam 0 0 p hp
  have hMS : Quartet.matOpNormLe (M • 1 + row6SignOp p) (|M| * 1 + row6Radius) :=
    Quartet.matOpNormLe_add (Quartet.matOpNormLe_smul Quartet.matOpNormLe_one M) hS
  have hcP := Quartet.matOpNormLe_smul hP (row6Shift p)
  have hdiff : (M • 1 + row6SignOp p) - (M • 1 + row6CleanMat p) =
      row6Shift p • Quartet.signProj (ZMod p) := by
    rw [row6SignOp_eq hp]
    abel
  have hclean : M • 1 + row6CleanMat p =
      (M • 1 + row6SignOp p) - row6Shift p • Quartet.signProj (ZMod p) := by
    rw [← hdiff, sub_sub_cancel]
  have hA : Quartet.matOpNormLe (M • 1 + row6SignOp p) R :=
    QuartetWordExpansion.matOpNormLe_of_le hMS (by rw [abs_of_nonneg hM]; linarith)
  have hB : Quartet.matOpNormLe (M • 1 + row6CleanMat p) R := by
    rw [hclean]
    exact QuartetWordExpansion.matOpNormLe_of_le (Quartet.matOpNormLe_sub hMS hcP)
      (by rw [abs_of_nonneg hM]; linarith)
  have hAB : Quartet.matOpNormLe ((M • 1 + row6SignOp p) - (M • 1 + row6CleanMat p))
      (|row6Shift p| * 1) := by
    rw [hdiff]
    exact hcP
  have htr := QuartetWordExpansion.abs_trace_pow_sub_pow_le hA hB hAB k
  rw [Fintype.card_coe] at htr
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine htr.trans ?_
  have hk2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hRk : R ^ (k - 1) ≤ R ^ k := pow_le_pow_right₀ hR1 (Nat.sub_le k 1)
  have hsq : Real.sqrt p ≤ p := by
    rw [Real.sqrt_le_left hp0.le]
    nlinarith
  have hsq0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hinv : |row6Shift p| ≤ 1 / Real.sqrt p :=
    hc.trans (one_div_le_one_div_of_le hsq0 hsq)
  have hRk0 : (0 : ℝ) ≤ R ^ (k - 1) := pow_nonneg (by linarith) _
  calc ((Spectral.localSet (ZMod p)).card : ℝ) * k * R ^ (k - 1) * (|row6Shift p| * 1)
      ≤ (Spectral.localSet (ZMod p)).card * 2 ^ k * R ^ k * (1 / Real.sqrt p) := by
        rw [mul_one]
        gcongr
    _ = (2 * R) ^ k / Real.sqrt p * (Spectral.localSet (ZMod p)).card := by
        rw [mul_pow]
        ring

/-- **The Row 6 model edge** (`lem:edge` with the degree-twenty polynomial and branch matrix of
the verification certificate): in the concrete amalgamated free product, the Row 6 operator
`A₆ + λ X + Y₆` compressed to its corner `P` has spectrum in `[-row6Radius, 0.35211]`, so its
shifted corner moments `6 τ((M P + A₆ + λ X + Y₆)^k)` (the corner trace `τ(· P) / τ(P)` with
`τ(P) = 1/6`) are at most `(M + 0.35211)^k` at `M = row6Radius`.

This is the only model-side input of Row 6 not proved in Lean: the certificate of `lem:branch`
at the Row 6 parameters has not been formalized, and no Lean file bounds the spectral edge of
this operator. -/
def Row6ModelEdgeStmt : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    6 * amalgTrace ((row6Radius • row6ModelP + row6ModelOp) ^ k) ≤ (row6Radius + row6Edge) ^ k

/-- The shifted sign-chart moments of Row 6 at the certified edge `0.35211`, from the three
arithmetic statements and the model edge. The bound holds for every `k`, not only at
`k = ⌈K log log p⌉`, with `N = 13`. -/
theorem signChartMoments_row6_of_marginal_open_det (hmarg : Paley.Mellin.MellinMarginalStmt)
    (hopen : Rows6To23.OpenWordCancellationStmt)
    (hnr : Row5DetRuleAndCenterComplete.NonRetainedDetTraceStmt) (hedge : Row6ModelEdgeStmt) :
    SignChartMoments row6B row6Lam 0 0 row6Radius row6Edge := by
  obtain ⟨C, B, hC, hB, hcmp⟩ := row6_shift_comparison hmarg hopen hnr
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

/-- **Row 6 (`0.68030`, `thm:linear`) from `lem:marginal`, `thm:open`, the non-retained
deterministic paths and the model edge.** All of the free probability, the operator algebra, the
model realization, the counting identity of `lem:rule` and the open-path expansion of
`lem:center` are discharged, exactly as for Row 5, by building the Row 6 operator inside the
Row 5 symbolic system and its concrete amalgamated free product. The one remaining model-side
input is `Row6ModelEdgeStmt`, the spectral edge `0.35211` of `lem:edge` at the Row 6
parameters. -/
theorem paleyCliqueConst_lt_68030_of_marginal_open_det_modelEdge
    (hmarg : Paley.Mellin.MellinMarginalStmt) (hopen : Rows6To23.OpenWordCancellationStmt)
    (hnr : Row5DetRuleAndCenterComplete.NonRetainedDetTraceStmt) (hedge : Row6ModelEdgeStmt) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_68030_of_chart_moments fun δ hδ =>
    (signChartMoments_row6_of_marginal_open_det hmarg hopen hnr hedge).mono
      (add_nonneg (signRadius_nonneg _ _ _ _) (by norm_num)) (by linarith)

end Row6

end Paley.FreeProb.Row6AmalgArithmeticBridge
