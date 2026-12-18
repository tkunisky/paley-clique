/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12FromOpenWordBridge
public import Paley.FreeProb.QuartetFreeMoments
import Mathlib.Tactic

/-!
# First and second moments of the compressed Row 12 operator

The first moment extends the polynomial trace functional by uniform approximation.
For second moments we keep track of the number of local conference factors.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12SecondMomentPush

open Row12FromOpenWordBridge QuartetFreeMoments
open Finset Filter Matrix Topology
open Paley.Tree Paley.FreeProb.FiveFaceCliqueBridge Paley.FreeProb.TwoCopiesRowLimitBridge
open Paley.FreeProb.Row12TwoCopyOperatorBridge Paley.FreeProb.Row12SpectralTailAndAnchorBridge
open Paley.FreeProb.Row12IndependentMarkBridge Paley.FreeProb.Row12DistinctTripleRepair
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.ChartToOpenPathComparison
open Paley.FreeProb.Row10AndRow7OpenWordBridge Paley.FreeProb.AmalgamatedCentering
open Paley.FreeProb.Row5DetAndAltOpenPaths Paley.FreeProb.Row5PunctureAndRuleCombinatorics
open Paley.Arithmetic.AppendixAAdmissible

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Entrywise error on the full Hasse interval. -/
def Approximates (G : ChebMat4) (δ : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ a c, |evalChebMat4 G t a c - row12G t a c| ≤ δ

private theorem quadError (hq : Fintype.card K % 4 = 1) (b : ℝ)
    {G : ChebMat4} {δ : ℝ} (hd : 0 ≤ δ) (hg : Approximates G δ)
    (v : Spectral.localSet K → ℝ) :
    |v ⬝ᵥ (chartCompressed chartShift b - row12PolyOp K b G) *ᵥ v| ≤ 64 * δ * (v ⬝ᵥ v) := by
  rw [chartCompressed_eq_row12Op, row12PolyOp]
  exact abs_quad_row12Op_sub_le hq b hd (fun x =>
    hg _ (abs_le.mp (abs_torusVertexV_le_two hq (localToUnit x)))) v

theorem abs_normTrace_chartCompressed_sub_poly_le (hq : Fintype.card K % 4 = 1) (b : ℝ)
    {G : ChebMat4} {δ : ℝ} (hd : 0 ≤ δ) (hg : Approximates G δ) :
    |normTrace (chartCompressed (K := K) chartShift b) -
      normTrace (row12PolyOp K b G)| ≤ 64 * δ := by
  let A := chartCompressed chartShift b - row12PolyOp K b G
  have h : ∀ i, |A i i| ≤ 64 * δ := fun i => by
    simpa [A, mulVec_single] using quadError hq b hd hg (Pi.single i 1)
  rw [normTrace, normTrace, ← sub_div, ← trace_sub, abs_div, Nat.abs_cast]
  change |A.trace| / _ ≤ _
  rcases isEmpty_or_nonempty (Spectral.localSet K) with he | he
  · simp [show 0 ≤ 64 * δ by positivity]
  rw [div_le_iff₀ (by positivity), Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [mul_comm] using Finset.sum_le_sum (s := univ) (fun i _ => h i)

private theorem eventualApprox {G : ChebMat4} {δ η : ℝ} (hd : 0 ≤ δ)
    (hg : Approximates G δ) (he : 0 < η) :
    ∃ N : ℕ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F % 4 = 1 → N ≤ Fintype.card F → ∀ b : ℝ,
      |normTrace (chartCompressed (K := F) chartShift b) - row12PolyLimitTrace G| <
        64 * δ + η := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((ht.const_div_atTop (row12PolyTraceErr G)).eventually (gt_mem_nhds he))
  refine ⟨max N 13, fun F _ _ _ hq hn b => ?_⟩
  exact lt_of_le_of_lt (abs_sub_le _ (normTrace (row12PolyOp F b G)) _)
    (add_lt_add_of_le_of_lt (abs_normTrace_chartCompressed_sub_poly_le hq b hd hg)
      ((abs_normTrace_row12PolyOp_sub_le hq (le_of_max_le_right hn) b G).trans_lt
        (hN _ (le_of_max_le_left hn))))

private theorem between {G H : ChebMat4} {δ γ η : ℝ} (hd : 0 ≤ δ) (hc : 0 ≤ γ)
    (hg : Approximates G δ) (hh : Approximates H γ) (he : 0 < η) :
    dist (row12PolyLimitTrace G) (row12PolyLimitTrace H) < 64 * δ + η + (64 * γ + η) := by
  obtain ⟨N, hN⟩ := eventualApprox hd hg he
  obtain ⟨M, hM⟩ := eventualApprox hc hh he
  obtain ⟨p, hp, hpr, h4⟩ := exists_prime_ge_and_mod_four (max N M)
  let : Fact p.Prime := ⟨hpr⟩
  have hq : Fintype.card (ZMod p) % 4 = 1 := by rwa [ZMod.card]
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_sub_le _ (normTrace (chartCompressed (K := ZMod p)
    chartShift 0)) _) (add_lt_add ?_ ?_)
  · rw [abs_sub_comm]
    exact hN _ hq (by rw [ZMod.card]; omega) 0
  · exact hM _ hq (by rw [ZMod.card]; omega) 0

/-- A symmetric polynomial approximation at tolerance 1/(n+1). -/
def kernelApprox (n : ℕ) : ChebMat4 :=
  (exists_chebMat4_approx (δ := 1 / ((n : ℝ) + 1)) (by positivity)).choose

private theorem kernelApprox_spec (n : ℕ) :
    Approximates (kernelApprox n) (1 / ((n : ℝ) + 1)) :=
  (exists_chebMat4_approx (δ := 1 / ((n : ℝ) + 1)) (by positivity)).choose_spec.2

theorem exists_row12PolyLimitTrace_limit :
    ∃ L, Tendsto (fun n => row12PolyLimitTrace (kernelApprox n)) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 256 by positivity)))
  refine ⟨N, fun m hm n hn => ?_⟩
  apply (between (by positivity) (by positivity) (kernelApprox_spec m) (kernelApprox_spec n)
    (show 0 < ε / 4 by positivity)).trans
  linarith [show 1 / ((m : ℝ) + 1) < ε / 256 from hN m hm,
    show 1 / ((n : ℝ) + 1) < ε / 256 from hN n hn]

/-- The continuous extension of the polynomial first moment. -/
def row12TrueLimitTrace : ℝ := exists_row12PolyLimitTrace_limit.choose

theorem tendsto_row12PolyLimitTrace :
    Tendsto (fun n => row12PolyLimitTrace (kernelApprox n)) atTop (𝓝 row12TrueLimitTrace) :=
  exists_row12PolyLimitTrace_limit.choose_spec

theorem uniform_first_moment {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F % 4 = 1 → N ≤ Fintype.card F → ∀ b : ℝ,
      |normTrace (chartCompressed (K := F) chartShift b) - row12TrueLimitTrace| < ε := by
  obtain ⟨n, hn, hn'⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 128 by positivity))).and
    (Metric.tendsto_nhds.1 tendsto_row12PolyLimitTrace (ε / 4) (by positivity))).exists
  obtain ⟨N, hN⟩ := eventualApprox (by positivity) (kernelApprox_spec n)
    (show 0 < ε / 4 by positivity)
  refine ⟨N, fun F _ _ _ hq hF b => ?_⟩
  rw [Real.dist_eq] at hn'
  apply lt_of_le_of_lt (abs_sub_le _ (row12PolyLimitTrace (kernelApprox n)) _)
  linarith [hN F hq hF b, show 1 / ((n : ℝ) + 1) < ε / 128 from hn]

private theorem traceSub {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    normTrace (A - B) = normTrace A - normTrace B := by
  rw [normTrace, trace_sub, sub_div]; rfl

theorem uniform_shifted_first_moment {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F % 4 = 1 → N ≤ Fintype.card F → ∀ b M : ℝ,
      |normTrace (M • 1 - chartCompressed (K := F) chartShift b) -
        (M - row12TrueLimitTrace)| < ε := by
  obtain ⟨N, hN⟩ := uniform_first_moment he
  refine ⟨max N 13, fun F _ _ _ hq hn b M => ?_⟩
  rw [traceSub, normTrace_smul', normTrace_one' hq (le_of_max_le_right hn), mul_one,
    sub_sub_sub_cancel_left, abs_sub_comm]
  exact hN F hq (le_of_max_le_left hn) b

section Stability

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {R Δ : ℝ}

private theorem quadOfNorm (h : Quartet.matOpNormLe A R) (v : ι → ℝ) :
    |v ⬝ᵥ A *ᵥ v| ≤ R * (v ⬝ᵥ v) := by
  have hv := Quartet.dotProduct_self_nonneg v
  have hcs : (v ⬝ᵥ A *ᵥ v) ^ 2 ≤ (v ⬝ᵥ v) * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq univ v (A *ᵥ v)
  apply abs_le_of_sq_le_sq _ (mul_nonneg h.1 hv)
  exact hcs.trans ((mul_le_mul_of_nonneg_left (h.2 v) hv).trans_eq (by ring))

private theorem squareBound (hA : A.IsHermitian) (_hr : 0 ≤ R)
    (h : ∀ v, |v ⬝ᵥ A *ᵥ v| ≤ R * (v ⬝ᵥ v)) :
    normTrace (A * A) ≤ R ^ 2 := by
  classical
  have heig : ∀ i, |hA.eigenvalues i| ≤ R := fun i => by
    let v : ι → ℝ := ⇑(hA.eigenvectorBasis i)
    have hv : v ⬝ᵥ v = 1 := by
      have hu := hA.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at hu
      have hs := congrArg (fun r : ℝ => r ^ 2) hu
      rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _), one_pow] at hs
      simpa [v, dotProduct, sq, Real.norm_eq_abs, sq_abs] using hs
    have hev : A *ᵥ v = hA.eigenvalues i • v := by
      simpa [v] using hA.mulVec_eigenvectorBasis i
    simpa only [hev, dotProduct_smul, smul_eq_mul, hv, mul_one] using h v
  rcases isEmpty_or_nonempty ι with he | he
  · simp [normTrace, sq_nonneg]
  rw [normTrace, ← sq, div_le_iff₀ (by positivity)]
  conv_lhs => rw [← specFun_id hA, ← specFun_pow, trace_specFun]
  change ∑ i, hA.eigenvalues i ^ 2 ≤ _
  calc
    _ ≤ ∑ _i : ι, R ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (heig i) 2
    _ = _ := by simp [mul_comm]

private theorem squareStability (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hr : 0 ≤ R) (hd : 0 ≤ Δ)
    (hs : ∀ v, |v ⬝ᵥ (A + B) *ᵥ v| ≤ 2 * R * (v ⬝ᵥ v))
    (he : ∀ v, |v ⬝ᵥ (A - B) *ᵥ v| ≤ Δ * (v ⬝ᵥ v)) [DecidableEq ι] :
    |normTrace (A ^ 2) - normTrace (B ^ 2)| ≤ 2 * R * Δ := by
  have ht : normTrace (A ^ 2) - normTrace (B ^ 2) = normTrace ((A + B) * (A - B)) := by
    simp only [normTrace, sq, Matrix.add_mul, Matrix.mul_sub, trace_add, trace_sub,
      trace_mul_comm B A]
    ring
  rw [ht]
  apply abs_le_of_sq_le_sq _ (by positivity)
  have h₁ := ha.add hb
  have h₂ := ha.sub hb
  rw [mul_pow]
  exact (normTrace_mul_sq_le (isSymm_of_isHermitian h₁) (isSymm_of_isHermitian h₂)).trans
    (mul_le_mul (squareBound h₁ (by positivity) hs) (squareBound h₂ hd he)
      (normTrace_mul_self_nonneg (isSymm_of_isHermitian h₂)) (sq_nonneg _))

theorem abs_normTrace_sq_sub_le [DecidableEq ι] (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hA : Quartet.matOpNormLe A R) (hB : Quartet.matOpNormLe B R)
    (he : Quartet.matOpNormLe (A - B) Δ) :
    |normTrace (A ^ 2) - normTrace (B ^ 2)| ≤ 2 * R * Δ := by
  apply squareStability ha hb hA.1 he.1 _ (quadOfNorm he)
  rw [two_mul]
  exact quadOfNorm (Quartet.matOpNormLe_add hA hB)

end Stability

theorem abs_normTrace_chartCompressed_sq_sub_poly_le (hq : Fintype.card K % 4 = 1)
    (b : ℝ) {G : ChebMat4} (hs : ∀ a c, G a c = G c a)
    {δ : ℝ} (hd : 0 ≤ δ) (hg : Approximates G δ) :
    |normTrace (chartCompressed (K := K) chartShift b ^ 2) - normTrace (row12PolyOp K b G ^ 2)| ≤
      2 * ((row12PolyWord G).opNorm b b + 64 * δ) * (64 * δ) := by
  obtain ⟨_, -, -, hn⟩ := PolyWord.exists_localOpenLift b b hq (row12PolyWord G)
  rw [chartWordMat_row12PolyWord hq] at hn
  have hn0 := hn.1
  refine squareStability (chartCompressed_isHermitian hq chartShift b)
    (row12PolyOp_isHermitian hq b hs) (by positivity) (by positivity) ?_ (quadError hq b hd hg)
  intro v
  rw [show chartCompressed chartShift b + row12PolyOp K b G =
    (chartCompressed chartShift b - row12PolyOp K b G) +
      (row12PolyOp K b G + row12PolyOp K b G) by abel, add_mulVec, dotProduct_add]
  apply (abs_add_le _ _).trans
  apply (add_le_add (quadError hq b hd hg v)
    (quadOfNorm (Quartet.matOpNormLe_add hn hn) v)).trans
  linarith [mul_nonneg hd (Quartet.dotProduct_self_nonneg v)]

theorem shifted_square (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (M : ℝ) (A : ChartMat K) :
    normTrace ((M • 1 - A) ^ 2) = M ^ 2 - 2 * M * normTrace A + normTrace (A ^ 2) := by
  rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    traceSub, traceSub, traceSub,
    normTrace_smul', normTrace_smul', normTrace_smul', normTrace_one' hq h13, sq A]
  ring

theorem shifted_poly_square_error (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b M : ℝ) (G : ChebMat4) :
    |normTrace ((M • 1 - row12PolyOp K b G) ^ 2) -
      (M ^ 2 - 2 * M * row12PolyLimitTrace G + normTrace (row12PolyOp K b G ^ 2))| ≤
      2 * |M| * row12PolyTraceErr G / Real.sqrt (Fintype.card K) := by
  rw [shifted_square hq h13, add_sub_add_right_eq_sub, sub_sub_sub_cancel_left,
    ← mul_sub, abs_mul, abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (abs_normTrace_row12PolyOp_sub_le hq h13 b G) (by positivity)

/-! ## Polynomial blocks -/

open Polynomial

/-- Polynomial represented by a Chebyshev list, including the degree-zero convention. -/
def asPoly (l : List (ℝ × ℕ)) : ℝ[X] :=
  (l.map fun p => C p.1 * (Chebyshev.U ℝ ((p.2 - 1 : ℕ) : ℤ)).comp (X * C (1 / 2))).sum

theorem eval_asPoly (l : List (ℝ × ℕ)) (t : ℝ) :
    (asPoly l).eval t = evalChebList l t := by
  induction l with
  | nil => simp [asPoly, evalChebList]
  | cons p l ih =>
    simp only [asPoly, List.map_cons, List.sum_cons, eval_add, eval_mul, eval_C, eval_comp,
      eval_X, evalChebList_cons] at ih ⊢
    rw [ih, mul_one_div]

/-- Diagonal polynomial in the local vertex. -/
def D (K : Type) [Field K] [Fintype K] [DecidableEq K] (p : ℝ[X]) : ChartMat K :=
  Matrix.diagonal fun x => p.eval (Quartet.vertexV K x)

/-- Semicircle moment, the constant Chebyshev-U coefficient. -/
def mean (p : ℝ[X]) : ℝ := chebListMean (exists_chebList_eq_poly p).choose

/-- Sato–Tate error coefficient. -/
def err (p : ℝ[X]) : ℝ := chebListErr (exists_chebList_eq_poly p).choose

theorem D_mul (p r : ℝ[X]) : D K p * D K r = D K (p * r) := by
  simp only [D, diagonal_mul_diagonal, eval_mul]

theorem D_one : D K 1 = 1 := by
  simp [D]

theorem abs_trace_D (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p : ℝ[X]) : |normTrace (D K p) - mean p| ≤ err p / Real.sqrt (Fintype.card K) := by
  have h := abs_normTrace_evalChebList_sub_le hq h13 (exists_chebList_eq_poly p).choose
  simp only [(exists_chebList_eq_poly p).choose_spec.2] at h
  exact h

theorem abs_trace_DD (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p r : ℝ[X]) :
    |normTrace (D K p * D K r) - mean (p * r)| ≤ err (p * r) / Real.sqrt (Fintype.card K) := by
  rw [D_mul]
  exact abs_trace_D hq h13 _

theorem trace_DXD (hq : Fintype.card K % 4 = 1) (p r : ℝ[X]) :
    normTrace (D K p * Spectral.localX K * D K r) = 0 := by
  have hz : ∀ x, Spectral.localX K x x = 0 := fun x =>
    sq_eq_zero_iff.mp (by simpa using localX_apply_sq hq x x)
  simp [D, normTrace, trace, diagonal_mul, mul_diagonal, hz]

/-- The same zero-diagonal cancellation handles a single interpolated pair operator. -/
theorem trace_DBD (b : ℝ) (p r : ℝ[X]) :
    normTrace (D K p * Quartet.opBb K b * D K r) = 0 := by
  simp [D, normTrace, trace, diagonal_mul, mul_diagonal, Quartet.opBb, Quartet.opB0,
    Quartet.opB1]

/-- A bound for a polynomial trace at every admissible field size. -/
def cap (p : ℝ[X]) : ℝ := |mean p| + err p

/-- The two-edge error includes the missing diagonal and the exact chart size correction. -/
def pairErr (p r : ℝ[X]) : ℝ :=
  (err p * |mean r| + cap p * err r) / 4 + (5 / 4 * (cap p * cap r) + cap (p * r))

theorem abs_trace_DXDX (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p r : ℝ[X]) :
    |normTrace (D K p * Spectral.localX K * D K r * Spectral.localX K) -
      1 / 4 * (mean p * mean r)| ≤ pairErr p r / Real.sqrt (Fintype.card K) := by
  let q : ℝ := Fintype.card K
  let s := Real.sqrt q
  have hqR : 13 ≤ q := by unfold q; exact_mod_cast h13
  have hs : 1 ≤ s := by
    unfold s
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hsq : s ^ 2 = q := Real.sq_sqrt (by linarith)
  have hpos : 0 < s := by linarith
  have hq0 : 0 < q := by linarith
  have hcard : 4 * ((Spectral.localSet K).card : ℝ) + 5 = q := by
    have := Spectral.four_mul_card_localSet hq
    unfold q
    exact_mod_cast (show 4 * (Spectral.localSet K).card + 5 = Fintype.card K by omega)
  let T := fun a => normTrace (D K a)
  have ht (a) : |T a - mean a| ≤ err a / s := abs_trace_D hq h13 a
  have he (a) : 0 ≤ err a := chebListErr_nonneg _
  have hc (a) : |T a| ≤ cap a := by
    unfold cap
    linarith [abs_sub_abs_le_abs_sub (T a) (mean a), ht a, div_le_self (he a) hs]
  have hc0 (a) := (abs_nonneg _).trans (hc a)
  have hprod : |T p * T r - mean p * mean r| ≤
      (err p * |mean r| + cap p * err r) / s := by
    rw [show T p * T r - mean p * mean r =
      (T p - mean p) * mean r + T p * (T r - mean r) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_right (ht p) (abs_nonneg _))
      (mul_le_mul (hc p) (ht r) (abs_nonneg _) (hc0 p))).trans_eq (by ring)
  have hrem : |5 / 4 * (T p * T r) + T (p * r)| ≤ 5 / 4 * (cap p * cap r) + cap (p * r) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul (hc p) (hc r) (abs_nonneg _) (hc0 p)) (by norm_num)) (hc _)
  have hd : normTrace (D K p * Spectral.localX K * D K r * Spectral.localX K) =
      (Spectral.localSet K).card / q * (T p * T r) - q⁻¹ * T (p * r) := by
    simp only [D, normTrace_diag_X_diag_X hq, T, q, eval_mul]
  rw [hd, show (Spectral.localSet K).card / q * (T p * T r) - q⁻¹ * T (p * r) -
      1 / 4 * (mean p * mean r) = (T p * T r - mean p * mean r) / 4 -
        (5 / 4 * (T p * T r) + T (p * r)) / q by
    rw [show ((Spectral.localSet K).card : ℝ) = (q - 5) / 4 by linarith]
    field_simp
    ring]
  apply (abs_sub _ _).trans
  rw [abs_div, abs_div, abs_of_pos hq0, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hr := div_le_div₀ ((abs_nonneg _).trans hrem) hrem hpos (show s ≤ q by nlinarith)
  unfold pairErr
  exact (add_le_add (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 4))
    hr).trans_eq (by unfold s q; ring)

theorem abs_trace_XDXD (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (p r : ℝ[X]) :
    |normTrace (Spectral.localX K * D K p * Spectral.localX K * D K r) -
      1 / 4 * (mean r * mean p)| ≤ pairErr r p / Real.sqrt (Fintype.card K) := by
  rw [normTrace, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact abs_trace_DXDX hq h13 r p

/-! ## Expansion into diagonal, single-edge, double-edge and marked blocks -/

/-- Each summand before taking products. -/
inductive Block where
  | diag (p : ℝ[X])
  | edge (p r : ℝ[X])
  | two (p r s : ℝ[X])
  | marked (p r : ℝ[X])

/-- Realization on a finite chart. -/
def realize (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) : Block → ChartMat K
  | .diag p => D K p
  | .edge p r => D K p * Spectral.localX K * D K r
  | .two p r s => D K p * Spectral.localX K * D K r * Spectral.localX K * D K s
  | .marked p r => D K p * Quartet.opBb K b * D K r

/-- The two scalar lift polynomials. -/
def liftPoly : Fin 2 → ℝ[X] := ![1, X - C (5 / 8)]

theorem D_liftPoly (i : Fin 2) : D K (liftPoly i) = liftCol K chartShift i := by
  fin_cases i
  · exact D_one
  · simp [liftPoly, liftCol, D, diagF, chartShift]

/-- The four quadrants of the kernel. -/
def frameBlock (G : ChebMat4) (i j : Fin 4) : Block :=
  let p := liftPoly (Fin.ofNat 2 i.val)
  let r := asPoly (G i j)
  let s := liftPoly (Fin.ofNat 2 j.val)
  if i.val < 2 then
    if j.val < 2 then .diag (p * r * s) else .edge (p * r) s
  else
    if j.val < 2 then .edge p (r * s) else .two p r s

private theorem D_asPoly (l : List (ℝ × ℕ)) :
    D K (asPoly l) = Matrix.diagonal fun x => evalChebList l (Quartet.vertexV K x) := by
  simp only [D, eval_asPoly]

theorem realize_frameBlock (b : ℝ) (G : ChebMat4) (i j : Fin 4) :
    realize K b (frameBlock G i j) =
      frameColT K chartShift i *
        Matrix.diagonal (fun x => evalChebMat4 G (Quartet.vertexV K x) i j) *
        frameCol K chartShift j := by
  fin_cases i <;> fin_cases j <;>
    simp [frameBlock, realize, ← D_mul, D_liftPoly, D_asPoly, liftCol, frameColT,
      frameCol, evalChebMat4, Matrix.mul_assoc, Fin.ofNat]

/-- Four terms per right-hand side entry and one per kernel entry. -/
abbrev Index := (Fin 2 × Fin 2 × Fin 4) ⊕ (Fin 4 × Fin 4)

/-- Coefficient and block of each term, with the kernel subtracted. -/
def term (G : ChebMat4) : Index → ℝ × Block
  | .inr (i, j) => (-1, frameBlock G i j)
  | .inl (i, j, k) =>
    let p := liftPoly i
    let r := liftPoly j
    ![(fiveCertZ * fiveCertP i j + fiveCertN i j, Block.diag (p * r)),
      (-fiveCertP i j, Block.marked p r),
      (-(fiveCertLam * fiveCertP i j), Block.edge p r),
      (fiveCertN i j, Block.two p 1 r)] k

private theorem rhs_terms (b : ℝ) (G : ChebMat4) (i j : Fin 2) :
    (∑ k : Fin 4, (term G (.inl (i, j, k))).1 • realize K b (term G (.inl (i, j, k))).2) =
      fiveCertP i j • (liftCol K chartShift i * chartAplus K b * liftCol K chartShift j) +
      fiveCertN i j • (liftCol K chartShift i * chartAminus K * liftCol K chartShift j) := by
  simp [Fin.sum_univ_four, term, realize, ← D_mul, D_liftPoly, D_one, chartAplus, chartAminus,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc, smul_sub, smul_add, smul_smul, add_smul, mul_comm]
  abel

theorem row12PolyOp_expansion (hq : Fintype.card K % 4 = 1) (b : ℝ) (G : ChebMat4) :
    row12PolyOp K b G = ∑ i : Index, (term G i).1 • realize K b (term G i).2 := by
  rw [row12PolyOp, row12Op, row12CompressedRHS_eq, row12CompressedLHS_eq hq,
    Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, rhs_terms]
  simp [term, realize_frameBlock, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- A value and an error coefficient for every product with at most two ordinary edges
or one isolated mark. The remaining products are retained in the finite-field remainder. -/
def prediction : Block → Block → Option (ℝ × ℝ)
  | .diag p, .diag r => some (mean (p * r), err (p * r))
  | .diag _, .edge .. | .edge .., .diag _ | .diag _, .marked .. | .marked .., .diag _ =>
    some (0, 0)
  | .diag p, .two a c d => some (1 / 4 * (mean (d * (p * a)) * mean c), pairErr (d * (p * a)) c)
  | .two a c d, .diag p => some (1 / 4 * (mean ((d * p) * a) * mean c), pairErr ((d * p) * a) c)
  | .edge a c, .edge d e => some (1 / 4 * (mean (e * a) * mean (c * d)), pairErr (e * a) (c * d))
  | _, _ => none

private theorem rotate (A B : ChartMat K) : normTrace (A * B) = normTrace (B * A) := by
  rw [normTrace, trace_mul_comm]; rfl

private theorem two_bound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (a c d : ℝ[X]) :
    |normTrace (D K a * Spectral.localX K * D K c * Spectral.localX K * D K d) -
      1 / 4 * (mean (d * a) * mean c)| ≤ pairErr (d * a) c / Real.sqrt (Fintype.card K) := by
  rw [rotate, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D_mul]
  exact abs_trace_DXDX hq h13 _ _

theorem prediction_bound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b : ℝ) (u v : Block) {x e : ℝ} (h : prediction u v = some (x, e)) :
    |normTrace (realize K b u * realize K b v) - x| ≤ e / Real.sqrt (Fintype.card K) := by
  cases u <;> cases v <;>
    simp only [prediction, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  · exact abs_trace_DD hq h13 _ _
  · simp only [realize, ← Matrix.mul_assoc, D_mul, trace_DXD hq]
    simp
  · simp only [realize, ← Matrix.mul_assoc, D_mul]
    exact two_bound hq h13 _ _ _
  · simp only [realize, ← Matrix.mul_assoc, D_mul, trace_DBD]
    simp
  · rw [realize, realize, Matrix.mul_assoc, D_mul, trace_DXD hq]
    simp
  · simp only [realize, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (D K _) (D K _), D_mul]
    exact two_bound hq h13 _ _ _
  · rw [realize, realize, Matrix.mul_assoc, D_mul]
    exact two_bound hq h13 _ _ _
  · rw [realize, realize, Matrix.mul_assoc, D_mul, trace_DBD]
    simp

/-- The known part of the second moment. -/
def knownSquare (G : ChebMat4) : ℝ :=
  ∑ i : Index, ∑ j : Index, (term G i).1 * (term G j).1 *
    ((prediction (term G i).2 (term G j).2).getD (0, 0)).1

/-- Error coefficient for the known part. -/
def squareErr (G : ChebMat4) : ℝ :=
  ∑ i : Index, ∑ j : Index, |(term G i).1 * (term G j).1| *
    ((prediction (term G i).2 (term G j).2).getD (0, 0)).2

/-- Products with three or four edges, or a mark paired with another nondiagonal block. -/
def remainder (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) (G : ChebMat4) : ℝ :=
  ∑ i : Index, ∑ j : Index, (term G i).1 * (term G j).1 *
    if (prediction (term G i).2 (term G j).2).isSome then 0
    else normTrace (realize K b (term G i).2 * realize K b (term G j).2)

private theorem traceSum {α : Type} [Fintype α] (f : α → ChartMat K) :
    normTrace (∑ i, f i) = ∑ i, normTrace (f i) := by
  simp only [normTrace, trace_sum, Finset.sum_div]

private theorem weighted (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b w : ℝ) (u v : Block) :
    let t := normTrace (realize K b u * realize K b v)
    let o := prediction u v
    |w * t - w * (o.getD (0, 0)).1 - w * (if o.isSome then 0 else t)| ≤
      |w| * (o.getD (0, 0)).2 / Real.sqrt (Fintype.card K) := by
  dsimp only
  cases h : prediction u v with
  | none => simp
  | some z =>
    obtain ⟨x, e⟩ := z
    simp only [Option.getD_some, Option.isSome_some, ↓reduceIte, mul_zero, sub_zero,
      ← mul_sub, abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (prediction_bound hq h13 b u v h) (abs_nonneg _)

theorem poly_square_bound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b : ℝ) (G : ChebMat4) :
    |normTrace (row12PolyOp K b G ^ 2) - knownSquare G - remainder K b G| ≤
      squareErr G / Real.sqrt (Fintype.card K) := by
  rw [sq, row12PolyOp_expansion hq]
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    traceSum, normTrace_smul', knownSquare, remainder, squareErr, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [rotate]
  exact weighted hq h13 b _ _ _

theorem true_square_bound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (b : ℝ) {G : ChebMat4} (hs : ∀ a c, G a c = G c a)
    {δ : ℝ} (hd : 0 ≤ δ) (hg : Approximates G δ) :
    |normTrace (chartCompressed (K := K) chartShift b ^ 2) - knownSquare G - remainder K b G| ≤
      2 * ((row12PolyWord G).opNorm b b + 64 * δ) * (64 * δ) +
        squareErr G / Real.sqrt (Fintype.card K) := by
  rw [← sub_add_eq_sub_sub]
  have h := poly_square_bound hq h13 b G
  rw [← sub_add_eq_sub_sub] at h
  exact (abs_sub_le _ (normTrace (row12PolyOp K b G ^ 2)) _).trans
    (add_le_add (abs_normTrace_chartCompressed_sq_sub_poly_le hq b hs hd hg) h)

/-! ## Frozen endpoint -/

theorem row5_frozen_of_row12 (h : paleyCliqueConst < ((5 / 8 : ℝ) : EReal)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  constructor
  · apply (paleyCliqueConst_lt_of_fiveEighths_le _ h).le
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num

theorem rows5To12_full_of_row12 (h : paleyCliqueConst < ((5 / 8 : ℝ) : EReal)) :
    (paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ)) ∧
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66936 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66066 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  ⟨row5_frozen_of_row12 h, rows5To12_of_row12 h⟩


/-! ## A polynomial sandwich for the true first moment

The upper kernel is Q − R by completing the square. For the lower kernel L we certify
positive definiteness of the block matrix with diagonal blocks Q and R − L and cross
block R. All Bernstein controls below use the change of variables t = 4z − 2.
-/

section Certificate

private def rNum : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2463219850, 878427657, -423500000, -119071260;
     878427657, 1102438139, -119071260, -33486145;
     -423500000, -119071260, 6962057780, 2820944682;
     -119071260, -33486145, 2820944682, 4767268444]

private theorem r_entry (i j : Fin 4) : fiveCertR i j = (rNum i j : ℝ) / 10000000000 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [fiveCertR, twoCopiesR, twoCopiesTensor, twoCopiesBlock, twoCopiesRminus,
      fiveCertRplus, fiveCertP, fiveCertN, rNum]

-- At integer nodes the rescaled Chebyshev recurrence is integral.
private def nodeT (z : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 2 * z - 1
  | k + 2 => (4 * z - 2) * nodeT z (k + 1) - nodeT z k

private theorem cast_nodeT (z : ℤ) (k : ℕ) :
    (nodeT z k : ℝ) = chebHalf k (4 * z - 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [nodeT, chebHalf]
    | 1 => simp [nodeT, chebHalf]; ring
    | k + 2 =>
      rw [nodeT, chebHalf]
      push_cast
      rw [ih (k + 1) (by omega), ih k (by omega)]

private def nodeSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => nodeSum f k + f k

private theorem cast_nodeSum (f : ℕ → ℤ) (d : ℕ) :
    (nodeSum f d : ℝ) = ∑ k ∈ range d, (f k : ℝ) := by
  induction d with
  | zero => simp [nodeSum]
  | succ d ih => rw [nodeSum, Int.cast_add, ih, sum_range_succ]

private abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ

private def nodeCheck (A B : ℕ → Mat8) (l : Fin 10) (i j : Fin 8) : Prop :=
  let z : ℤ := l.val
  nodeSum (fun k => nodeT z k * B k i j) 10 =
    nodeSum (fun k => z ^ k * (1 - z) ^ (9 - k) * ((9 : ℕ).choose k : ℤ) * A k i j) 10

private instance (A B : ℕ → Mat8) (l : Fin 10) (i j : Fin 8) :
    Decidable (nodeCheck A B l i j) := by unfold nodeCheck; infer_instance

private def realCoeffs (B : ℕ → Mat8) (q : ℝ) (k : ℕ) : Matrix (Fin 8) (Fin 8) ℝ :=
  q⁻¹ • (B k).map (↑)

private theorem nodes_posDef (A : Fin 10 → Mat8) (B : ℕ → Mat8) (q : ℝ) (hq : 0 < q)
    (hs : ∀ k i j, A k j i = A k i j)
    (hc : verifyBernstein 9 2 (controlFamily A) = true)
    (he : ∀ l i j, nodeCheck (controlFamily A) B l i j)
    {t : ℝ} (ht : -2 ≤ t) (hu : t ≤ 2) :
    (chebMatrix 9 (realCoeffs B q) t).PosDef := by
  have hsym (k : ℕ) (hk : k ≤ 9) : (controlFamily A k).IsSymm := by
    rw [controlFamily, dite_eq_left (Nat.lt_succ_of_le hk)]
    exact IsSymm.ext (hs _)
  refine chebMatrix_posDef_of_nodes _ _ (z := fun l => l.val) hsym hc hq ?_ ?_ ht hu
  · intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℝ) hij)
  intro l
  ext i j
  have h := he l i j
  unfold nodeCheck at h
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  simp only [cast_nodeSum, Int.cast_mul, cast_nodeT, Int.cast_pow, Int.cast_sub, Int.cast_one,
    Int.cast_natCast] at h'
  simp only [chebMatrix, realCoeffs, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    map_apply, intBernstein, bernsteinEval, bernsteinBasis, Finset.mul_sum]
  refine Eq.trans ?_ h'
  refine sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, ← mul_assoc q, mul_inv_cancel₀ hq.ne', one_mul]

private theorem checkAll (p : Fin 10 → Fin 8 → Fin 8 → Prop)
    [∀ k i j, Decidable (p k i j)]
    (h : ((List.finRange 10).all fun k => (List.finRange 8).all fun i =>
      (List.finRange 8).all fun j => decide (p k i j)) = true) : ∀ k i j, p k i j := by
  simpa [List.all_eq_true] using h


private def lowerNum : ℕ → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![-474125, -125000, 0, 0;
            -125000, -200000, 0, 0;
            0, 0, -8000, 0;
            0, 0, 0, -6000]
  | 1 => !![500000, 400000, 0, 0;
            400000, 0, 0, 0;
            0, 0, 15000, 0;
            0, 0, 0, 0]
  | 2 => !![-384000, 0, 0, 0;
            0, 0, 0, 0;
            0, 0, 0, 0;
            0, 0, 0, 0]
  | _ => 0

private def flatten : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv

private def coeff (k : ℕ) : Mat8 :=
  let R := if k = 0 then (63 : ℤ) • rNum else 0
  let Q := (6300000 : ℤ) • fiveCertNumerators (Fin.ofNat 10 k)
  (fromBlocks Q R R (R - (6300000 : ℤ) • lowerNum k)).submatrix flatten.symm flatten.symm

private def control0 : Mat8 :=
    !![45290700000, 75480300000, -48031200000, -27732600000, 155182850550, 55340942391,
       -26680500000, -7501489380;
       75480300000, 335569500000, -55395900000, -37611000000, 55340942391, 69453602757,
       -7501489380, -2109627135;
       -48031200000, -55395900000, 372254400000, 187362000000, -26680500000, -7501489380,
       438609640140, 177719514966;
       -27732600000, -37611000000, 187362000000, 307364400000, -7501489380, -2109627135,
       177719514966, 300337911972;
       155182850550, 55340942391, -26680500000, -7501489380, 8711370350550, 3362840942391,
       -26680500000, -7501489380;
       55340942391, 69453602757, -7501489380, -2109627135, 3362840942391, 1329453602757,
       -7501489380, -2109627135;
       -26680500000, -7501489380, 438609640140, 177719514966, -26680500000, -7501489380,
       583509640140, 177719514966;
       -7501489380, -2109627135, 177719514966, 300337911972, -7501489380, -2109627135,
       177719514966, 338137911972]

private def control1 : Mat8 :=
    !![-45035900000, -146107500000, 7525000000, 14803600000, 155182850550, 55340942391,
       -26680500000, -7501489380;
       -146107500000, -133412300000, 74050900000, 59417400000, 55340942391, 69453602757,
       -7501489380, -2109627135;
       7525000000, 74050900000, 349935600000, 160893600000, -26680500000, -7501489380,
       438609640140, 177719514966;
       14803600000, 59417400000, 160893600000, 287341600000, -7501489380, -2109627135,
       177719514966, 300337911972;
       155182850550, 55340942391, -26680500000, -7501489380, 5860970350550, 2802840942391,
       -26680500000, -7501489380;
       55340942391, 69453602757, -7501489380, -2109627135, 2802840942391, 1329453602757,
       -7501489380, -2109627135;
       -26680500000, -7501489380, 438609640140, 177719514966, -26680500000, -7501489380,
       562509640140, 177719514966;
       -7501489380, -2109627135, 177719514966, 300337911972, -7501489380, -2109627135,
       177719514966, 338137911972]

private def control2 : Mat8 :=
    !![117359900000, 138802300000, -85682800000, -56688800000, 155182850550, 55340942391,
       -26680500000, -7501489380;
       138802300000, 396281900000, -110372500000, -77502600000, 55340942391, 69453602757,
       -7501489380, -2109627135;
       -85682800000, -110372500000, 416203200000, 202165600000, -26680500000, -7501489380,
       438609640140, 177719514966;
       -56688800000, -77502600000, 202165600000, 319705400000, -7501489380, -2109627135,
       177719514966, 300337911972;
       155182850550, 55340942391, -26680500000, -7501489380, 3548170350550, 2242840942391,
       -26680500000, -7501489380;
       55340942391, 69453602757, -7501489380, -2109627135, 2242840942391, 1329453602757,
       -7501489380, -2109627135;
       -26680500000, -7501489380, 438609640140, 177719514966, -26680500000, -7501489380,
       541509640140, 177719514966;
       -7501489380, -2109627135, 177719514966, 300337911972, -7501489380, -2109627135,
       177719514966, 338137911972]

private def control3 : Mat8 :=
    !![-33026700000, -222942300000, 11083800000, 20105400000, 155182850550, 55340942391,
       -26680500000, -7501489380;
       -222942300000, -355775100000, 113405100000, 80634600000, 55340942391, 69453602757,
       -7501489380, -2109627135;
       11083800000, 113405100000, 376594800000, 156202800000, -26680500000, -7501489380,
       438609640140, 177719514966;
       20105400000, 80634600000, 156202800000, 281631000000, -7501489380, -2109627135,
       177719514966, 300337911972;
       155182850550, 55340942391, -26680500000, -7501489380, 1772970350550, 1682840942391,
       -26680500000, -7501489380;
       55340942391, 69453602757, -7501489380, -2109627135, 1682840942391, 1329453602757,
       -7501489380, -2109627135;
       -26680500000, -7501489380, 438609640140, 177719514966, -26680500000, -7501489380,
       520509640140, 177719514966;
       -7501489380, -2109627135, 177719514966, 300337911972, -7501489380, -2109627135,
       177719514966, 338137911972]

private def control4 : Mat8 :=
    !![158894700000, 92985100000, -75756800000, -43449000000, 155182850550, 55340942391,
       -26680500000, -7501489380;
       92985100000, 161528700000, -82151500000, -47667800000, 55340942391, 69453602757,
       -7501489380, -2109627135;
       -75756800000, -82151500000, 423508800000, 184983600000, -26680500000, -7501489380,
       438609640140, 177719514966;
       -43449000000, -47667800000, 184983600000, 309032800000, -7501489380, -2109627135,
       177719514966, 300337911972;
       155182850550, 55340942391, -26680500000, -7501489380, 535370350550, 1122840942391,
       -26680500000, -7501489380;
       55340942391, 69453602757, -7501489380, -2109627135, 1122840942391, 1329453602757,
       -7501489380, -2109627135;
       -26680500000, -7501489380, 438609640140, 177719514966, -26680500000, -7501489380,
       499509640140, 177719514966;
       -7501489380, -2109627135, 177719514966, 300337911972, -7501489380, -2109627135,
       177719514966, 338137911972]

private def control5 : Mat8 :=
    !![149865700000, 70904500000, -49219800000, -29478400000, 155182850550, 55340942391,
       -26680500000, -7501489380;
       70904500000, 132175700000, -41428700000, -41436200000, 55340942391, 69453602757,
       -7501489380, -2109627135;
       -49219800000, -41428700000, 457036400000, 187036800000, -26680500000, -7501489380,
       438609640140, 177719514966;
       -29478400000, -41436200000, 187036800000, 303431600000, -7501489380, -2109627135,
       177719514966, 300337911972;
       155182850550, 55340942391, -26680500000, -7501489380, -164629649450, 562840942391,
       -26680500000, -7501489380;
       55340942391, 69453602757, -7501489380, -2109627135, 562840942391, 1329453602757,
       -7501489380, -2109627135;
       -26680500000, -7501489380, 438609640140, 177719514966, -26680500000, -7501489380,
       478509640140, 177719514966;
       -7501489380, -2109627135, 177719514966, 300337911972, -7501489380, -2109627135,
       177719514966, 338137911972]

private def control6 : Mat8 :=
    !![140653500000, -76870500000, 274800000, 27538800000, 155182850550, 55340942391,
       -26680500000, -7501489380;
       -76870500000, -300683700000, 68723100000, 68847000000, 55340942391, 69453602757,
       -7501489380, -2109627135;
       274800000, 68723100000, 418632000000, 148468800000, -26680500000, -7501489380,
       438609640140, 177719514966;
       27538800000, 68847000000, 148468800000, 281317800000, -7501489380, -2109627135,
       177719514966, 300337911972;
       155182850550, 55340942391, -26680500000, -7501489380, -327029649450, 2840942391,
       -26680500000, -7501489380;
       55340942391, 69453602757, -7501489380, -2109627135, 2840942391, 1329453602757,
       -7501489380, -2109627135;
       -26680500000, -7501489380, 438609640140, 177719514966, -26680500000, -7501489380,
       457509640140, 177719514966;
       -7501489380, -2109627135, 177719514966, 300337911972, -7501489380, -2109627135,
       177719514966, 338137911972]

private def control7 : Mat8 :=
    !![326431700000, 285845700000, -61878600000, -36373400000, 155182850550, 55340942391,
       -26680500000, -7501489380;
       285845700000, 405064100000, -107384900000, -81559800000, 55340942391, 69453602757,
       -7501489380, -2109627135;
       -61878600000, -107384900000, 519414000000, 199693200000, -26680500000, -7501489380,
       438609640140, 177719514966;
       -36373400000, -81559800000, 199693200000, 315911400000, -7501489380, -2109627135,
       177719514966, 300337911972;
       155182850550, 55340942391, -26680500000, -7501489380, 48170350550, -557159057609,
       -26680500000, -7501489380;
       55340942391, 69453602757, -7501489380, -2109627135, -557159057609, 1329453602757,
       -7501489380, -2109627135;
       -26680500000, -7501489380, 438609640140, 177719514966, -26680500000, -7501489380,
       436509640140, 177719514966;
       -7501489380, -2109627135, 177719514966, 300337911972, -7501489380, -2109627135,
       177719514966, 338137911972]

private def control8 : Mat8 :=
    !![287961100000, 89267500000, 33964000000, 45465000000, 155182850550, 55340942391,
       -26680500000, -7501489380;
       89267500000, -101510500000, 70206500000, 60848200000, 55340942391, 69453602757,
       -7501489380, -2109627135;
       33964000000, 70206500000, 497201600000, 161389200000, -26680500000, -7501489380,
       438609640140, 177719514966;
       45465000000, 60848200000, 161389200000, 289226000000, -7501489380, -2109627135,
       177719514966, 300337911972;
       155182850550, 55340942391, -26680500000, -7501489380, 960970350550, -1117159057609,
       -26680500000, -7501489380;
       55340942391, 69453602757, -7501489380, -2109627135, -1117159057609, 1329453602757,
       -7501489380, -2109627135;
       -26680500000, -7501489380, 438609640140, 177719514966, -26680500000, -7501489380,
       415509640140, 177719514966;
       -7501489380, -2109627135, 177719514966, 300337911972, -7501489380, -2109627135,
       177719514966, 338137911972]

private def control9 : Mat8 :=
    !![507672900000, 391929300000, 35872200000, 32482800000, 155182850550, 55340942391,
       -26680500000, -7501489380;
       391929300000, 375146100000, 1379700000, -2507400000, 55340942391, 69453602757,
       -7501489380, -2109627135;
       35872200000, 1379700000, 591721200000, 198223200000, -26680500000, -7501489380,
       438609640140, 177719514966;
       32482800000, -2507400000, 198223200000, 314596800000, -7501489380, -2109627135,
       177719514966, 300337911972;
       155182850550, 55340942391, -26680500000, -7501489380, 2411370350550, -1677159057609,
       -26680500000, -7501489380;
       55340942391, 69453602757, -7501489380, -2109627135, -1677159057609, 1329453602757,
       -7501489380, -2109627135;
       -26680500000, -7501489380, 438609640140, 177719514966, -26680500000, -7501489380,
       394509640140, 177719514966;
       -7501489380, -2109627135, 177719514966, 300337911972, -7501489380, -2109627135,
       177719514966, 338137911972]

private def controls : Fin 10 → Mat8 :=
  ![control0, control1, control2, control3, control4,
    control5, control6, control7, control8, control9]

private theorem controls_symm : ∀ k i j, controls k j i = controls k i j := by
  refine @checkAll _ (fun _ _ _ => inferInstance) ?_
  decide +kernel

set_option maxHeartbeats 6000000 in
-- Check all 640 interpolation identities in the kernel.
private theorem nodes : ∀ l i j, nodeCheck (controlFamily controls) coeff l i j := by
  apply checkAll
  decide +kernel

set_option maxHeartbeats 12000000 in
-- Exact Schur pivots for the four subdivided intervals.
private theorem pass : verifyBernstein 9 2 (controlFamily controls) = true := by
  decide +kernel

private def lowC (k : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 100000 : ℝ) • (lowerNum k).map (↑)

private theorem blockTest (t : ℝ) (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
    (fromBlocks (fiveCertQ t) fiveCertR fiveCertR (fiveCertR - chebMatrix 9 lowC t)).PosDef := by
  have h := nodes_posDef controls coeff 630000000000 (by norm_num)
    controls_symm pass nodes ht.1 ht.2
  have he : (chebMatrix 9 (realCoeffs coeff 630000000000) t).submatrix flatten flatten =
      fromBlocks (fiveCertQ t) fiveCertR fiveCertR (fiveCertR - chebMatrix 9 lowC t) := by
    have hr (i j : Fin 4) :
        (∑ k ∈ range 10, chebHalf k t * ((630000000000 : ℝ)⁻¹ *
          (((if k = 0 then (63 : ℤ) • rNum else 0) i j : ℤ) : ℝ))) = fiveCertR i j := by
      rw [sum_eq_single 0, r_entry]
      · simp [chebHalf]
        ring
      · intro k _ hk
        simp [hk]
      · simp
    ext i j
    simp only [submatrix_apply, chebMatrix, Matrix.sum_apply, realCoeffs, Matrix.smul_apply,
      smul_eq_mul, map_apply, coeff, Equiv.symm_apply_apply]
    cases i <;> cases j
    · simp only [fromBlocks_apply₁₁, fiveCertQ, chebMatrix, Matrix.sum_apply, fiveCertC,
        Matrix.smul_apply, smul_eq_mul, map_apply, Int.cast_mul, Int.cast_ofNat]
      refine sum_congr rfl fun k _ => ?_
      ring
    · exact hr _ _
    · exact hr _ _
    · rename_i i j
      simp only [fromBlocks_apply₂₂, Matrix.sub_apply, Int.cast_sub, mul_sub, sum_sub_distrib,
        Matrix.sum_apply, lowC, map_apply, Matrix.smul_apply, smul_eq_mul,
        Int.cast_mul, Int.cast_ofNat]
      rw [← hr i j]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      ring
  rw [← he]
  exact h.submatrix flatten.injective

private theorem lowSymm (t : ℝ) : (chebMatrix 9 lowC t).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  apply IsSymm.ext
  intro i j
  simp only [chebMatrix, Matrix.sum_apply, lowC, Matrix.smul_apply, map_apply]
  refine sum_congr rfl fun k _ => ?_
  have h : lowerNum k j i = lowerNum k i j := by
    match k with
    | 0 | 1 | 2 => fin_cases i <;> fin_cases j <;> rfl
    | n + 3 => rfl
  rw [h]

theorem kernel_upper (t : ℝ) (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
    (fiveCertQ t - fiveCertR - row12G t).PosSemidef := by
  have hp := fiveCertQ_posDef ht.1 ht.2
  have hu := (fiveCertQ t).isUnit_iff_isUnit_det.mp hp.isUnit
  have h := hp.inv.posSemidef.conjTranspose_mul_mul_same (fiveCertQ t - fiveCertR)
  rw [conjTranspose_sub, hp.isHermitian.eq, fiveCertR_posDef.isHermitian.eq,
    Matrix.sub_mul, Matrix.mul_nonsing_inv _ hu, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one,
    Matrix.sub_mul, Matrix.one_mul] at h
  rw [row12G, clamp2_eq_self ht, twoCopiesG]
  exact h

private theorem kernel_lower (t : ℝ) (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
    (row12G t - chebMatrix 9 lowC t).PosSemidef := by
  have hr := (isSymm_of_isHermitian fiveCertR_posDef.isHermitian).eq
  have hi := (fiveCertQ t).mul_nonsing_inv
    ((fiveCertQ t).isUnit_iff_isUnit_det.mp (fiveCertQ_posDef ht.1 ht.2).isUnit)
  have hb (y x : Fin 4 → ℝ) : 0 * (x ⬝ᵥ x) ≤ y ⬝ᵥ fiveCertQ t *ᵥ y +
      2 * (y ⬝ᵥ fiveCertR *ᵥ x) + x ⬝ᵥ (fiveCertR - chebMatrix 9 lowC t) *ᵥ x := by
    have h := (blockTest t ht).posSemidef.dotProduct_mulVec_nonneg (Sum.elim y x)
    rw [star_trivial, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
      Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add,
      dotProduct_add, ← dotProduct_transpose_mulVec fiveCertR y x, hr] at h
    linarith
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_iff_isSymm.mpr (row12G_isSymm t)).sub (lowSymm t))
  intro x
  let y := -((fiveCertQ t)⁻¹ *ᵥ fiveCertR *ᵥ x)
  have hy : fiveCertQ t *ᵥ y = -(fiveCertR *ᵥ x) := by
    rw [show y = _ from rfl, mulVec_neg, mulVec_mulVec _ _ (fiveCertQ t)⁻¹, hi, one_mulVec]
  have h := blockSchur_quad_ge hb hy
  rw [star_trivial, row12G, clamp2_eq_self ht, twoCopiesG]
  simp only [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, y, neg_dotProduct] at h ⊢
  rw [← dotProduct_transpose_mulVec fiveCertR x
    ((fiveCertQ t)⁻¹ *ᵥ fiveCertR *ᵥ x), hr] at h
  linarith


open Polynomial Polynomial.Chebyshev

private def series (a : ℕ → ℝ) (r : ℝ) : List (ℝ × ℕ) :=
  [(a 0 - a 2 / 2 - r, 1), ((a 1 - a 3) / 2, 2), ((a 2 - a 4) / 2, 3),
   ((a 3 - a 5) / 2, 4), ((a 4 - a 6) / 2, 5), ((a 5 - a 7) / 2, 6),
   ((a 6 - a 8) / 2, 7), ((a 7 - a 9) / 2, 8), (a 8 / 2, 9), (a 9 / 2, 10)]

private theorem eval_series (a : ℕ → ℝ) (r t : ℝ) :
    evalChebList (series a r) t = (∑ k ∈ range 10, chebHalf k t * a k) - r := by
  have h (n : ℕ) : chebHalf (n + 2) t =
      ((U ℝ (n + 2)).eval (t / 2) - (U ℝ n).eval (t / 2)) / 2 := by
    have he := congrArg (fun p : ℝ[X] => p.eval (t / 2)) (two_mul_T_eq_U_sub_U ℝ n)
    simp only [eval_mul, eval_ofNat, eval_sub] at he
    rw [chebHalf_eq_eval]
    push_cast
    linarith
  simp only [series, evalChebList_cons, evalChebList_nil, sum_range_succ, sum_range_zero]
  rw [h 7, h 6, h 5, h 4, h 3, h 2, h 1, h 0]
  norm_num [chebHalf, U_one]
  ring

private def lists (A : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) : ChebMat4 :=
  fun i j => series (fun k => A k i j) (R i j)

private theorem eval_lists (A : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) :
    evalChebMat4 (lists A R) t = chebMatrix 9 A t - R := by
  ext i j
  simp only [evalChebMat4, of_apply, lists, eval_series, chebMatrix, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]

private theorem mean0 (a : ℕ → ℝ) (r : ℝ) :
    chebListMean (series a r) = a 0 - a 2 / 2 - r := by
  norm_num [series, chebListMean]

private theorem mean1 (a : ℕ → ℝ) (r : ℝ) :
    chebListMean (mulShiftChebList (series a r)) =
      (a 1 - a 3) / 2 - 5 / 8 * (a 0 - a 2 / 2 - r) := by
  norm_num [series, mulShiftChebList, mulVarChebList, chebListMean]
  ring

set_option maxHeartbeats 2000000 in
-- Expand both applications of the three-term recurrence.
private theorem mean2 (a : ℕ → ℝ) (r : ℝ) :
    chebListMean (mulShiftChebList (mulShiftChebList (series a r))) =
      (a 2 - a 4) / 2 - 5 / 4 * ((a 1 - a 3) / 2) +
        89 / 64 * (a 0 - a 2 / 2 - r) := by
  norm_num [series, mulShiftChebList, mulVarChebList, chebListMean]
  ring

private def highC (k : ℕ) := fiveCertC (Fin.ofNat 10 k)

private theorem numeric :
    678 / 10000 < row12PolyLimitTrace (lists highC fiveCertR) ∧
      row12PolyLimitTrace (lists lowC 0) < 4625 / 10000 := by
  simp only [row12PolyLimitTrace, lists, mean2, mean1, mean0, r_entry]
  norm_num [highC, lowC, lowerNum, fiveCertC, fiveCertNumerators, Fin.ofNat, rNum,
    row12RHSLimitTrace, Fin.sum_univ_two, fiveCertZ, fiveCertP, fiveCertN]

private theorem squeeze_limits (L H : ChebMat4)
    (hl : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (row12G t - evalChebMat4 L t).PosSemidef)
    (hh : ∀ t ∈ Set.Icc (-2 : ℝ) 2, (evalChebMat4 H t - row12G t).PosSemidef) :
    row12PolyLimitTrace H ≤ row12TrueLimitTrace ∧ row12TrueLimitTrace ≤ row12PolyLimitTrace L := by
  have aux (ε : ℝ) (he : 0 < ε) :
      row12PolyLimitTrace H ≤ row12TrueLimitTrace + ε ∧
      row12TrueLimitTrace ≤ row12PolyLimitTrace L + ε := by
    have he' : 0 < ε / 2 := by positivity
    obtain ⟨N, hN⟩ := uniform_first_moment he'
    have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (((ht.const_div_atTop (row12PolyTraceErr L)).eventually (gt_mem_nhds he')).and
        ((ht.const_div_atTop (row12PolyTraceErr H)).eventually (gt_mem_nhds he')))
    obtain ⟨p, hp, hpr, h4⟩ := exists_prime_ge_and_mod_four (max 13 (max M N))
    let : Fact p.Prime := ⟨hpr⟩
    have hq : Fintype.card (ZMod p) % 4 = 1 := by rwa [ZMod.card]
    have h13 : 13 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
    have ht' := abs_lt.mp (hN _ hq (by rw [ZMod.card]; omega) 0)
    have hc (G : ChebMat4) (h : row12PolyTraceErr G / Real.sqrt p < ε / 2) :
        |normTrace (row12PolyOp (ZMod p) 0 G) - row12PolyLimitTrace G| < ε / 2 := by
      apply (abs_normTrace_row12PolyOp_sub_le hq h13 0 G).trans_lt
      rwa [ZMod.card]
    have hm := hM p (by omega)
    have mono (A B : ChartMat (ZMod p)) (h : (A - B).PosSemidef) :
        normTrace B ≤ normTrace A := by
      have hn : 0 ≤ normTrace (A - B) := div_nonneg h.trace_nonneg (by positivity)
      rwa [traceSub, sub_nonneg] at hn
    have hv (x : Spectral.localSet (ZMod p)) :
        Quartet.vertexV (ZMod p) x ∈ Set.Icc (-2 : ℝ) 2 :=
      abs_le.mp (abs_torusVertexV_le_two hq (localToUnit x))
    constructor
    · have h : normTrace (row12PolyOp (ZMod p) 0 H) ≤
          normTrace (chartCompressed (K := ZMod p) chartShift 0) := by
        rw [chartCompressed_eq_row12Op, row12PolyOp]
        exact mono _ _ (row12Op_sub_posSemidef _ _ fun x => hh _ (hv x))
      linarith only [h, ht'.2, (abs_lt.mp (hc H hm.2)).1]
    · have h : normTrace (chartCompressed (K := ZMod p) chartShift 0) ≤
          normTrace (row12PolyOp (ZMod p) 0 L) := by
        rw [chartCompressed_eq_row12Op, row12PolyOp]
        exact mono _ _ (row12Op_sub_posSemidef _ _ fun x => hl _ (hv x))
      linarith only [h, ht'.1, (abs_lt.mp (hc L hm.1)).2]
  exact ⟨le_of_forall_pos_le_add fun ε he => (aux ε he).1,
    le_of_forall_pos_le_add fun ε he => (aux ε he).2⟩

/-- Rigorous rational bounds obtained by the polynomial sandwich. -/
theorem row12TrueLimitTrace_bounds :
    678 / 10000 < row12TrueLimitTrace ∧ row12TrueLimitTrace < 4625 / 10000 := by
  have h := squeeze_limits (lists lowC 0) (lists highC fiveCertR)
    (fun t ht => by rw [eval_lists, sub_zero]; exact kernel_lower t ht)
    (fun t ht => by rw [eval_lists]; exact kernel_upper t ht)
  exact ⟨numeric.1.trans_le h.1, h.2.trans_lt numeric.2⟩

end Certificate

end Paley.FreeProb.Row12SecondMomentPush

end
