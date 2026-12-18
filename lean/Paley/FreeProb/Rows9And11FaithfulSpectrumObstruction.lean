/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows9And11SeventhJointComparison
public import Paley.FreeProb.Row12SecondMoment
import Mathlib.Tactic

/-!
# Vertex support and the edge commutator

The ordinary chart sees the entire Hasse interval. The cubic Boca alphabet samples
only the two outer intervals. Both tests exclude finite vertex spectra.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Rows9And11FaithfulSpectrumObstruction

open MeasureTheory Filter Topology TopologicalSpace Set
open Paley.FreeProb Paley.Tree Paley.FreeProb.Rows9And11PhysicalComparisonFix
open Paley.FreeProb.Rows9And11PhysicalVarianceFix
open Paley.FreeProb.Rows9And11UnmarkedRegressionAndSubspace
open Paley.FreeProb.Rows9And11VertexRegressionAndSourceSubspace
open Paley.FreeProb.Rows9And11SixthRegressionFix
open Paley.FreeProb.FiveFaceCliqueBridge
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.Row9DilatedFaceBridge
open Paley.FreeProb.Row9DilatedComplete Paley.FreeProb.Row9BocaFreeProductRepair
open Paley.FreeProb.Rows9And11ConditionalResolventBridge
open scoped Matrix RealInnerProductSpace
open Rows9And11SeventhJointRegressionFix Row12SecondMomentPush Row12FromOpenWordBridge
open Row10AndRow7OpenWordBridge ChartToOpenPathComparison AmalgamatedCentering
open Row5DetAndAltOpenPaths Row5PunctureAndRuleCombinatorics
open Paley.Arithmetic.AppendixAAdmissible
open Realization (semicircle semicircle_integral semicircle_interval)
open CubicFiber Barycentric

private theorem scInt {f : ℝ → ℝ} (h : Continuous f) : Integrable f semicircle := by
  rw [← Measure.restrict_eq_self_of_ae_mem semicircle_interval]
  exact h.continuousOn.integrableOn_compact isCompact_Icc

private theorem listIntegral (l : List (ℝ × ℕ)) :
    (∫ t, evalChebList l t ∂semicircle) = chebListMean l := by
  induction l with
  | nil => simp [evalChebList, chebListMean]
  | cons p l ih =>
    let u := fun t : ℝ => (Polynomial.Chebyshev.U ℝ ((p.2 - 1 : ℕ) : ℤ)).eval (t / 2)
    have hu : Continuous u := by unfold u; fun_prop
    have hl : Continuous (evalChebList l) := by
      rw [show evalChebList l = (asPoly l).eval from (funext (eval_asPoly l)).symm]
      exact Polynomial.continuous _
    simp only [evalChebList_cons, chebListMean_cons]
    rw [integral_add (scInt (f := fun t => p.1 * u t) (continuous_const.mul hu)) (scInt hl),
      ih, integral_const_mul,
      semicircle_integral]
    simp only [u, smul_eq_mul, Quartet.semicircleDensity,
      Paley.Mellin.integral_semicircle_chebyshev_U, Nat.sub_eq_zero_iff_le]
    split <;> ring

theorem mean_eq_integral (p : Polynomial ℝ) :
    mean p = ∫ t, p.eval t ∂semicircle := by
  rw [mean, ← listIntegral]
  simp only [(exists_chebList_eq_poly p).choose_spec.2]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

private theorem diag_close (hq : Fintype.card K % 4 = 1) {a b : ℝ → ℝ} {δ : ℝ}
    (hd : 0 < δ) (h : ∀ t ∈ Icc (-2 : ℝ) 2, |a t - b t| < δ) :
    |normTrace (diagF K a) - normTrace (diagF K b)| ≤ δ := by
  rw [normTrace, normTrace, ← sub_div, abs_div, Nat.abs_cast]
  simp only [diagF, Matrix.trace_diagonal, ← Finset.sum_sub_distrib]
  refine div_le_of_le_mul₀ (by positivity) hd.le ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ)
    (fun (x : Spectral.localSet K) _ =>
      (h (Quartet.vertexV K x) (abs_le.mp (abs_torusVertexV_le_two hq (localToUnit x)))).le)

variable (seq : PrimeCliqueSeq) (hmono : StrictMono seq.p)

private def avg (a : ℝ → ℝ) (k : ℕ) : ℝ :=
  have : Fact (seq.p k).Prime := seq.prime k
  normTrace (diagF (ZMod (seq.p k)) a)

include hmono in
private theorem avg_limit {a : ℝ → ℝ} (ha : Continuous a) :
    Tendsto (avg seq a) atTop (𝓝 (∫ t, a t ∂semicircle)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-2) 2 a ha.continuousOn _ hd
  have hi : |mean p - ∫ t, a t ∂semicircle| ≤ ε / 4 := by
    rw [mean_eq_integral, ← integral_sub (scInt p.continuous) (scInt ha), ← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := semicircle)
      (f := fun x => p.eval x - a x) (C := ε / 4)
      (semicircle_interval.mono fun x hx => by rw [Real.norm_eq_abs]; exact (hp x hx).le)
  have hs : Tendsto (fun k => Real.sqrt (seq.p k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop)
  filter_upwards [hmono.tendsto_atTop.eventually_ge_atTop 13,
    ((tendsto_const_nhds (x := err p)).div_atTop hs).eventually (gt_mem_nhds hd)]
    with k hk he'
  have : Fact (seq.p k).Prime := seq.prime k
  have hq := card_zmod_mod_four seq k
  have hh := abs_trace_D hq (by simpa using hk) p
  rw [ZMod.card] at hh
  have hh' : |avg seq p.eval k - mean p| ≤ err p / Real.sqrt (seq.p k) := hh
  have ha' : |avg seq p.eval k - avg seq a k| ≤ ε / 4 := diag_close hq hd hp
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [abs_le.mp hh', abs_le.mp ha', abs_le.mp hi]

include hmono in
theorem polynomial_even_limit (p : Polynomial ℝ) (m : ℕ) :
    Tendsto (fun k =>
      have : Fact (seq.p k).Prime := seq.prime k
      normTrace (D (ZMod (seq.p k)) (p ^ (2 * m)))) atTop
      (𝓝 (∫ t, p.eval t ^ (2 * m) ∂semicircle)) := by
  refine (avg_limit seq hmono (show Continuous (fun t => p.eval t ^ (2 * m)) from
    p.continuous.pow _)).congr fun k => ?_
  simp only [avg, D, diagF, Polynomial.eval_pow]


private theorem cyclic (A B : ChartMat K) : normTrace (A * B) = normTrace (B * A) := by
  rw [normTrace, normTrace, Matrix.trace_mul_comm]

private theorem expandGram (V X : ChartMat K) (hv : Vᵀ = V) (hx : Xᵀ = X) :
    normTrace ((V * X - X * V)ᵀ * (V * X - X * V)) =
      2 * (normTrace (V * V * X * X) - normTrace (V * X * V * X)) := by
  have a : normTrace (X * V * (V * X)) = normTrace (V * V * X * X) := by
    rw [Matrix.mul_assoc, cyclic]
    simp only [Matrix.mul_assoc]
  have b : normTrace (V * X * (X * V)) = normTrace (V * V * X * X) := by
    rw [← Matrix.mul_assoc, cyclic]
    simp only [Matrix.mul_assoc]
  have c : normTrace (X * V * (X * V)) = normTrace (V * X * V * X) := by
    rw [Matrix.mul_assoc, cyclic]
    simp only [Matrix.mul_assoc]
  have sub (P Q : ChartMat K) : normTrace (P - Q) = normTrace P - normTrace Q := by
    rw [normTrace, normTrace, normTrace, Matrix.trace_sub, sub_div]
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hv, hx, sub_mul,
    mul_sub, mul_sub, sub, sub, sub, a, b, c, ← Matrix.mul_assoc]
  ring

def edgeDiff (K : Type) [Field K] [Fintype K] [DecidableEq K] (f : ℝ → ℝ) : ChartMat K :=
  diagF K f * Spectral.localX K - Spectral.localX K * diagF K f

theorem commutator_variance (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K)
    (f : ℝ → ℝ) :
    normTrace ((edgeDiff K f)ᵀ * edgeDiff K f) =
      (1 / 2 - (5 / 2) / (Fintype.card K : ℝ)) *
        (normTrace (diagF K fun t => f t ^ 2) - normTrace (diagF K f) ^ 2) := by
  have hc : 4 * ((Spectral.localSet K).card : ℝ) + 5 = Fintype.card K := by
    have := Spectral.four_mul_card_localSet hq
    exact_mod_cast (show 4 * (Spectral.localSet K).card + 5 = Fintype.card K by omega)
  have hp : (0 : ℝ) < Fintype.card K := by positivity
  let d := fun x => f (Quartet.vertexV K x)
  have h := normTrace_diag_X_diag_X hq (fun x => d x * d x) (fun _ => 1)
  simp only [mul_one, Matrix.diagonal_one, normTrace_one' hq hn] at h
  rw [edgeDiff, diagF, expandGram _ _ (Matrix.diagonal_transpose _) (Spectral.localX_isSymm hq).eq]
  simp only [diagF, Matrix.diagonal_mul_diagonal, sq, d] at h ⊢
  rw [h, normTrace_diag_X_diag_X hq, show ((Spectral.localSet K).card : ℝ) =
    ((Fintype.card K : ℝ) - 5) / 4 by linarith]
  field_simp
  ring

private theorem variance_error {s a b : ℝ} (hs : 1 ≤ s) (ha : |a| ≤ 14 / s)
    (hb : |b - 1| ≤ 21 / s) (hs5 : 5 ≤ s ^ 2) :
    |(1 / 2 - (5 / 2) / s ^ 2) * (b - a ^ 2) - 1 / 2| ≤ 111 / s := by
  have hp : 0 < s := by linarith
  have h1 : (5 / 2) / s ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : (5 / 2) / s ^ 2 ≤ (5 / 2) / s :=
    div_le_div_of_nonneg_left (by norm_num) hp (by nlinarith)
  have h3 : a ^ 2 ≤ 196 / s := by
    have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs, div_pow, show (14 : ℝ) ^ 2 = 196 by norm_num] at h
    exact h.trans (div_le_div_of_nonneg_left (by norm_num) hp (by nlinarith))
  have h4 := abs_le.mp hb
  have h5 : 0 ≤ (5 / 2) / s ^ 2 := by positivity
  rw [abs_le]
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 h5 ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_left
      (show -(21 * s⁻¹) - 196 * s⁻¹ ≤ b - a ^ 2 - 1 by linarith) (sub_nonneg.mpr h1),
      mul_nonneg h5 (show 0 ≤ 21 * s⁻¹ + 196 * s⁻¹ by positivity)]
  · linarith [mul_le_mul_of_nonneg_left
      (show b - a ^ 2 - 1 ≤ 21 * s⁻¹ by nlinarith) (sub_nonneg.mpr h1),
      mul_nonneg h5 (show 0 ≤ 21 * s⁻¹ by positivity)]

theorem commutator_error (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K) :
    |normTrace ((edgeDiff K id)ᵀ * edgeDiff K id) - 1 / 2| ≤
      111 / Real.sqrt (Fintype.card K) := by
  have hn' : (13 : ℝ) ≤ Fintype.card K := by exact_mod_cast hn
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ Fintype.card K by positivity)
  have h := variance_error (by nlinarith [Real.sqrt_nonneg (Fintype.card K : ℝ)])
    (abs_normTrace_opV_le hq hn) (abs_normTrace_opV_sq_sub_le hq hn) (by linarith)
  rw [hs] at h
  rw [commutator_variance hq hn]
  simpa only [Quartet.opV, diagF, id, sq, Matrix.diagonal_mul_diagonal] using h


private def test (e : Bool) (a : ℝ → ℝ) (ha : Continuous a) : ChartWord :=
  let v := vertexWord a ha.continuousOn
  if e then v * edgeLetter - edgeLetter * v else v

private def mat (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (e : Bool) (a : ℝ → ℝ) : ChartMat K :=
  if e then edgeDiff K a else diagF K a

private def energy (e : Bool) (a : ℝ → ℝ) :=
  let v := ∫ t, a t ^ 2 ∂semicircle
  if e then 1 / 2 * (v - (∫ t, a t ∂semicircle) ^ 2) else v

private def gram (e : Bool) (a : ℝ → ℝ) (k : ℕ) :=
  have : Fact (seq.p k).Prime := seq.prime k
  let Y := mat (ZMod (seq.p k)) e a
  normTrace (Yᵀ * Y)

include hmono in
private theorem gram_limit (e : Bool) {a : ℝ → ℝ} (ha : Continuous a) :
    Tendsto (gram seq e a) atTop (𝓝 (energy e a)) := by
  have hs := avg_limit seq hmono (show Continuous (fun t => a t ^ 2) from ha.pow 2)
  cases e with
  | false =>
    refine hs.congr fun k => ?_
    have : Fact (seq.p k).Prime := seq.prime k
    simp [avg, gram, mat, diagF, Matrix.diagonal_mul_diagonal, sq]
  | true =>
    have ht : Tendsto (fun k => (1 / 2 : ℝ) - (5 / 2) / (seq.p k : ℝ)) atTop (𝓝 (1 / 2)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        ((tendsto_const_nhds (x := (5 / 2 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop))
    refine (ht.mul (hs.sub ((avg_limit seq hmono ha).pow 2))).congr' ?_
    filter_upwards [hmono.tendsto_atTop.eventually_ge_atTop 13] with k hk
    have : Fact (seq.p k).Prime := seq.prime k
    simpa [gram, mat, avg] using
      (commutator_variance (card_zmod_mod_four seq k) (by simpa using hk) a).symm

include hmono in
theorem commutator_limit :
    Tendsto (fun k =>
      have : Fact (seq.p k).Prime := seq.prime k
      let Y := edgeDiff (ZMod (seq.p k)) id
      normTrace (Yᵀ * Y)) atTop (𝓝 (1 / 2)) := by
  have hs : Tendsto (fun k => Real.sqrt (seq.p k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (111 : ℝ))).div_atTop hs))
  filter_upwards [hmono.tendsto_atTop.eventually_ge_atTop 13] with k hk
  have : Fact (seq.p k).Prime := seq.prime k
  simpa [Real.norm_eq_abs] using commutator_error (card_zmod_mod_four seq k) (by simpa using hk)

private theorem stage_limit (e : Bool) {a : ℝ → ℝ} (ha : Continuous a) :
    Tendsto (fun n => energy e (polyDilate (CubicFiber.stage n) a)) atTop
      (𝓝 (energy e (dilate a))) := by
  have hc := ha.continuousOn (s := Icc (-2 : ℝ) 2)
  have h := continuous_dilate hc
  have h1 := tendsto_integral_of_eventually semicircle
    (fun n => scInt (continuous_polyDilate (CubicFiber.stage n) a)) (scInt h)
    (fun _ he => (eventually_abs_polyDilate_sub_le hc tendsto_id he).mono
      fun _ hn => ae_of_all _ hn)
  obtain ⟨_, _, _, _, hb⟩ := exists_pair_bound hc hc (m := id) tendsto_id
  have h2 : Tendsto (fun n => ∫ t, polyDilate (CubicFiber.stage n) a t ^ 2 ∂semicircle)
      atTop (𝓝 (∫ t, dilate a t ^ 2 ∂semicircle)) := by
    refine tendsto_integral_of_eventually semicircle
      (fun n => scInt ((continuous_polyDilate _ _).pow 2)) (scInt (h.pow 2)) fun ε he => ?_
    filter_upwards [hb ε he] with n hn
    exact ae_of_all _ fun t => by simpa only [id, sq] using hn t t
  cases e
  · exact h2
  · exact (h2.sub (h1.pow 2)).const_mul _

private theorem boca_mat (hq : Fintype.card K % 4 = 1) (A : AlphabetStage)
    (M : PointedModel) (b : ℝ) (e : Bool) {a : ℝ → ℝ} (ha : Continuous a) :
    bocaMap hq A M 0 b (bocaWord hq A M 0 b (test e a ha)) =
      chartOp K (mat K e (polyDilate A.s a)) := by
  cases e
  · exact bocaMap_vertex hq A M 0 b a _
  · simp only [test, ite_true, edgeLetter, map_sub, map_mul (bocaWord hq A M 0 b),
      bocaWord_letter, bocaMap_mul_left, bocaMap_mul_right, chartRep_ι, bocaMap_vertex,
      mat, edgeDiff, map_mul (chartOp K)]
    rfl


local notation "Chart" => CliqueFrameSecondMoment.ChartWordMomentBounds

include hmono in
private theorem chart_bound (S : PhysicalSpace) {β : ℝ} (hb : Chart seq S.L β S.b)
    (e : Bool) {a : ℝ → ℝ} (ha : Continuous a) :
    Real.sqrt (energy e a) ≤ ‖S.L (test e a ha)‖ := by
  let x := test e a ha
  refine sqrt_le_of_gram_moments seq hmono (fun k => chartWordAt seq β S.b k x)
    (eventually_chartDim_pos seq hmono) (norm_nonneg _) ?_ ?_
  · refine (gram_limit seq hmono e ha).congr fun k => ?_
    have : Fact (seq.p k).Prime := seq.prime k
    have h := tau_chartWordAt_gram_pow seq β S.b k x 1
    simp only [pow_one] at h
    rw [h]
    cases e <;> simp [gram, x, test, mat, edgeDiff]
  · obtain ⟨C, hC⟩ := hb.trace x
    exact ⟨C, fun R hR => (hC R hR).mono fun k hk => by
      rw [tau_chartWordAt_gram_pow]; exact hk⟩

def Boca (S : PhysicalSpace) (M : PointedModel) (T : PhysicalStageComparison S) : Prop :=
  ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)

include hmono in
private theorem boca_bound (S : PhysicalSpace) (M : PointedModel) (T : PhysicalStageComparison S)
    (hb : Boca seq S M T) (e : Bool) {a : ℝ → ℝ} (ha : Continuous a) :
    Real.sqrt (energy e (dilate a)) ≤ ‖S.L (test e a ha)‖ := by
  let x := test e a ha
  refine le_of_tendsto_of_tendsto (stage_limit e ha).sqrt (T.norm_tendsto x)
    (Eventually.of_forall fun n => ?_)
  let A := stageAlphabet n
  refine sqrt_le_of_gram_moments seq hmono (fun k => bocaY seq A M 0 S.b k x)
    (eventually_chartDim_pos seq hmono) (norm_nonneg _) ?_ ((hb n).trace x)
  refine (gram_limit seq hmono e (continuous_polyDilate A.s a)).congr fun k => ?_
  have : Fact (seq.p k).Prime := seq.prime k
  dsimp only [x]
  rw [bocaY_apply, boca_mat, coords_chartOp]
  have h := tau_toFrameMat_gram (mat (ZMod (seq.p k)) e (polyDilate A.s a)) 1
  simp only [pow_one] at h
  exact h.symm

def CommBound (S : PhysicalSpace) : Prop :=
  1 / Real.sqrt 2 ≤ ‖S.Z vertexId * S.X - S.X * S.Z vertexId‖

include hmono in
private theorem comm_of_energy (S : PhysicalSpace)
    (h : Real.sqrt (energy true id) ≤ ‖S.L (test true id continuous_id)‖) :
    CommBound S := by
  have he : energy true id = 1 / 2 :=
    tendsto_nhds_unique (gram_limit seq hmono true continuous_id) (commutator_limit seq hmono)
  rw [he, Real.sqrt_div (by norm_num), Real.sqrt_one] at h
  simp only [PhysicalSpace.L, test, ite_true, map_sub, map_mul, compWord_edgeLetter,
    compWord_vertexWord] at h
  exact h

include hmono in
theorem comm_row11 (S : PhysicalSpace) {β : ℝ} (hb : Chart seq S.L β S.b) : CommBound S :=
  comm_of_energy seq hmono S (chart_bound seq hmono S hb true continuous_id)

include hmono in
theorem comm_row9 (S : PhysicalSpace) (M : PointedModel) (T : PhysicalStageComparison S)
    (hb : Boca seq S M T) : CommBound S := by
  have h := boca_bound seq hmono S M T hb true continuous_id
  have he : dilate id =ᵐ[semicircle] id :=
    semicircle_interval.mono fun _ hx => dilate_id_of_mem hx
  have he2 : (fun t => dilate id t ^ 2) =ᵐ[semicircle] fun t => id t ^ 2 :=
    he.mono fun _ ht => congrArg (· ^ 2) ht
  simp only [energy, ite_true, integral_congr_ae he2, integral_congr_ae he] at h
  exact comm_of_energy seq hmono S h


private theorem sc_zero {f : ℝ → ℝ} (hf : Continuous f) (h : Real.sqrt (energy false f) ≤ 0) :
    EqOn f 0 (Icc (-2 : ℝ) 2) := by
  have hz : (∫ t, f t ^ 2 ∂semicircle) = 0 := by
    have hn : 0 ≤ ∫ t, f t ^ 2 ∂semicircle := integral_nonneg fun _ => sq_nonneg _
    exact le_antisymm (Real.sqrt_eq_zero'.mp (le_antisymm h (Real.sqrt_nonneg _))) hn
  rw [semicircle_integral] at hz
  simp only [smul_eq_mul] at hz
  have he := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by norm_num)
    (ae_of_all _ fun t => mul_nonneg (Quartet.semicircleDensity_nonneg t) (sq_nonneg (f t)))
    ((Quartet.continuous_semicircleDensity.mul (hf.pow 2)).intervalIntegrable _ _)).mp hz
  rw [← restrict_Ioo_eq_restrict_Ioc] at he
  refine Measure.eqOn_Icc_of_ae_eq volume (by norm_num) ?_ hf.continuousOn continuousOn_const
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with x hx hmem
  have hp : 0 < Quartet.semicircleDensity x := by
    unfold Quartet.semicircleDensity
    have : 0 < 4 - x ^ 2 := by nlinarith [hmem.1, hmem.2]
    positivity
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left hp.ne')

private theorem outer_fixed (a : ℝ → ℝ) {x : ℝ} (hx : x ∈ twoCompSet) : dilate a x = a x := by
  let t : Domain 2 := ⟨x, twoCompSet_subset_Icc hx⟩
  have he : Realization.clip x = t := Realization.clip_eq t.property
  rw [dilate, he, Fintype.sum_bool]
  change mass t * a (rightRoot (fiberValue t)).val +
    mass (reflect t) * a (leftRoot (fiberValue t)).val = a t.val
  have hr (s : Domain 2) (hs : 1 ≤ s.val) : (rightRoot (fiberValue s)).val = s.val :=
    congrArg Subtype.val (branchEquiv.symm_apply_apply (⟨s.val, hs, s.property.2⟩ : RightInterval))
  have hm := mass_sum t
  rcases hx with hl | hu
  · have hleft : (leftRoot (fiberValue t)).val = t.val := by
      have hh := hr (reflect t) (by change 1 ≤ -x; linarith [hl.2])
      rw [fiber_reflect] at hh
      change -(rightRoot (reflect (fiberValue t))).val = _
      rw [hh]
      exact neg_neg _
    have h0 : mass t = 0 := by rw [mass, hleft, sub_self, zero_div]
    rw [hleft, h0, show mass (reflect t) = 1 by linarith]
    ring
  · have hright := hr t hu.1
    have h0 : mass (reflect t) = 0 := by rw [mass_reflect, hright, sub_self, zero_div]
    rw [hright, h0, show mass t = 1 by linarith]
    ring

/-- A point detected by the kernel gives a lower bound on every operator norm.
The cutoff factors through multiplication by a bounded reciprocal. -/
private theorem kernel_bound (S : PhysicalSpace) (x : Icc (-2 : ℝ) 2)
    (hk : ∀ g : VertexAlgebra, S.Z g = 0 → g x = 0) (f : VertexAlgebra) :
    |f x| ≤ ‖S.Z f‖ := by
  by_contra! h
  obtain ⟨r, hr, hx⟩ := exists_between h
  have hp := (norm_nonneg _).trans_lt hr
  let g : VertexAlgebra := ⟨fun t => max (|f t| - r) 0, by fun_prop⟩
  have hg : S.Z g ≠ 0 := fun he => (lt_max_of_lt_left (sub_pos.mpr hx)).ne' (hk g he)
  have hd (t) : 0 < max |f t| r := lt_max_of_lt_right hp
  let u : VertexAlgebra := ⟨fun t => f t / (max |f t| r) ^ 2,
    f.continuous.div ((f.continuous.abs.max continuous_const).pow 2)
      (fun t => (pow_pos (hd t) 2).ne')⟩
  have hu : ‖u‖ ≤ 1 / r := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
    rw [Real.norm_eq_abs]
    change |f t / max |f t| r ^ 2| ≤ _
    rw [abs_div, abs_of_pos (pow_pos (hd t) _), div_le_div_iff₀ (pow_pos (hd t) _) hp, one_mul, sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hp.le (hd t).le
  have he : f * u * g = g := by
    ext t
    change f t * (f t / max |f t| r ^ 2) * max (|f t| - r) 0 = _
    rcases le_or_gt |f t| r with ht | ht
    · simp [g, max_eq_right (sub_nonpos.mpr ht)]
    · rw [max_eq_left ht.le, sq_abs, ← mul_div_assoc, ← sq,
        div_self (by rw [← sq_abs]; exact (pow_pos (hp.trans ht) 2).ne'), one_mul]
      rfl
  have hl : ‖S.Z (f * u)‖ < 1 := by
    rw [map_mul]
    refine (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left
      ((norm_apply_le_of_symOp S.Z S.Z_symm u).trans hu) (norm_nonneg _)).trans_lt ?_)
    rwa [← mul_div_assoc, mul_one, div_lt_one hp]
  exact (norm_mul_le (S.Z (f * u)) (S.Z g)).not_gt (by
    rw [← map_mul, he]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hg) hl)


private theorem extend (S : PhysicalSpace) (g : VertexAlgebra) :
    S.L (test false (g ∘ Realization.clip)
      (g.continuous.comp Realization.clip_cont)) = S.Z g := by
  simp only [test, Bool.false_eq_true, ↓reduceIte, PhysicalSpace.L, compWord_vertexWord]
  congr 1
  ext t
  change g (Realization.clip t.val) = g t
  rw [Realization.clip_eq t.property]

def Supported (S : PhysicalSpace) (D : Set ℝ) : Prop :=
  ∀ f : VertexAlgebra, ∀ x : Icc (-2 : ℝ) 2, x.val ∈ D → |f x| ≤ ‖S.Z f‖

include hmono in
theorem norm_vertex_ge_sup_Icc_of_row11_chart_comparison (S : PhysicalSpace)
    {β : ℝ} (hb : Chart seq S.L β S.b) (f : VertexAlgebra) : ‖f‖ ≤ ‖S.Z f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
  rw [Real.norm_eq_abs]
  refine kernel_bound S x (fun g hg => ?_) f
  have hc := g.continuous.comp Realization.clip_cont
  have h := chart_bound seq hmono S hb false hc
  rw [extend S g, hg, norm_zero] at h
  have he := sc_zero hc h x.property
  simpa [Function.comp_def, Realization.clip_eq x.property] using he

include hmono in
theorem norm_vertex_ge_sup_twoComp_of_row9_boca_comparison (S : PhysicalSpace)
    (M : PointedModel) (T : PhysicalStageComparison S) (hb : Boca seq S M T) :
    Supported S twoCompSet := by
  intro f x hx
  refine kernel_bound S x (fun g hg => ?_) f
  have hc := g.continuous.comp Realization.clip_cont
  have h := boca_bound seq hmono S M T hb false hc
  rw [extend S g, hg, norm_zero] at h
  have he := sc_zero (continuous_dilate hc.continuousOn) h x.property
  rw [outer_fixed _ hx] at he
  simpa [Function.comp_def, Realization.clip_eq x.property] using he

/-- A nonzero continuous letter invisible to every cubic alphabet. -/
theorem gap_letter :
    ∃ a : ℝ → ℝ, Continuous a ∧ a 0 = 1 ∧ (∀ t ∈ twoCompSet, a t = 0) ∧
      dilate a = 0 ∧ ∀ s, polyDilate s a = 0 := by
  let a := fun t : ℝ => max (1 - |t|) 0
  have h (t : ℝ) (ht : t ∈ twoCompSet) : a t = 0 := by
    apply max_eq_right
    rcases ht with h | h
    · linarith [h.2, neg_le_abs t]
    · linarith [h.1, le_abs_self t]
  refine ⟨a, by unfold a; fun_prop, by norm_num [a], h, dilate_eq_zero_of_eqOn_twoComp h, ?_⟩
  intro s
  funext t
  simp [polyDilate, fibAvg, h _ (polyAtom_mem_twoComp s _)]

def Comparison (S : PhysicalSpace) : Prop :=
  (∃ M T, Boca seq S M T) ∨ ∃ β, Chart seq S.L β S.b

include hmono in
theorem comparison_support (S : PhysicalSpace) (hb : Comparison seq S) :
    Supported S twoCompSet := by
  rcases hb with ⟨M, T, h⟩ | ⟨β, h⟩
  · exact norm_vertex_ge_sup_twoComp_of_row9_boca_comparison seq hmono S M T h
  · intro f x _
    rw [← Real.norm_eq_abs]
    exact (f.norm_coe_le_norm x).trans
      (norm_vertex_ge_sup_Icc_of_row11_chart_comparison seq hmono S h f)

include hmono in
theorem not_row9_or_row11_of_commuting_vertex_edge (S : PhysicalSpace)
    (h : S.Z vertexId * S.X = S.X * S.Z vertexId) : ¬ Comparison seq S := by
  intro hb
  have hc : CommBound S := by
    rcases hb with ⟨M, T, h'⟩ | ⟨β, h'⟩
    · exact comm_row9 seq hmono S M T h'
    · exact comm_row11 seq hmono S h'
  unfold CommBound at hc
  rw [h, sub_self, norm_zero] at hc
  exact (by positivity : (0 : ℝ) < 1 / Real.sqrt 2).not_ge hc

def vanishingProduct (D : Finset ℝ) : VertexAlgebra :=
  ⟨fun t => ∏ d ∈ D, (t.val - d), by fun_prop⟩

include hmono in
theorem not_row9_or_row11_of_finite_vertex_spectrum (S : PhysicalSpace) (D : Finset ℝ)
    (hz : S.Z (vanishingProduct D) = 0) : ¬ Comparison seq S := by
  intro hb
  obtain ⟨x, hx, hn⟩ := (Set.Icc_infinite (by norm_num : (1 : ℝ) < 2)).exists_notMem_finset D
  have hm : x ∈ twoCompSet := Or.inr hx
  have h := comparison_support seq hmono S hb (vanishingProduct D)
    ⟨x, twoCompSet_subset_Icc hm⟩ hm
  rw [hz, norm_zero, abs_nonpos_iff] at h
  exact (Finset.prod_ne_zero_iff.mpr fun d hd =>
    sub_ne_zero.mpr (show x ≠ d from fun he => hn (he.symm ▸ hd))) h

include hmono in
theorem not_diagonal (S : PhysicalSpace) {n : ℕ} (p : Fin n → Icc (-2 : ℝ) 2)
    (h : ∀ f : VertexAlgebra, (∀ i, f (p i) = 0) → S.Z f = 0) : ¬ Comparison seq S := by
  classical
  let D := Finset.univ.image fun i => (p i).val
  refine not_row9_or_row11_of_finite_vertex_spectrum seq hmono S D (h _ fun i => ?_)
  exact Finset.prod_eq_zero (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ :
    (p i).val ∈ D) (sub_self _)

private theorem diagonal_zero {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i = 0) : dOp d = 0 := by
  rw [show d = (fun _ => 0) from funext hd, dOp, Matrix.diagonal_zero, map_zero]

include hmono in
theorem finite_repairs_rejected (c b : ℝ) :
    ¬ Comparison seq (markedMeanPhysical c b) ∧
    ¬ Comparison seq (unifiedPhysical c b) ∧ ¬ Comparison seq (jointUnifiedPhysical c b) :=
  ⟨not_diagonal seq hmono _ (pt9 c) fun _ h => diagonal_zero h,
    not_diagonal seq hmono _ (pt9 c ∘ base) fun _ h => diagonal_zero h,
    not_diagonal seq hmono _ (jointPoint c ∘ base) fun _ h => diagonal_zero h⟩


/-! The marked test at arbitrary first interpolation parameter. -/

private def corrected (b : ℝ) := 1 - (markedLetter₁ - (1 - b) • unmarkedWord)

open scoped Matrix.Norms.Frobenius in
private theorem gram_dist (A B : ChartMat K) :
    |Real.sqrt (normTrace (Aᵀ * A)) - Real.sqrt (normTrace (Bᵀ * B))| ≤
      Real.sqrt (normTrace ((A - B)ᵀ * (A - B))) := by
  have he (P : ChartMat K) : Real.sqrt (normTrace (Pᵀ * P)) =
      ‖P‖ / Real.sqrt (Fintype.card (Spectral.localSet K)) := by
    have hh : (P * Pᵀ).trace = ‖P‖ ^ 2 := by
      simpa using (Matrix.frobenius_norm_sq_eq_trace P).symm
    rw [normTrace, Matrix.trace_mul_comm, hh, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  rw [he, he, he, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (Real.sqrt_nonneg _)

private theorem corrected_error (hq : Fintype.card K % 4 = 1)
    (hn : 0 < Fintype.card (Spectral.localSet K)) (β b : ℝ) :
    let A := chartWordMat K β b (corrected b)
    let B := chartWordMat K 0 b (markedObstructionWord b)
    |Real.sqrt (normTrace (Aᵀ * A)) - Real.sqrt (normTrace (Bᵀ * B))| ≤
      Real.sqrt (((b - 1) / 4) ^ 2 * (9 / (Fintype.card K : ℝ))) := by
  intro A B
  refine (gram_dist A B).trans_eq ?_
  let N := chartWordMat K 0 b nullFactor
  have he : A - B = ((b - 1) / 4) • N := by
    unfold A B N corrected
    rw [chartWordMat_markedObstructionWord, map_sub, map_one, map_sub,
      chartWordMat_markedLetter₁, map_smul, chartWordMat_unmarkedWord,
      chartWordMat_nullFactor hq, ← nullMatrix_eq hq, sq]
    module
  have hh := normTrace_null_mul_diagonal_gram hq (fun _ => 1)
  have hp : (Fintype.card (Spectral.localSet K) : ℝ) ≠ 0 := by positivity
  have hN : normTrace (Nᵀ * N) = 9 / (Fintype.card K : ℝ) := by
    rw [show N = _ from chartWordMat_nullFactor hq b]
    simpa only [Matrix.diagonal_one, mul_one, one_pow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, div_self hp] using hh
  rw [he, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    normTrace_smul', hN, sq]

include hmono in
private theorem corrected_limit (β b : ℝ) :
    let Y := fun k => chartWordAt seq β b k (corrected b)
    Tendsto (fun k => Frame.τ ((Y k)ᵀ * Y k)) atTop (𝓝 (1 + b ^ 2 * (3 / 64))) := by
  intro Y
  let B := fun k => chartWordAt seq 0 b k (markedObstructionWord b)
  have he := ((tendsto_const_nhds (x := (9 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop)).const_mul (((b - 1) / 4) ^ 2)
  have h0 : Tendsto (fun k => Real.sqrt (((b - 1) / 4) ^ 2 * (9 / (seq.p k : ℝ))))
      atTop (𝓝 0) := by simpa using he.sqrt
  have hd : Tendsto (fun k => Real.sqrt (Frame.τ ((Y k)ᵀ * Y k)) -
      Real.sqrt (Frame.τ ((B k)ᵀ * B k))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0)
    filter_upwards [eventually_chartDim_pos seq hmono] with k hk
    have : Fact (seq.p k).Prime := seq.prime k
    have ht (u v : ℝ) (x : ChartWord) := tau_chartWordAt_gram_pow seq u v k x 1
    simp only [pow_one] at ht
    unfold Y B
    rw [Real.norm_eq_abs, ht, ht]
    simpa only [ZMod.card] using corrected_error (card_zmod_mod_four seq k) hk β b
  have h := (hd.add (tendsto_tau_marked_gram seq hmono b).sqrt).pow 2
  unfold B at h
  simpa only [sub_add_cancel, zero_add, Real.sq_sqrt (tau_gram_nonneg _),
    Real.sq_sqrt (by positivity : 0 ≤ 1 + b ^ 2 * (3 / 64))] using h

include hmono in
theorem marked_bound (S : PhysicalSpace) {β : ℝ} (hb : Chart seq S.L β S.b) :
    Real.sqrt (1 + 3 * S.b ^ 2 / 64) ≤ ‖S.L (markedObstructionWord S.b)‖ := by
  have he : S.L (corrected S.b) = S.L (markedObstructionWord S.b) := by
    simp only [corrected, markedObstructionWord, map_sub, map_smul, physical_L_unmarkedWord]
    rw [show S.L markedLetter₀ = S.B₀ from compWord_markedLetter₀ _ _ _ _]
  rw [← he, ← sqrt_marked_limit]
  refine sqrt_le_of_gram_moments seq hmono (fun k => chartWordAt seq β S.b k (corrected S.b))
    (eventually_chartDim_pos seq hmono) (norm_nonneg _) (corrected_limit seq hmono β S.b) ?_
  obtain ⟨C, hC⟩ := hb.trace (corrected S.b)
  exact ⟨C, fun R hR => (hC R hR).mono fun k hk => by
    rw [tau_chartWordAt_gram_pow]; exact hk⟩

/-- All the sandwich tests must use a single positive state. -/
def FullFaces (c : ℝ) (S : PhysicalSpace) : Prop :=
  ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (ν : Measure (Fin 5 → ℝ))
    (ρ : (S.G →L[ℝ] S.G) →ₗ[ℝ] ℝ), (∀ T : S.G →L[ℝ] S.G, PosOp T → 0 ≤ ρ T) ∧
      CliqueFaceLaw μ c ∧ ExchangeableFaces μ ν ∧ FaceIdentities μ ν c ρ S.Z S.X S.B₀ S.B

variable {c : ℝ}

theorem separating_operator (hc : 3 / 5 ≤ c) (hc1 : c < 1) :
    PosOp (((3 / 4 * c ^ 2 - rVal c / 100) • (1 : Q18 →L[ℝ] Q18) -
      (unifiedB₀ c - (1 / 100 : ℝ) • unifiedX c)) : Q18 →L[ℝ] Q18) := by
  have hr1 : rVal c ≤ 1 := by nlinarith [rVal_sq c]
  let m := 3 / 4 * c ^ 2 - rVal c / 100
  have hd (i : Fin 9) : b0d c i - x9 c i / 100 ≤ m := by
    have hu : |uVal| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [uVal_sq, varC_lt]
    have hw : |wVal| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [wVal_sq, varC_pos]
    have hm : 26 / 100 ≤ m := by unfold m; nlinarith
    fin_cases i <;> simp [b0d, x9] <;>
      linarith only [abs_le.mp hu, abs_le.mp hw, varC_lt, varC_pos, hm,
        show m = 3 / 4 * c ^ 2 - rVal c / 100 from rfl]
  intro x
  change 0 ≤ ⟪x, (m • (1 : Q18 →L[ℝ] Q18) - (unifiedB₀ c - (1 / 100 : ℝ) • unifiedX c)) x⟫
  rw [sub_apply, inner_sub_right, sub_apply, inner_sub_right, smul_apply,
    real_inner_smul_right, smul_apply, real_inner_smul_right, one_apply_eq_self,
    unifiedB₀, unifiedX, inner_dOp, inner_dOp]
  have he := inner_dOp (1 : Fin 18 → ℝ) x
  rw [dOp_one, one_apply_eq_self] at he
  rw [he, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Pi.one_apply, Function.comp_apply]
  linarith only [mul_le_mul_of_nonneg_right (hd (base i)) (sq_nonneg (x.ofLp i))]

theorem eighth_obstruction (hc : 3 / 5 ≤ c) (hc1 : c < 1) (b : ℝ) :
    ¬ FullFaces c (jointUnifiedPhysical c b) := by
  rintro ⟨μ, hμ, ν, ρ, hp, law, faces, hid⟩
  let S := jointUnifiedPhysical c b
  have h1 := state_one_of_faceIdentities hid
  have hv : ρ (S.Z vertexId) = ∫ x, x ∂μ := hid.vertex id continuousOn_id
  have hz := law.mean.trans_eq hv.symm
  have hb : ρ S.B₀ = 3 / 4 * c * ρ (S.Z vertexId) := by
    rw [hv, state_B0_of_faceIdentities faces hid]
  have hx := hid.edge (fun _ => 1) (fun _ => 1) continuousOn_const continuousOn_const
  have hn : (∫ _ : Fin 5 → ℝ, (1 : ℝ) ∂ν) = 1 := by
    simpa using faces.marginal (fun _ => 1) continuousOn_const 0
  simp only [vertexFn_one, map_one, one_mul, mul_one, hn] at hx
  have hle := hp _ (separating_operator hc hc1)
  have hr : c < rVal c := by
    have : 0 ≤ rVal c := Real.sqrt_nonneg _
    nlinarith [rVal_sq c]
  change ρ (unifiedX c) = c at hx
  change ρ (unifiedB₀ c) = _ at hb
  erw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hb, h1] at hle
  nlinarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ c by linarith)]

/-- The norm tests concern the represented words. The clique state is independent of the
distinguished vector. The support parameter selects the chart or the cubic alphabet. -/
structure FaithfulNoncommRegressions (c : ℝ) (S : PhysicalSpace) (D : Set ℝ) : Prop where
  nullWord : S.L nullTestWord = 0
  marked : Real.sqrt (1 + 3 * S.b ^ 2 / 64) ≤ ‖S.L (markedObstructionWord S.b)‖
  unmarked : Real.sqrt 3 / 8 ≤ ‖S.L unmarkedWord‖
  markedMean : max (Real.sqrt 3 / 8) (3 / 4 * c ^ 2) ≤ ‖S.B₀‖
  linear : S.L markedLetter₁ = (1 - S.b) • S.L markedLetter₀ + S.b • S.B₁
  vertex : c ≤ ‖S.Z vertexId‖
  joint : HasJointMarkedVertex c S
  faces : FullFaces c S
  support : Supported S D
  comm : CommBound S
  square : S.X * S.X = (1 / 4 : ℝ) • 1 + S.B₀

private theorem assemble {S : PhysicalSpace} {D : Set ℝ}
    (hm : Real.sqrt (1 + 3 * S.b ^ 2 / 64) ≤ ‖S.L (markedObstructionWord S.b)‖)
    (hu : max (Real.sqrt 3 / 8) (3 / 4 * c ^ 2) ≤ ‖S.B₀‖)
    (hv : c ≤ ‖S.Z vertexId‖) (hs : Supported S D) (hd : CommBound S)
    (hf : FullFaces c S) : FaithfulNoncommRegressions c S D := by
  refine ⟨S.L_nullTestWord, hm, ?_, hu, physical_L_markedLetter₁ S, hv, ?_, hf, hs, hd, S.limit⟩
  · rw [physical_L_unmarkedWord]
    exact (le_max_left _ _).trans hu
  · obtain ⟨μ, hμ, ν, ρ, hp, law, faces, hid⟩ := hf
    exact joint_marked_vertex_of_faceIdentities hp law faces hid

theorem regressions_of_row9_boca_comparison
    (ν : ProbabilityMeasure (Fin 5 → ℝ))
    (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (M : PointedModel) (hcen : M.Centered)
    (S : PhysicalSpace) (T : PhysicalStageComparison S)
    (hb : ∀ n, BocaFrameMomentBounds seq (stageAlphabet n) M 0 S.b (T.L n)) :
    FaithfulNoncommRegressions c S twoCompSet := by
  refine assemble (sqrt_one_add_le_norm_marked_of_row9_boca_comparison seq hmono M S T hb)
    (max_variance_markedMean_le_norm_B0_of_row9_boca_comparison seq ν hmono hc hratio hν
      M hcen S T hb)
    (le_norm_vertexId_of_row9_boca_comparison seq ν hmono hc hratio hν M hcen S T hb)
    (norm_vertex_ge_sup_twoComp_of_row9_boca_comparison seq hmono S M T hb)
    (comm_row9 seq hmono S M T hb) ?_
  have hνw := (seq.weaklyConvergesTo_iff_tendsto ν).mpr hν
  have := S.separable
  have : ∀ n, SeparableSpace (LinearMap.range (T.L n)) := T.separable
  have hMB (n : ℕ) := bocaFrames_momentBounds seq (stageAlphabet n) M 0 S.b hmono hc hratio
    (T.unit n) (hb n)
  obtain ⟨σ, τ, a, ρ, hσ, hτ, -, -, hpos, hin, hout⟩ :=
    MatrixFrames.exists_iterated_limit_state T.L (L := S.L.toLinearMap) S.L.map_one
      T.norm_tendsto (fun n => bocaFrames seq (stageAlphabet n) M 0 S.b) hMB
      hmono.tendsto_atTop tendsto_map
  have hid := faceIdentities_of_stage_limits seq hνw hratio S.Z S.X S.B₀ S.B hmono M hcen S.b ρ
    fun x I I' hs hI =>
      iterated_limit_value hσ hτ (s := fun n k =>
        (bocaFrames seq (stageAlphabet n) M 0 S.b).sample (seq.p k) x)
        (fun n => hin n x) hs hI (hout x)
  have : IsProbabilityMeasure ((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) :=
    isProbabilityMeasure_marginal0 ν
  have hfaces := limit_exchangeableFaces seq hνw (integral_marginal0_bcf ν)
  have hlaw := limit_cliqueFaceLaw_fourthMoment seq hνw (integral_marginal0_bcf ν) hc hratio
  exact ⟨_, inferInstance, _, ρ.toLinearMap, hpos, cliqueFaceLaw_lifted hlaw hfaces,
    exchangeableFaces_lifted hfaces, hid⟩

theorem regressions_of_row11_chart_comparison
    (ν : ProbabilityMeasure (Fin 5 → ℝ)) (hmono : StrictMono seq.p) {c : ℝ} (hc : 0 < c)
    (hratio : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c))
    (hν : Tendsto seq.fiveFaceProb atTop (𝓝 ν)) (β₀ : ℝ) (S : PhysicalSpace)
    (hb : CliqueFrameSecondMoment.ChartWordMomentBounds seq S.L β₀ S.b) :
    FaithfulNoncommRegressions c S (Icc (-2) 2) := by
  refine assemble (marked_bound seq hmono S hb)
    (max_variance_markedMean_le_norm_B0_of_row11_chart_comparison seq ν hmono hc hratio hν
      β₀ S hb)
    (le_norm_vertexId_of_row11_chart_comparison seq ν hmono hc hratio hν β₀ S hb)
    ?_ (comm_row11 seq hmono S hb) ?_
  · intro f x _
    rw [← Real.norm_eq_abs]
    exact (f.norm_coe_le_norm x).trans
      (norm_vertex_ge_sup_Icc_of_row11_chart_comparison seq hmono S hb f)
  have hνw := (seq.weaklyConvergesTo_iff_tendsto ν).mpr hν
  have := S.separable
  have hM := chartFrames_momentBounds seq hmono
    (CliqueFrameSecondMoment.chartMomentBounds_of_word seq hc hratio hb)
  have hmatch := chartFrames_cliqueFrameMatching seq hmono S.Z S.X S.B₀ S.B β₀ S.b
  have : IsProbabilityMeasure ((ν : Measure (Fin 5 → ℝ)).map fun v => v 0) :=
    isProbabilityMeasure_marginal0 ν
  obtain ⟨ρ, -, -, hpos, hid⟩ :=
    exists_state_with_face_identities_of_cliqueFrameMatching seq hνw (integral_marginal0_bcf ν)
      hratio hM hmono.tendsto_atTop tendsto_map hmatch
  exact ⟨_, inferInstance, _, ρ.toLinearMap, hpos,
    limit_cliqueFaceLaw_fourthMoment seq hνw (integral_marginal0_bcf ν) hc hratio,
    limit_exchangeableFaces seq hνw (integral_marginal0_bcf ν), hid⟩

include hmono in
/-- Every finite-dimensional vertex operator satisfies a nonzero polynomial relation. -/
theorem not_finite_dimensional (S : PhysicalSpace) [FiniteDimensional ℝ S.G] :
    ¬ Comparison seq S := by
  intro hb
  let : FiniteDimensional ℝ (S.G →L[ℝ] S.G) :=
    FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℝ)
      ContinuousLinearMap.coe_injective
  obtain ⟨p, hp, he⟩ := IsIntegral.of_finite ℝ (S.Z vertexId)
  change Polynomial.aeval (S.Z vertexId) p = 0 at he
  rw [Polynomial.aeval_algHom_apply] at he
  apply hp.ne_zero
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.Icc_infinite (by norm_num : (1 : ℝ) < 2)).mono fun x hx => ?_
  have hm : x ∈ twoCompSet := Or.inr hx
  let y : Icc (-2 : ℝ) 2 := ⟨x, twoCompSet_subset_Icc hm⟩
  have h := comparison_support seq hmono S hb (Polynomial.aeval vertexId p) y hm
  rw [he, norm_zero, abs_nonpos_iff] at h
  change p.eval x = 0
  rw [← Polynomial.coe_aeval_eq_eval]
  change Polynomial.aeval (ContinuousMap.evalAlgHom ℝ ℝ y vertexId) p = 0
  rw [Polynomial.aeval_algHom_apply]
  exact h

/-- Even before compression every word containing the gap letter vanishes. -/
theorem boca_gap (hq : Fintype.card K % 4 = 1) (A : AlphabetStage)
    (M : PointedModel) (β b : ℝ) :
    ∃ (a : ℝ → ℝ) (ha : Continuous a), a 0 = 1 ∧ ∀ u v : ChartWord,
      bocaWord hq A M β b (u * vertexWord a ha.continuousOn * v) = 0 := by
  obtain ⟨a, ha, h0, hz, _, _⟩ := gap_letter
  refine ⟨a, ha, h0, fun u v => ?_⟩
  have he : (fun i => a (polyAtom A.s i)) = 0 :=
    funext fun i => hz _ (polyAtom_mem_twoComp A.s i)
  rw [map_mul, map_mul, bocaWord_vertexWord, he, map_zero, mul_zero, zero_mul]

/-- The exact extra condition for extending the Boca result to the middle interval. -/
def DetectsGap (S : PhysicalSpace) : Prop :=
  ∀ f : VertexAlgebra, (∀ x : Icc (-2 : ℝ) 2, x.val ∈ twoCompSet → f x = 0) →
    S.Z f = 0 → f = 0

include hmono in
theorem norm_vertex_ge_sup_Icc_of_row9_boca_comparison (S : PhysicalSpace)
    (M : PointedModel) (T : PhysicalStageComparison S) (hb : Boca seq S M T) :
    (∀ f : VertexAlgebra, ‖f‖ ≤ ‖S.Z f‖) ↔ DetectsGap S := by
  constructor
  · intro h f _ hf
    have he := h f
    rwa [hf, norm_zero, norm_le_zero_iff] at he
  · intro h f
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
    rw [Real.norm_eq_abs]
    refine kernel_bound S x (fun g hg => ?_) f
    have he : g = 0 := by
      refine h g (fun y hy => ?_) hg
      have hu := norm_vertex_ge_sup_twoComp_of_row9_boca_comparison seq hmono S M T hb g y hy
      rwa [hg, norm_zero, abs_nonpos_iff] at hu
    rw [he]
    rfl

end Paley.FreeProb.Rows9And11FaithfulSpectrumObstruction
