/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows7To12UnconditionalComparison
public import Paley.FreeProb.Row6ModelEdgeBranchAndFiberBridge
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Row6ModelEdgeBranchAndFiberBridge
import all Paley.FreeProb.Row6BranchAndScalarCert
import all Paley.Tree.OuterFiberTest2Engine
import all Paley.Tree.OuterFiberGramCert
import all Paley.Tree.FreeProductRealization
import Mathlib.Tactic

/-!
# The two sources in the amalgamated free product

The chart has mass one quarter. The sign projection removes another factor of six.
We keep both normalizations explicit when passing to the reduced representation.

* `trialLaw_of_openWord` transfers finite trials to the amalgamated representation.
* `source_tree` identifies the two deterministic sources with the tree certificate.
* `Scalar.cauchyTest` uses a new Gram matrix on the tree axis and two convex interpolations.
* `sourceBound_semiweight` is unconditional. The marked Mellin letter is centered.
 The deterministic inverse uses the full degree-eight polynomial, including its constant.
* `rows7To12_of_openWord_only` needs just the arithmetic hypothesis.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Rows7To12MomentBoundDischargePush

open Paley.Arithmetic AppendixAAdmissible Paley.Quartet
open Paley.Tree hiding precision
open Row5DetAndAltOpenPaths Row5PunctureAndRuleCombinatorics Row5DetRuleAndCenterComplete
open Row5SineDiagonalization AmalgamatedCentering ChartToOpenPathComparison
open Row5SineSpaceModel Row5FiniteFieldChart Row5TrueSymbolicBridge Row5AmalgFreeProduct
open Row5ModelRealization Row5CenteringAndRule Row5FromOpenWordOnly
open Row6AmalgArithmeticBridge Row6ModelEdgeBranchAndFiberBridge
open Rows7To12FromOpenWordCascadePush Rows7To12ModelComparisonsPush
open Rows7To12UnconditionalComparisonPush Row10AndRow7OpenWordBridge
open QuartetWordExpansion QuartetFreeMoments Filter Topology
open scoped RealInnerProductSpace Matrix

attribute [local instance] Rows7To12ModelComparisonsPush.instPrime

variable (ho : Rows6To23.OpenWordCancellationStmt)

private abbrev Raw := List (Sigma row5TrueSymbolicSystem.Gen)

private lemma root_limit :
    Tendsto (fun n => Real.sqrt (prime n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp primeModFourSeq_tendsto_atTop)

include ho in
private theorem raw_limit (u : Raw) :
    Tendsto (fun n => sineCornerTrace (prime n) (good n)
      (evalRaw (primeRow5TrueRealization _ (good n)) u)) atTop
      (𝓝 (amalgTrace (evalRaw row5AmalgTrueRealization u))) := by
  have hCb := baseC_pos
  obtain ⟨Cd, CQd, hCd, hCQd, hd⟩ := abs_det_sub_le_unconditional
  obtain ⟨Cm, CQm, hCm, hCQm, hm⟩ := abs_mel_sub_le_of_openWord ho
  obtain ⟨Ca, CQa, hCa, hCQa, ha⟩ := abs_trace_centeredWord_le
    (centeredAltWordStmt_of_openPathLift ho centeredOpenPathLiftStmt_unconditional)
  set Q := 12 + CQd + CQa + CQm
  set C := baseC + Cm + Cd + Ca
  let j := u.length + totalDeg row5TrueSymbolicSystem u
  have hQ : 1 ≤ Q := by linarith
  have hC : 0 < C := by positivity
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim := (tendsto_const_nhds (x := C * Q ^ j)).div_atTop root_limit
  have hlim' := (hlim.add hlim).const_mul (3 * (10 : ℝ) ^ u.length)
  rw [add_zero, mul_zero] at hlim'
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim'
  refine Eventually.of_forall fun n => ?_
  rw [Real.norm_eq_abs]
  have hε : 0 ≤ C * Q ^ j / Real.sqrt (prime n) := by positivity
  have hp := good n
  have hn := primeModFourSeq_ge_thirteen n
  refine abs_trace_sub_model_le_of_marginal_and_alt _ (sineCornerTrace _ hp)
    (sineCornerTrace_tracial _ hp) _ amalgTrace row5Amalg_tracial row5Amalg_hmod_single
    row5Amalg_hmod_free u hε hε ?_ ?_ ?_
  · intro k hk
    rw [amalgTrace_apply, row5Amalg_trace_evalB]
    exact (abs_base_sub_le_unconditional _ hp hn k).trans
      (div_sqrt_le_of_pow_le _ (by linarith) hCb.le (by norm_num) (by linarith)
        hQ (hk.trans (Nat.le_add_left _ _)))
  · intro s g hg
    rw [amalgTrace_apply, row5Amalg_trace_evalG]
    cases s with
    | det =>
      exact (hd _ hp hn g).trans (div_sqrt_le_of_pow_le _ (by linarith) hCd.le
        (by linarith) (by linarith) hQ (hg.trans (Nat.le_add_left _ _)))
    | mel =>
      exact (hm _ hp hn g).trans (div_sqrt_le_of_pow_le _ (by linarith) hCm.le
        (by linarith) (by linarith) hQ (hg.trans (Nat.le_add_left _ _)))
  · intro v hv hlv hdv
    exact (ha _ hp hn v hv).trans (div_sqrt_le_of_pow_le _ (by linarith) hCa.le
      (by linarith) (by linarith) hQ (Nat.add_le_add hlv hdv))

private lemma different_perm {π : Perm} (hπ : π ≠ 1) {U : Op ho} (hu : U ∈ lines ho π) :
    ⟪vacuum ho, U (vacuum ho)⟫ = 0 := by
  induction hu using Submodule.span_induction with
  | mem U h =>
    obtain ⟨w, hw, rfl⟩ := h
    change Line π w at hw
    rw [path, vacuum_path]
    cases hw with
    | det g =>
      rw [modelTrace_det ho, detMean, ite_eq_right]
      exact fun h => (hπ h.2.2).elim
    | insert g p hp hv ha =>
      exact modelTrace_admissible ho
        ⟨⟨.mellin p.1 p.2, by simp [melPath], rfl⟩, (Line.insert g p hp hv ha).valid⟩
  | zero => simp
  | add a b _ _ ha hb => simp [inner_add_right, ha, hb]
  | smul a b _ hb => simp [real_inner_smul_right, hb]

private lemma sign_sum :
    op ho signProjTorusCombo = ∑ π : Perm, sgnCoef π • path ho (dets [.perm π]) := by
  have h (l : List Perm) : op ho (l.flatMap fun π => scaleCombo (sgnCoef π) (permCombo π)) =
      (l.map fun π => sgnCoef π • path ho (dets [.perm π])).sum := by
    induction l with
    | nil =>
      have hz : elt [] = 0 := Subtype.ext (funext fun n =>
        evalCombo_nil (hq := card_zmod_mod_four _ (good n)))
      simp [op, hz]
    | cons π l ih =>
      rw [List.flatMap_cons, op_append, op_scale, ih, List.map_cons, List.sum_cons]
      rfl
  rw [signProjTorusCombo, h, Finset.sum_map_toList]

private lemma sign_trace (U : Op ho) (h : Respects ho U 1)
    (hc : chart ho * U = U) :
    6 * ⟪vacuum ho, (sign ho * U) (vacuum ho)⟫ = ⟪vacuum ho, U (vacuum ho)⟫ := by
  have hu : U ∈ lines ho 1 := by
    have he := h 1 _ (line_mem ho (Line.det []))
    rw [show dets [] = [] from rfl, path_id, mul_one, mul_one] at he
    exact he
  have hp : path ho (dets [.perm 1]) = 1 :=
    (det_eq ho (g := []) (by rfl)).trans (path_id ho)
  rw [sign, signProjCombo, op_mul, op_mul, mul_assoc, ← chart, hc, sign_sum, Finset.mul_sum,
    Finset.sum_mul, _root_.sum_apply, inner_sum, Finset.sum_eq_single (1 : Perm)]
  · rw [mul_smul_comm, smul_mul_assoc, hp, mul_one, hc, _root_.smul_apply,
      real_inner_smul_right]
    norm_num [sgnCoef]
    ring
  · intro π _ hπ
    have he := ((respects_chart ho).prod (respects_det ho [.perm π])) 1 U hu
    rw [show pm [.perm π] = π from mul_one π, one_mul, mul_one] at he
    rw [mul_smul_comm, smul_mul_assoc, _root_.smul_apply, real_inner_smul_right,
      different_perm ho hπ he, mul_zero]
  · simp

/-- A monomial before and after passage to the sign corner. -/
private def Mono (U : Op ho) (V : Row5AmalgAlg) : Prop :=
  Respects ho U 1 ∧ chart ho * U = U ∧
    ∃ (L : OpenCombo) (r a c : ℝ) (w : Raw) (d : ℝ),
      U = op ho L ∧ V = d • evalRaw row5AmalgTrueRealization w ∧
      ∀ n, ∃ M : CliqueFrameArithmeticBridge.ChartMat (FieldAt n),
        LocalOpenLift (card_zmod_mod_four _ (good n)) M L r a ∧ matOpNormLe M c ∧
        Commute (signProj (FieldAt n)) M ∧
        (d • evalRaw (primeRow5TrueRealization _ (good n)) w).val =
          embedLocalToSquare (signProj (FieldAt n) * M)

variable {ho} {U W : Op ho} {V Y : Row5AmalgAlg}

private theorem Mono.mul (h : Mono ho U V) (k : Mono ho W Y) :
    Mono ho (U * W) (V * Y) := by
  refine ⟨h.1.mul k.1, by rw [← mul_assoc, h.2.1], ?_⟩
  obtain ⟨l, r, a, c, w, d, rfl, rfl, hl⟩ := h.2.2
  obtain ⟨m, s, b, e, v, t, rfl, rfl, hm⟩ := k.2.2
  refine ⟨comboMul l m, r * e + a * s, a * b, c * e, w ++ v, d * t,
    (op_mul ho l m).symm, by rw [evalRaw_append, smul_mul_assoc, mul_smul_comm, smul_smul],
    fun n => ?_⟩
  obtain ⟨M, hM, hc, h₁, he⟩ := hl n
  obtain ⟨N, hN, hn, h₂, hf⟩ := hm n
  refine ⟨M * N, hM.mul hN hn, matOpNormLe_mul hc hn, h₁.mul_right h₂, ?_⟩
  rw [evalRaw_append, ← smul_smul, ← mul_smul_comm, ← smul_mul_assoc,
    SineCorner.val_mul, he, hf, ← embedLocalToSquare_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ M, ← h₁.eq, ← Matrix.mul_assoc,
    signProj_mul_self (card_zmod_mod_four _ (good n)), Matrix.mul_assoc]

private lemma factor_limit : Tendsto (fun n => torusFactor (prime n)) atTop (𝓝 4) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (16 : ℝ))).div_atTop root_limit)
  filter_upwards [primeModFourSeq_tendsto_atTop.eventually (eventually_ge_atTop 40)] with n hn
  rw [Real.norm_eq_abs]
  exact scale_bound (good n) hn

private theorem Mono.trace (h : Mono ho U V) :
    4 * ⟪vacuum ho, U (vacuum ho)⟫ = 6 * amalgTrace V := by
  rw [← sign_trace ho U h.1 h.2.1, mul_left_comm]
  congr 1
  obtain ⟨L, r, a, c, w, d, rfl, rfl, hl⟩ := h.2.2
  choose M hM hn _ he using hl
  have hv : Tendsto (fun n => normTrace (localTorusExt (signProj (FieldAt n) * M n)))
      atTop (𝓝 ⟪vacuum ho, (sign ho * op ho L) (vacuum ho)⟫) := by
    rw [sign, ← op_mul]
    have ht := matrix_element ho (L := comboMul signProjCombo L)
      (A := fun n => localTorusExt (signProj (FieldAt n) * M n)) (R := 1 * c + 1 * r)
      (fun n => ((localOpenLift_signProj _).mul (hM n) (hn n)).1) 1 1
    exact ht.congr fun n => by
      change normTrace ((1 : Mat n)ᵀ * _ * 1) = _
      rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [map_smul, smul_eq_mul]
  refine tendsto_nhds_unique (factor_limit.mul hv) (((raw_limit ho w).const_mul d).congr ?_)
  intro n
  rw [← smul_eq_mul, ← map_smul]
  change (d • evalRaw (primeRow5TrueRealization _ (good n)) w).val.trace / _ = _
  rw [he, embedLocalToSquare_trace, ← Fintype.card_coe, ← normTrace,
    normTrace_eq_torusFactor_mul]
  rfl

/-- Compression of the coordinate and the centered marked letter. -/
def edge : Row5AmalgAlg := row6ModelP * row5AmalgU * row6ModelP

def marked (b : ℝ) : Row5AmalgAlg :=
  row5ScaleA b • row5AmalgL quartetSymPT2P +
    row6ModelP * (row5ScaleY b • row5AmalgPhi10) * row6ModelP

def pencil (b : ℝ) (p : WeightedInverse.Test) : Row5AmalgAlg :=
  p.z • row6ModelP - marked b - p.lam • edge

private inductive Match (ho : Rows6To23.OpenWordCancellationStmt) :
    Op ho → Row5AmalgAlg → Prop
  | mono {U : Op ho} {V : Row5AmalgAlg} : Mono ho U V → Match ho U V
  | add {U W : Op ho} {V Y : Row5AmalgAlg} :
      Match ho U V → Match ho W Y → Match ho (U + W) (V + Y)
  | scale (c : ℝ) {U : Op ho} {V : Row5AmalgAlg} : Match ho U V → Match ho (c • U) (c • V)

private theorem Match.mul (h : Match ho U V) (k : Match ho W Y) :
    Match ho (U * W) (V * Y) := by
  induction h with
  | add _ _ i j => rw [add_mul, add_mul]; exact i.add j
  | scale c _ i => rw [smul_mul_assoc, smul_mul_assoc]; exact i.scale c
  | mono h =>
    induction k with
    | mono k => exact .mono (h.mul k)
    | add _ _ i j => rw [mul_add, mul_add]; exact i.add j
    | scale c _ i => rw [mul_smul_comm, mul_smul_comm]; exact i.scale c

private theorem Match.sub (h : Match ho U V) (k : Match ho W Y) :
    Match ho (U - W) (V - Y) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (k.scale (-1))

private theorem Match.trace (h : Match ho U V) :
    4 * ⟪vacuum ho, U (vacuum ho)⟫ = 6 * amalgTrace V := by
  induction h with
  | mono h => exact h.trace
  | add _ _ i j =>
    rw [_root_.add_apply, inner_add_right, map_add, mul_add, mul_add, i, j]
  | scale c _ i =>
    rw [_root_.smul_apply, real_inner_smul_right, map_smul, smul_eq_mul, mul_left_comm,
      i, mul_left_comm c]

variable (ho)

private theorem match_chart : Match ho (chart ho) row6ModelP := by
  refine .mono ⟨respects_chart ho, chart_idem ho, dPlusCombo, 1 / 2, 1, 1,
    [⟨.det, detWordP⟩], 1, rfl, ?_, fun n => ?_⟩
  · simp only [evalRaw, mul_one, one_smul, row5AmalgTrueRealization_P]
  · refine ⟨1, localOpenLift_one _, matOpNormLe_one, Commute.one_right _, ?_⟩
    simp only [evalRaw, mul_one, one_smul, primeRow5TrueRealization_P]
    rfl

private theorem match_edge : Match ho (X ho) edge := by
  refine .mono ⟨respects_X ho, chart_left ho (represents_poly 0 .edge), localXCombo,
    1, 1, 1, row6SymLetter 1, 1, rfl, ?_, fun n => ?_⟩
  · simp only [row6SymLetter, evalRaw, mul_one, one_smul, row5AmalgTrueRealization_PT1P, edge]
  · have hq := card_zmod_mod_four _ (good n)
    refine ⟨Spectral.localX _, localOpenLift_localX hq, matOpNormLe_localX hq,
      commute_signProj_localX hq, ?_⟩
    simp only [row6SymLetter, evalRaw, mul_one, one_smul, primeRow5TrueRealization_PT1P]
    refine (sineCornerSignProj_mul_S_mul_signProj_val hq).trans ?_
    rw [Matrix.mul_assoc,
      ← commute_signProj_localX hq, ← Matrix.mul_assoc, signProj_mul_self hq]

private theorem match_plain (b : ℝ) :
    Match ho ((1 - b) • op ho plain) (row5ScaleA b • row5AmalgL quartetSymPT2P) := by
  have hx := respects_X ho
  have hc : chart ho * X ho = X ho := chart_left ho (represents_poly 0 .edge)
  have he : op ho plain = X ho * X ho + (-(1 / 4 : ℝ)) • chart ho := by
    rw [plain, op_append, op_mul, op_scale]
    rfl
  refine .mono ⟨by rw [he]; exact ((hx.mul hx).add ((respects_chart ho).scale _)).scale _,
    by rw [he, mul_smul_comm, mul_add, mul_smul_comm, ← mul_assoc, hc, chart_idem],
    scaleCombo (1 - b) plain, |1 - b| * (1 * 1 + 1 * 1 + |(1 / 4 : ℝ)| * (1 / 2)),
    |1 - b| * (1 * 1 + |(1 / 4 : ℝ)| * 1), |1 - b| * (1 * 1 + |(1 / 4 : ℝ)| * 1),
    row6SymLetter 0, row5ScaleA b, (op_scale ..).symm, ?_, fun n => ?_⟩
  · simp only [row6SymLetter, evalRaw, mul_one, row5AmalgTrueRealization_PT2P]
  · have hq := card_zmod_mod_four _ (good n)
    have x := localOpenLift_localX hq
    have h := matOpNormLe_localX hq
    refine ⟨rawQuartetA _ b, ?_, ?_, commute_signProj_rawQuartetA hq b, ?_⟩
    · rw [rawQuartetA, sq, sub_eq_add_neg (_ * _), ← neg_smul]
      have hl := ((x.mul x h).add ((localOpenLift_one hq).smul (-(1 / 4)))).smul (1 - b)
      rw [abs_neg] at hl
      exact hl
    · rw [rawQuartetA, sq]
      exact matOpNormLe_smul (matOpNormLe_sub (matOpNormLe_mul h h)
        (matOpNormLe_smul matOpNormLe_one _)) _
    · simp only [row6SymLetter, evalRaw, mul_one, primeRow5TrueRealization_PT2P]
      rw [← cleanQuartetA_eq_signProj_mul_raw hq, primeSineCornerPT2P,
        row5ScaleA_smul_sineCornerPT2P]
      rfl

private theorem match_mellin (b : ℝ) :
    Match ho (b • op ho opB1Combo)
      (row6ModelP * (row5ScaleY b • row5AmalgPhi10) * row6ModelP) := by
  have hc := respects_chart ho
  have ht := respects_term ho
  refine .mono ⟨?_, ?_, scaleCombo b opB1Combo, |b| * (3 / 2), |b| * (3 / 2),
    |b| * (3 / 2), row6SymLetter 2, row5ScaleY b, (op_scale ..).symm, ?_, fun n => ?_⟩
  · rw [opB1Combo, op_mul, op_mul, opB1TorusCombo, op_append, op_append]
    exact ((hc.mul (((ht _).add (ht _)).add (ht _))).mul hc).scale _
  · rw [opB1Combo, op_mul, op_mul, ← chart, mul_smul_comm, ← mul_assoc,
      ← mul_assoc, chart_idem]
  · simp only [row6SymLetter, evalRaw, mul_one, row5AmalgTrueRealization_P,
      row5AmalgTrueRealization_Phi10, mul_smul_comm, smul_mul_assoc, mul_assoc]
  · have hq := card_zmod_mod_four _ (good n)
    refine ⟨rawQuartetB _ b, (localOpenLift_opB1 hq).smul _,
      matOpNormLe_smul (matOpNormLe_opB1_mellin hq) _, commute_signProj_rawQuartetB hq b, ?_⟩
    simp only [row6SymLetter, evalRaw, mul_one, primeRow5TrueRealization_P,
      primeRow5TrueRealization_Phi10]
    rw [← cleanQuartetB_eq_signProj_mul_raw hq, ← mul_assoc, ← smul_mul_assoc,
      ← mul_smul_comm, primeSineCornerPhi10, row5ScaleY_smul_sineCornerPhi10]
    exact ambientSignProj_mul_ambientMellinYSine_mul_ambientSignProj hq b

private theorem match_mark (b : ℝ) : Match ho (B ho b) (marked b) := by
  rw [B, mark, op_append, op_scale, op_scale]
  exact (match_plain ho b).add (match_mellin ho b)

private theorem match_pencil (b : ℝ) (p : WeightedInverse.Test) :
    Match ho (precision ho b p * chart ho) (pencil b p) := by
  have hx : X ho * chart ho = X ho := chart_right ho (represents_poly 0 .edge)
  have hb : B ho b * chart ho = B ho b := chart_right ho (represents_poly b .marked₀)
  rw [precision, facePrecision, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc,
    one_mul, hb, hx]
  exact (((match_chart ho).scale _).sub (match_mark ho b)).sub ((match_edge ho).scale _)

local notation "H" => Row5Hilbert
local notation "A" => quartetSymModel.dom
local notation "P" => quartetSymModel.projection
local notation "BaseFn" => ContinuousMap Base ℝ

def symbol (b : ℝ) (p : WeightedInverse.Test) : MelAlg :=
  melBaseEmbed (p.z • (1 : BaseFn) - row5ScaleA b • baseT₂ - p.lam • baseCoord) -
    row5ScaleY b • melPhi10

theorem pencil_eq_compression (b : ℝ) (p : WeightedInverse.Test) :
    reprOp (pencil b p) = row6P * piS (symbol b p) * row6P := by
  have he : pencil b p = row6ModelP * row5AmalgSMap (symbol b p) * row6ModelP := by
    simp only [pencil, marked, edge, symbol, quartetSymPT2P, row5AmalgU,
      map_sub, map_smul, map_one, map_mul, row5AmalgL_baseEmbed_eq_SMap,
      mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, row6ModelP_mul_self,
      row5AmalgPhi10, row6ModelP]
    abel
  rw [he, map_mul, map_mul]
  rfl

theorem edge_eq_compression :
    reprOp edge = row6P * piS (melBaseEmbed baseCoord) * row6P := by
  rw [edge, row5AmalgU, row5AmalgL_baseEmbed_eq_SMap, map_mul, map_mul]
  rfl

private theorem sandwich_symm (f : MelAlg) : SymOp (row6P * piS f * row6P) := by
  intro x y
  have hs (u v : H) : ⟪piS f u, v⟫ = ⟪u, piS f v⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      show (piS f).adjoint = piS f from piSOp_adjoint _]
  simp only [mul_apply_eq_comp, proj_inner, hs]

private theorem prec_chart (b : ℝ) (p : WeightedInverse.Test) :
    chart ho * precision ho b p = precision ho b p * chart ho := by
  have hx : X ho * chart ho = X ho := chart_right ho (represents_poly 0 .edge)
  have hy : chart ho * X ho = X ho := chart_left ho (represents_poly 0 .edge)
  have hb : B ho b * chart ho = B ho b := chart_right ho (represents_poly b .marked₀)
  have hc : chart ho * B ho b = B ho b := chart_left ho (represents_poly b .marked₀)
  simp only [precision, facePrecision, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    mul_one, one_mul, hx, hy, hb, hc]

private theorem pc_symm (b : ℝ) (p : WeightedInverse.Test) :
    SymOp (precision ho b p * chart ho) := by
  intro x y
  rw [mul_apply_eq_comp, precision_symm ho b p, chart_symm, ← mul_apply_eq_comp,
    prec_chart]

/-- The two vectors have the same coefficients against matched polynomials. -/
private structure Related (x : Space ho) (y : H) : Prop where
  fixed : chart ho x = x
  proj : row6P y = y
  word : ∃ U V, Match ho U V ∧ x = U (vacuum ho) ∧ y = reprOp V row5Vac
  test : ∀ U V, Match ho U V →
    4 * ⟪x, U (vacuum ho)⟫ = 6 * ⟪y, reprOp V row5Vac⟫

variable {ho} {x x' : Space ho} {y y' : H}

private lemma Match.left (h : Match ho U V) : chart ho * U = U := by
  induction h with
  | mono h => exact h.2.1
  | add _ _ i j => rw [mul_add, i, j]
  | scale _ _ i => rw [mul_smul_comm, i]

private lemma Related.add (h : Related ho x y) (k : Related ho x' y') :
    Related ho (x + x') (y + y') := by
  refine ⟨by rw [map_add, h.fixed, k.fixed], by rw [map_add, h.proj, k.proj], ?_, ?_⟩
  · obtain ⟨U, V, hu, rfl, rfl⟩ := h.word
    obtain ⟨W, Y, hw, rfl, rfl⟩ := k.word
    exact ⟨_, _, hu.add hw, rfl, by rw [map_add]; rfl⟩
  · intro U V hu
    rw [inner_add_left, inner_add_left, mul_add, mul_add, h.test U V hu, k.test U V hu]

private lemma Related.scale (c : ℝ) (h : Related ho x y) : Related ho (c • x) (c • y) := by
  refine ⟨by rw [map_smul, h.fixed], by rw [map_smul, h.proj], ?_, ?_⟩
  · obtain ⟨U, V, hu, rfl, rfl⟩ := h.word
    exact ⟨_, _, hu.scale c, rfl, by rw [map_smul]; rfl⟩
  · intro U V hu
    rw [real_inner_smul_left, real_inner_smul_left, mul_left_comm, h.test U V hu, mul_left_comm c]

private lemma Related.act (h : Related ho x y) (hu : Match ho U V) (hs : SymOp U)
    (ht : SymOp (reprOp V)) (hp : row6P * reprOp V = reprOp V) :
    Related ho (U x) (reprOp V y) := by
  refine ⟨by rw [← mul_apply_eq_comp, hu.left], by rw [← mul_apply_eq_comp, hp], ?_, ?_⟩
  · obtain ⟨W, Y, hw, rfl, rfl⟩ := h.word
    exact ⟨_, _, hu.mul hw, rfl, by rw [map_mul]; rfl⟩
  · intro W Y hw
    rw [hs, ht, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul]
    exact h.test _ _ (hu.mul hw)

variable (ho)

private lemma relate_chart :
    Related ho (chart ho (vacuum ho)) (row6P row5Vac) := by
  refine ⟨(chart_projection ho).idem _, proj_sq _, ⟨_, _, match_chart ho, rfl, rfl⟩, ?_⟩
  intro U V hu
  have he := ((match_chart ho).mul hu).trace
  rw [row6Trace_eq, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← chart_symm] at he
  rw [proj_inner]
  exact he

private lemma relate_edge : Related ho (X ho (vacuum ho)) (reprOp edge row5Vac) := by
  have h := (relate_chart ho).act (match_edge ho) (X_symm ho)
    (by rw [edge_eq_compression]; exact sandwich_symm _)
    (by rw [edge_eq_compression, ← mul_assoc, ← mul_assoc, row6P_sq])
  rw [← mul_apply_eq_comp, show X ho * chart ho = X ho from chart_right ho
    (represents_poly 0 .edge), ← mul_apply_eq_comp, show reprOp edge * row6P = reprOp edge by
      rw [edge_eq_compression, mul_assoc, row6P_sq]] at h
  exact h

private lemma relate_trial {b : ℝ} {p : WeightedInverse.Test} {L : OpenCombo} (h : Trial b p L) :
    ∃ y, Related ho (chart ho (op ho L (vacuum ho))) y := by
  induction h with
  | unit =>
    rw [show op ho (single []) = 1 from path_id ho, one_apply_eq_self]
    exact ⟨_, relate_chart ho⟩
  | chart =>
    rw [← chart, (chart_projection ho).idem]
    exact ⟨_, relate_chart ho⟩
  | edge =>
    rw [← X, ← mul_apply_eq_comp, (match_edge ho).left]
    exact ⟨_, relate_edge ho⟩
  | add _ _ i j =>
    obtain ⟨_, hi⟩ := i
    obtain ⟨_, hj⟩ := j
    rw [op_append, _root_.add_apply, map_add]
    exact ⟨_, hi.add hj⟩
  | scale c _ i =>
    obtain ⟨_, hi⟩ := i
    rw [op_scale, _root_.smul_apply, map_smul]
    exact ⟨_, hi.scale c⟩
  | step _ i =>
    obtain ⟨y, hi⟩ := i
    have he := hi.act (match_pencil ho b p) (pc_symm ho b p)
      (by rw [pencil_eq_compression]; exact sandwich_symm _)
      (by rw [pencil_eq_compression, ← mul_assoc, ← mul_assoc, row6P_sq])
    rw [mul_apply_eq_comp, hi.fixed] at he
    rw [op_mul, pencil_eq, mul_apply_eq_comp, ← mul_apply_eq_comp (chart ho),
      prec_chart, mul_apply_eq_comp]
    exact ⟨_, he⟩

open WeightedInverse (semiweight)

def src (a d : ℝ) : H := a • row6P row5Vac + d • reprOp edge row5Vac

def value (b : ℝ) (p : WeightedInverse.Test) (y : H) (a d : ℝ) : ℝ :=
  6 * (2 * ⟪src a d, y⟫ - ⟪y, reprOp (pencil b p) y⟫)

/-- The whole-torus vacuum contributes a nonnegative cost off the chart.
The two sources have no component there. -/
def TrialLaw (b : ℝ) (p : WeightedInverse.Test) : Prop :=
  ∀ L, Trial b p L → ∃ y : H, row6P y = y ∧
    ∀ a d, gain b p L a d ≤ value b p y a d

private lemma chart_cost (b : ℝ) (p : WeightedInverse.Test) (hz : 0 ≤ p.z)
    (x : Space ho) :
    ⟪chart ho x, precision ho b p (chart ho x)⟫ ≤ ⟪x, precision ho b p x⟫ := by
  have hx : X ho * chart ho = X ho := chart_right ho (represents_poly 0 .edge)
  have hb : B ho b * chart ho = B ho b := chart_right ho (represents_poly b .marked₀)
  have h : precision ho b p (chart ho x) =
      precision ho b p x - p.z • (x - chart ho x) := by
    simp only [precision, facePrecision, _root_.sub_apply, _root_.smul_apply,
      one_apply_eq_self, ← mul_apply_eq_comp (X ho), ← mul_apply_eq_comp (B ho b), hx, hb,
      smul_sub]
    abel
  rw [chart_symm, ← mul_apply_eq_comp, prec_chart, mul_apply_eq_comp,
    (chart_projection ho).idem, h, inner_sub_right, real_inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq]
  exact sub_le_self _ (mul_nonneg hz (sub_nonneg.mpr (chart_le ho x)))

include ho in
theorem trialLaw_of_openWord (b : ℝ) (p : WeightedInverse.Test) (hz : 0 ≤ p.z) :
    TrialLaw b p := by
  intro L hl
  let x := op ho L (vacuum ho)
  obtain ⟨y, hy⟩ := relate_trial ho hl
  refine ⟨(1 / 2 : ℝ) • y, by rw [map_smul, hy.proj], fun a d => ?_⟩
  obtain ⟨W, Y, hw, he, hf⟩ := hy.word
  have hh := hy.test _ _ ((match_pencil ho b p).mul hw)
  rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, ← he, hy.fixed,
    ← hf] at hh
  have h₁ := (relate_chart ho).test _ _ hw
  have h₂ := (relate_edge ho).test _ _ hw
  rw [← he, ← hf, ← chart_symm, (chart_projection ho).idem] at h₁
  have hxc : chart ho * X ho = X ho := (match_edge ho).left
  rw [← he, ← hf, ← chart_symm, ← mul_apply_eq_comp, hxc] at h₂
  rw [gain_eq ho, probe, chartVac, map_smul, ← mul_apply_eq_comp,
    show X ho * chart ho = X ho from chart_right ho (represents_poly 0 .edge)]
  simp only [value, src, map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_right]
  linarith only [hh, chart_cost ho b p hz x, congrArg (a * ·) h₁, congrArg (d * ·) h₂]

/-- The analytic test has no path choices or finite fields. -/
def SourceBound (b : ℝ) (p : WeightedInverse.Test) : Prop :=
  ∀ y : H, row6P y = y → ∀ a d, value b p y a d ≤ budget p.M a d

theorem moment_of_law {b : ℝ} {p : WeightedInverse.Test} (hp : p.M.PosDef)
    (hl : TrialLaw b p) (hs : SourceBound b p) : MomentBound b p := by
  intro L h
  obtain ⟨y, hy, hk⟩ := hl L h
  exact (optimize hp _ _ _).mp fun a d => (hk a d).trans (hs y hy a d)

include ho in
theorem moment_of_source (hs : SourceBound Degree8.b' semiweight) :
    MomentBound Degree8.b' semiweight :=
  moment_of_law semiweight_moment_posDef
    (trialLaw_of_openWord ho _ _ (by norm_num [semiweight, Degree8.z'])) hs

theorem bounds_of_source (hs : SourceBound Degree8.b' semiweight)
    (h : Rows6To23.OpenWordCancellationStmt) : Bounds :=
  bounds_of_moment h (moment_of_source h hs)

/-! ## The deterministic inverse in the six copies of the tree -/

open Paley.Tree.Realization (TreeH embed embed_dense precisionOp)
local notation "b₈" => (Degree8.b' : ℝ)
local notation "r₈" => (Degree8.r : ℝ)

def shift : BaseFn := ∑ k ∈ Finset.range 9, (Degree8.d k : ℝ) • chebT k

def basePrecision : BaseFn :=
  semiweight.z • (1 : BaseFn) - row5ScaleA b₈ • baseT₂ - semiweight.lam • baseCoord - shift

def det : A := P * ιA basePrecision * P

private theorem expansion :
    basePrecision = ∑ k ∈ Finset.range 9, (degree8ChebCoeff k : ℝ) • chebT k := by
  have h (k : ℕ) : (degree8ChebCoeff k : ℝ) = (if k = 0 then semiweight.z else 0) -
      (if k = 2 then row5ScaleA b₈ else 0) - (if k = 1 then semiweight.lam else 0) -
      (Degree8.d k : ℝ) := by
    match k with
    | 0 | 1 | 2 | n + 3 =>
      simp [degree8ChebCoeff, row5ScaleA, semiweight, sub_eq_add_neg, add_comm]
  simp_rw [h, sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib]
  simp [basePrecision, shift, chebT_two, show chebT 1 = baseCoord from rfl,
    show chebT 0 = 1 from rfl]

private theorem pair_form (v : FreeFourInv →₀ ℝ) :
    ⟪embed v, quartetPairAvg basePrecision (embed v)⟫ = degree8TreeQuad v := by
  rw [Realization.embed_inner, degree8TreeQuad_eq_treeChebAvg]
  refine Finset.sum_congr rfl fun x _ => congrArg (v x * ·) ?_
  simp_rw [← avg_cheb]
  rw [expansion]
  simp only [quartetPairAvg, map_sum, map_smul, _root_.smul_apply, _root_.sum_apply,
    lp.coeFn_smul, lp.coeFn_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem avg_symm (u : BaseFn) : SymOp (quartetPairAvg u) := by
  intro x y
  simp only [quartetPairAvg, _root_.smul_apply, _root_.sum_apply, real_inner_smul_left,
    real_inner_smul_right, inner_sum, sum_inner, pairAt, pairFuncCalc_symm _ _ _ _ _ _]

theorem avg_precision : r₈ • quartetPairAvg basePrecision = precisionOp := by
  have h (x : TreeH) : r₈ * ⟪x, quartetPairAvg basePrecision x⟫ = ⟪x, precisionOp x⟫ := by
    refine embed_dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
    rw [Realization.precision_form, pair_form]
    rfl
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
  have he := h (y + x)
  rw [map_add, map_add, inner_add_left, inner_add_left, inner_add_right, inner_add_right,
    inner_add_right, inner_add_right, ← avg_symm _ y x, ← Realization.precision_symm y x,
    real_inner_comm x, real_inner_comm x] at he
  rw [_root_.smul_apply, real_inner_smul_right]
  rw [← avg_symm _ y x, ← Realization.precision_symm y x,
    real_inner_comm x, real_inner_comm x]
  linarith only [he, h x, h y]

private lemma avg_edge : quartetPairAvg baseCoord = Realization.X := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine embed_dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
  refine lp.ext <| funext fun w => ?_
  rw [Realization.X_first, show ⇑(embed v) = ⇑v from funext (Realization.embed_apply v)]
  exact avg_cheb 1 v w

private lemma det_lift : det.val = quartetLift (quartetPairAvg basePrecision) :=
  quartetP_mul_quartetMulBase_mul_quartetP _

private lemma det_sym : symAdj det = det := by
  have hs : symAdj P = P := Subtype.ext ((symOp_iff_adjoint_eq quartetP).mp quartetP_symm)
  simp only [det, symAdj_mul, symAdj_baseEmbed, hs, mul_assoc]

private lemma det_gap (x : QuartetH) :
    (Degree8.delta : ℝ) * ⟪x, quartetP x⟫ ≤ ⟪x, det.val x⟫ := by
  rw [det_lift, quartetP, lift_form, lift_form, one_apply_eq_self]
  have h := Realization.precision_coercive (quartetMean x)
  rw [← avg_precision, _root_.smul_apply, real_inner_smul_right] at h
  apply le_of_mul_le_mul_left _ degree8_r_pos
  linarith only [h]

lemma inverse_exists :
    (∃ t : ℝ, 0 < t ∧ ‖(1 : A) - t • det‖ ≤ 1) ∧
    ∃ R : A, det * R = P ∧ P * R = R := by
  have hs : det.val.adjoint = det.val := congrArg Subtype.val det_sym
  have h₂ (x : QuartetH) : 0 ≤ ⟪x, quartetP x⟫ := by
    rw [quartetP, lift_form, one_apply_eq_self, real_inner_self_eq_norm_sq]
    positivity
  have h₃ (x : QuartetH) : ⟪x, quartetP x⟫ ≤ ‖x‖ ^ 2 := by
    have h := real_inner_self_nonneg (x := x - quartetP x)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, quartetP_symm, quartetP_symm,
      ← mul_apply_eq_comp, quartetP_proj, real_inner_self_eq_norm_sq] at h
    linarith
  let F := (1 : A) - P + det
  let m := (Degree8.delta : ℝ)
  have hm : 0 < m := degree8_delta_pos
  have hF (x : QuartetH) : m * ‖x‖ ^ 2 ≤ ⟪x, F.val x⟫ := by
    change _ ≤ ⟪x, x - quartetP x + det.val x⟫
    rw [inner_add_right, inner_sub_right, real_inner_self_eq_norm_sq]
    linarith only [det_gap x, mul_le_mul_of_nonneg_right
      (show m ≤ 1 by norm_num [m, Degree8.delta]) (sub_nonneg.mpr (h₃ x))]
  have hsa : F.val.adjoint = F.val := by
    change ((1 : QuartetH →L[ℝ] QuartetH) - quartetP + det.val).adjoint = _
    rw [map_add, map_sub, hs, (symOp_iff_adjoint_eq _).mp quartetP_symm,
      ContinuousLinearMap.adjoint_one]
    rfl
  let t := (1 + m + ‖F.val‖ + ‖det.val‖)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hb (z : ℝ) (hz : z ≤ 1 + m + ‖F.val‖ + ‖det.val‖) : t * z ≤ 1 := by
    unfold t
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact hz
  have hu := hb m (by linarith [norm_nonneg F.val, norm_nonneg det.val])
  have hcon := contract_form F hsa t m ht (sub_nonneg.mpr hu)
    (hb _ (by linarith [norm_nonneg det.val])) hF
  have : CompleteSpace A := quartetSymModel.closed.completeSpace_coe
  have hunit := isUnit_one_sub_of_norm_lt_one
    (hcon.trans_lt (sub_lt_self _ (mul_pos ht hm)))
  rw [sub_sub_cancel] at hunit
  have hf : IsUnit F := by
    simpa only [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using
      ((isUnit_iff_ne_zero.mpr (inv_ne_zero ht.ne')).map (algebraMap ℝ A)).mul hunit
  have hpp : P * P = P := Subtype.ext quartetSymModel.proj
  have hp : P * det = det := by rw [det, ← mul_assoc, ← mul_assoc, hpp]
  have hp' : det * P = det := by rw [det, mul_assoc, hpp]
  have he : P * F = det := by unfold F; rw [mul_add, mul_sub, mul_one, hpp, sub_self, zero_add, hp]
  refine ⟨⟨t, ht, ?_⟩, P * Ring.inverse F, ?_, ?_⟩
  · simpa only [mul_zero, sub_zero] using contract_form det hs t 0 ht (by simp)
      (hb _ (by linarith [norm_nonneg F.val])) (fun x => by
        rw [zero_mul]
        exact (mul_nonneg hm.le (h₂ x)).trans (det_gap x))
  · rw [← mul_assoc, hp', ← he, mul_assoc, Ring.mul_inverse_cancel _ hf, mul_one]
  · rw [← mul_assoc, hpp]

def Rdet : A := inverse_exists.2.choose

theorem Rdet_right : det * Rdet = P := inverse_exists.2.choose_spec.1

theorem Rdet_fixed : P * Rdet = Rdet := inverse_exists.2.choose_spec.2

theorem Rdet_lift : Rdet.val = quartetLift (r₈ • Realization.resolvent) := by
  have hi : (r₈ • Realization.resolvent) * quartetPairAvg basePrecision = 1 := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [mul_apply_eq_comp, _root_.smul_apply, ← map_smul, ← _root_.smul_apply,
      avg_precision, Realization.resolvent_precision, one_apply_eq_self]
  have ha : det.val * Rdet.val = quartetP := congrArg Subtype.val Rdet_right
  have hb : quartetP * Rdet.val = Rdet.val := congrArg Subtype.val Rdet_fixed
  rw [det_lift] at ha
  calc
    _ = quartetP * Rdet.val := hb.symm
    _ = _ := by
      rw [quartetP, ← hi, ← lift_mul, mul_assoc, ha, quartetP, lift_mul, mul_one]

private def coord : A := P * ιA baseCoord * P

private theorem coord_lift : coord.val = quartetLift Realization.X :=
  (quartetP_mul_quartetMulBase_mul_quartetP _).trans (congrArg quartetLift avg_edge)

private def sourceOp (a d : ℝ) : A := a • P + d • coord

private theorem source_eq (a d : ℝ) : src a d = piA (sourceOp a d) row5Vac := by
  rw [sourceOp, coord, piA_add, piA_smul, piA_smul, map_mul, map_mul, piA_baseEmbed_eq_piS,
    src, edge_eq_compression]
  rfl

private def treeSource (a d : ℝ) : TreeH →L[ℝ] TreeH :=
  a • (1 : TreeH →L[ℝ] TreeH) + d • Realization.X

private lemma source_lift (a d : ℝ) :
    (sourceOp a d).val = quartetLift (treeSource a d) := by
  change a • quartetP + d • coord.val = _
  rw [coord_lift, quartetP]
  refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => ?_
  simp only [treeSource, _root_.smul_apply, _root_.add_apply, lp.coeFn_smul, lp.coeFn_add,
    Pi.add_apply, Pi.smul_apply, quartetLift_apply]

private lemma treeSource_symm (a d : ℝ) : SymOp (treeSource a d) := by
  have hx : SymOp Realization.X := avg_edge ▸ avg_symm baseCoord
  intro x y
  simp only [treeSource, _root_.smul_apply, _root_.add_apply, one_apply_eq_self, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, hx x y]

private lemma src_symm (a d : ℝ) : SymOp (piA (sourceOp a d)) := by
  rw [sourceOp, coord, piA_add, piA_smul, piA_smul, map_mul, map_mul, piA_baseEmbed_eq_piS,
    ← row6P_eq]
  intro x y
  simp only [_root_.smul_apply, _root_.add_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, proj_inner,
    sandwich_symm (melBaseEmbed baseCoord) x y]

private lemma vacuum_lift (F : A) (T : TreeH →L[ℝ] TreeH) (he : F.val = quartetLift T) :
    6 * ⟪row5Vac, piA F row5Vac⟫ = ⟪Realization.Ω, T Realization.Ω⟫ := by
  have h := spineExpect_form (block00 (quartetSymIncl F)) 1 1
  rw [map_one, one_apply_eq_self, one_mul, mul_one] at h
  change ⟪Realization.Ω, quartetBlock 0 0 F.val Realization.Ω⟫ =
    quartetTau (quartetSymModel.E F) at h
  rw [piA_vac_inner, ← h, he, quartetBlock_lift, _root_.smul_apply, real_inner_smul_right]
  ring

private lemma single_form {I : Type} [DecidableEq I] (i : I) (a d : ℝ) :
    let u := (lp.single 2 i Realization.Ω : Realization.Blocks I TreeH)
    let v := a • u + d • Realization.amplify I Realization.X u
    ⟪v, r₈ • Realization.amplify I Realization.resolvent v⟫ =
      ⟪treeSource a d Realization.Ω,
        (r₈ • Realization.resolvent) (treeSource a d Realization.Ω)⟫ := by
  intro u v
  have hv : v = lp.single 2 i (treeSource a d Realization.Ω) := by
    refine lp.ext <| funext fun j => ?_
    simp only [v, u, lp.coeFn_add, lp.coeFn_smul, Pi.smul_apply, Pi.add_apply,
      Realization.amplify_apply]
    by_cases h : j = i
    · subst j
      rw [lp.single_apply_self, lp.single_apply_self]
      rfl
    · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero, smul_zero,
        smul_zero, add_zero]
  rw [hv, lp.inner_single_left, lp.coeFn_smul, Pi.smul_apply, Realization.amplify_apply,
    lp.single_apply_self, _root_.smul_apply]

/-- The deterministic inverse on the vacuum is exactly the certified tree form. -/
theorem source_tree (a d : ℝ) :
    6 * ⟪src a d, piA Rdet (src a d)⟫ = treeValue Realization.semiweightInv a d := by
  rw [source_eq, src_symm, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
  have h : (sourceOp a d * (Rdet * sourceOp a d)).val =
      quartetLift (treeSource a d * ((r₈ • Realization.resolvent) * treeSource a d)) := by
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, source_lift, Rdet_lift, lift_mul, lift_mul]
  rw [mul_assoc, vacuum_lift _ _ h, mul_apply_eq_comp, mul_apply_eq_comp, ← treeSource_symm]
  symm
  classical
  exact single_form (Realization.VertexTail.nil (o := Realization.emptyLetter
    Realization.semicircle)) a d

theorem source_budget (a d : ℝ) :
    6 * ⟪src a d, piA Rdet (src a d)⟫ ≤ budget semiweight.M a d :=
  (source_tree a d).trans_le (semiweight_tree_budget a d)

/-! ## Keeping a deterministic source in the projection argument -/

private lemma mel_orthogonal (u : AltVec) : vecH (melPart u) ∈ detSubspaceᗮ := by
  have hu : u = u.sum fun w t => t • Row5AmalgFreeProduct.ket w := by
    conv_lhs => rw [← Finsupp.sum_single u]
    simp only [Row5AmalgFreeProduct.ket, Finsupp.smul_single_one]
  rw [hu]
  simp only [Finsupp.sum, map_sum, map_smul]
  apply Submodule.sum_mem
  intro w _
  apply Submodule.smul_mem
  cases w with
  | base | consA => simp [melPart, Row5AmalgFreeProduct.ket]
  | consS f t =>
    simpa [melPart, Row5AmalgFreeProduct.ket] using vecH_consS_mem_detSubspace_orth f t

private lemma det_nonnegative (x : H) : 0 ≤ ⟪x, piA det x⟫ := by
  obtain ⟨t, ht, hc⟩ := inverse_exists.1
  have hn : ‖piA (1 - t • det)‖ ≤ 1 := (norm_piAOp_le _).trans hc
  have hv := (piA (1 - t • det)).le_opNorm x
  have he := (real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left
    (hv.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg x))) (norm_nonneg x))
  rw [map_sub, map_one, piA_smul, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at he
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * ⟪x, piA det x⟫) ht

private lemma det_duality (x : H) (hx : row6P x = x) (y : H) :
    2 * ⟪x, y⟫ ≤ ⟪x, piA det x⟫ + ⟪y, piA Rdet y⟫ := by
  have he : piA det (piA Rdet y) = row6P y := by
    rw [← mul_apply_eq_comp, ← map_mul, Rdet_right, row6P_eq]
  refine dual_estimate _ _ _ _ ((piAOp_adjoint _).trans (congrArg piAOp det_sym))
    (det_nonnegative) ?_ ?_
  · rw [he, ← proj_inner, hx]
  · rw [he, ← proj_inner, row6P_eq, ← mul_apply_eq_comp, ← map_mul, Rdet_fixed, real_inner_comm]

private lemma det_source (x : H) (hx : row6P x = x) (s : H) (hs : s ∈ detSubspace)
    (v : H) (hv : v ∈ detSubspaceᗮ) :
    2 * ⟪x, v⟫ ≤ ⟪x, piA det x⟫ + ⟪s, piA Rdet s⟫ - 2 * ⟪x, s⟫ + ⟪v, piA Rdet v⟫ := by
  have he : ⟪s, piA Rdet v⟫ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left,
      show (piA Rdet).adjoint = piA (symAdj Rdet) from piAOp_adjoint _]
    exact hv _ (piA_maps_detSubspace _ hs)
  have hf : ⟪v, piA Rdet s⟫ = 0 := (real_inner_comm _ _).trans
    (hv _ (piA_maps_detSubspace _ hs))
  have h := det_duality x hx (s + v)
  rw [map_add, inner_add_right, inner_add_left, inner_add_right, inner_add_right, he, hf] at h
  linarith only [h]

/-- A source in the deterministic subspace only changes the first cost.
Its cross terms vanish on words starting with a centered Mellin factor. -/
private lemma combine (f : MelAlg) (g l : BaseFn) (x : H) (a b : ℝ)
    (hr : ∀ i, quartetSymModel.E Rdet i ≤ g i) (hf : ∀ i, melExpect f i ≤ g i)
    (hgl : g * l = 1)
    (ha : ∀ v ∈ detSubspaceᗮ, 2 * ⟪x, v⟫ ≤ a + ⟪v, piA Rdet v⟫)
    (hb : ∀ w, 2 * ⟪x, w⟫ ≤ b + ⟪w, piS f w⟫) :
    ⟪x, piS (melBaseEmbed l) x⟫ ≤ a + b := by
  have h (y : H) : 2 * ⟪x, y⟫ ≤ a + b + ⟪y, piS (melBaseEmbed g) y⟫ := by
    refine dense_vecH.induction_on y (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
    let v := vecH (melPart u)
    let w := vecH (otherPart u)
    have hsum : vecH u = v + w := by simp [v, w, otherPart]
    let r' := Rdet + ιA (g - quartetSymModel.E Rdet)
    let f' := f + melBaseEmbed (g - melExpect f)
    have hr' : quartetSymModel.E r' = g := by
      unfold r'
      rw [EA_add, EA_iota]
      abel
    have hf' : melExpect f' = g := by
      unfold f'
      rw [map_add, melExpect_iota]
      abel
    have he : ⟪v, piA r' v⟫ + ⟪w, piS f' w⟫ = ⟪vecH u, piS (melBaseEmbed g) (vecH u)⟫ := by
      change ⟪v, piAOp r' v⟫ + ⟪w, piSOp f' w⟫ = ⟪vecH u, piSOp _ (vecH u)⟫
      unfold v w
      rw [piAOp_vecH, piSOp_vecH, piSOp_vecH, inner_vecH, inner_vecH, inner_vecH]
      exact head_pair r' f' g hr' hf' u
    rw [← he, hsum, inner_add_right]
    unfold r' f'
    rw [piA_add, piA_baseEmbed_eq_piS, map_add,
      map_sub, map_sub, map_sub, map_sub, _root_.add_apply, _root_.add_apply,
      _root_.sub_apply, _root_.sub_apply, inner_add_right, inner_add_right, inner_sub_right,
      inner_sub_right]
    linarith only [ha v (mel_orthogonal u), hb w, base_mono _ _ hr v, base_mono _ _ hf w]
  have ht := h (piS (melBaseEmbed l) x)
  rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, hgl, map_one, map_one, one_apply_eq_self,
    real_inner_comm _ x] at ht
  rw [real_inner_comm]
  linarith only [ht]

/-! ## A scalar test along the two-color axis -/

/-- The reciprocal is taken after compression to the axis. -/
def beta : ℝ := 3 * b₈ / 4

def axisMean : BaseFn := quartetSymModel.E Rdet

def CauchyTest : Prop :=
  ∃ g : BaseFn, ∀ i, axisMean i ≤ g i ∧ 0 < g i ∧
    2 * beta < 1 / g i + shift i ∧
    semicircleCauchy beta (1 / g i + shift i) ≤ g i

private def signedPrec (l : BaseFn) : MelAlg :=
  melBaseEmbed (l + shift) - row5ScaleY b₈ • melPhi10

private lemma signed_value (l : BaseFn) (p : MellinDom) :
    signedPrec l p = l p.1 + shift p.1 - beta * ((p.2.1.val + p.2.2.val) / 2) := by
  change l p.1 + shift p.1 - row5ScaleY b₈ * (1 / 4 * (p.2.1.val + p.2.2.val)) = _
  unfold beta row5ScaleY
  ring

private lemma signed_mean (l : BaseFn) (f : MelAlg) (hf : signedPrec l * f = 1)
    (i : Base) : melExpect f i = semicircleCauchy beta (l i + shift i) := by
  change melExpectFun f i = _
  unfold melExpectFun semicircleCauchy
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hu
  congr 1
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hv
  have he : signedPrec l (i, (clamp2 u, clamp2 v)) * f (i, (clamp2 u, clamp2 v)) = 1 :=
    DFunLike.congr_fun hf _
  rw [signed_value] at he
  simp only [clamp2_val_of_mem hu, clamp2_val_of_mem hv] at he
  rw [← inv_eq_of_mul_eq_one_right he]

private lemma signed_inverse (h : CauchyTest) :
    ∃ (g l : BaseFn) (f : MelAlg), (∀ i, axisMean i ≤ g i) ∧ g * l = 1 ∧
      (∀ p, 0 ≤ signedPrec l p) ∧ signedPrec l * f = 1 ∧ ∀ i, melExpect f i ≤ g i := by
  obtain ⟨g, hg⟩ := h
  let l : BaseFn := ⟨fun i => 1 / g i, continuous_const.div g.continuous fun i =>
    (hg i).2.1.ne'⟩
  have hp (p : MellinDom) : 0 < signedPrec l p := by
    rw [signed_value]
    have h₁ := p.2.1.property.2
    have h₂ := p.2.2.property.2
    have hle : (p.2.1.val + p.2.2.val) / 2 ≤ 2 := by linarith
    have hb : 0 ≤ beta := by norm_num [beta, Degree8.b']
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_left hle hb).trans_lt
      ((mul_comm _ _).trans_lt (hg p.1).2.2.1))
  let f : MelAlg := ⟨fun p => (signedPrec l p)⁻¹,
    (signedPrec l).continuous.inv₀ fun p => (hp p).ne'⟩
  have hf : signedPrec l * f = 1 := by
    ext p
    exact mul_inv_cancel₀ (hp p).ne'
  refine ⟨g, l, f, fun i => (hg i).1, ?_, fun p => (hp p).le, hf, fun i =>
    (signed_mean l f hf i).trans_le (hg i).2.2.2⟩
  ext i
  change g i * (1 / g i) = 1
  rw [one_div, mul_inv_cancel₀ (hg i).2.1.ne']

private lemma pencil_form (l : BaseFn) (x : H) (hx : row6P x = x) :
    ⟪x, piA det x⟫ + ⟪x, piS (signedPrec l) x⟫ =
      ⟪x, piS (melBaseEmbed l) x⟫ + ⟪x, reprOp (pencil b₈ semiweight) x⟫ := by
  have he (T : H →L[ℝ] H) : ⟪x, (row6P * T * row6P) x⟫ = ⟪x, T x⟫ := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← proj_inner, hx]
  rw [det, map_mul, map_mul, piA_baseEmbed_eq_piS, ← row6P_eq, he,
    pencil_eq_compression, he]
  simp only [signedPrec, basePrecision, symbol, map_add, map_sub, _root_.add_apply,
    _root_.sub_apply, inner_add_right, inner_sub_right]
  ring

theorem tree_comparison (h : CauchyTest) (x : H) (hx : row6P x = x) (a d : ℝ) :
    value b₈ semiweight x a d ≤ treeValue Realization.semiweightInv a d := by
  obtain ⟨g, l, f, hg, hgl, hp, hf, hfg⟩ := signed_inverse h
  have hb (y : H) : 2 * ⟪x, y⟫ ≤ ⟪x, piS (signedPrec l) x⟫ + ⟪y, piS f y⟫ := by
    have he : piS (signedPrec l) (piS f y) = y := by
      rw [← mul_apply_eq_comp, ← map_mul, hf, map_one, one_apply_eq_self]
    exact dual_estimate _ _ _ _ (piSOp_adjoint _) (piS_nonneg _ hp)
      (by rw [he]) (by rw [he, real_inner_comm])
  have hs : src a d ∈ detSubspace := by rw [source_eq]; exact piA_vac_mem_detSubspace _
  have hv := combine f g l x _ _ hg hfg hgl (det_source x hx _ hs) hb
  rw [← source_tree, value, real_inner_comm x (src a d)]
  linarith only [hv, pencil_form l x hx]

theorem source_of_cauchy (h : CauchyTest) : SourceBound b₈ semiweight :=
  fun x hx a d => (tree_comparison h x hx a d).trans (semiweight_tree_budget a d)

include ho in
theorem moment_of_cauchy (h : CauchyTest) : MomentBound b₈ semiweight :=
  moment_of_source ho (source_of_cauchy h)

include ho in
theorem rows7To12_of_cauchy (h : CauchyTest) : Bounds :=
  bounds_of_source (source_of_cauchy h) ho

include ho in
theorem tree_trials_of_cauchy (h : CauchyTest) (L : OpenCombo)
    (hl : Trial b₈ semiweight L) (a d : ℝ) :
    gain b₈ semiweight L a d ≤ treeValue Realization.semiweightInv a d := by
  obtain ⟨x, hx, ht⟩ := trialLaw_of_openWord ho _ _
    (by norm_num [semiweight, Degree8.z']) L hl
  exact (ht a d).trans (tree_comparison h x hx a d)

theorem frozen_types : Bounds =
    (paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) ∧
     paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
     paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) ∧
     paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) ∧
     paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) ∧
     paleyCliqueConst < ((5 / 8 : ℝ) : EReal)) := rfl

/-! ## A test on finitely supported functions on the tree -/

def LineTest (g : BaseFn) : Prop :=
  ∀ (u : BaseFn) (v : FreeFourInv →₀ ℝ), 2 * ⟪lineSource u, embed v⟫ ≤
    degree8TreeQuad v + 6 * quartetTau (u * g * u)

theorem axis_form (u : BaseFn) :
    ⟪lineSource u, (r₈ • Realization.resolvent) (lineSource u)⟫ =
      6 * quartetTau (u * axisMean * u) := by
  have h := spineExpect_form (block00 (quartetSymIncl Rdet)) u u
  change ⟪lineSource u, quartetBlock 0 0 Rdet.val (lineSource u)⟫ =
    quartetTau (u * axisMean * u) at h
  rw [← h, Rdet_lift, quartetBlock_lift]
  simp only [_root_.smul_apply, real_inner_smul_right]
  ring

private lemma line_solve (x : TreeH) :
    quartetPairAvg basePrecision ((r₈ • Realization.resolvent) x) = x := by
  rw [_root_.smul_apply, map_smul, ← _root_.smul_apply, avg_precision,
    Realization.precision_resolvent]

theorem axis_le_iff (g : BaseFn) : (∀ i, axisMean i ≤ g i) ↔ LineTest g := by
  constructor
  · intro h u v
    have hg : 0 ≤ quartetTau (u * (g - axisMean) * u) := by
      apply quartetTau_pos
      intro i
      change 0 ≤ u i * (g i - axisMean i) * u i
      rw [mul_right_comm]
      exact mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr (h i))
    rw [mul_sub, sub_mul, map_sub] at hg
    let y := (r₈ • Realization.resolvent) (lineSource u)
    have he : quartetPairAvg basePrecision y = lineSource u := line_solve _
    have hp := Realization.precision_pos (embed v - y)
    rw [← avg_precision, _root_.smul_apply, real_inner_smul_right] at hp
    have hq := nonneg_of_mul_nonneg_right hp degree8_r_pos
    rw [map_sub, he, inner_sub_right, inner_sub_left, inner_sub_left, pair_form,
      ← avg_symm _ y, he, real_inner_comm (lineSource u) (embed v),
      real_inner_comm (lineSource u) y] at hq
    linarith only [hq, hg, show ⟪lineSource u, y⟫ = _ from axis_form u]
  · intro hs
    suffices h : ∀ i, 0 ≤ (g - axisMean) i from fun i => sub_nonneg.mp (h i)
    apply quartetTau_detect
    intro u
    have h (x : TreeH) : 2 * ⟪lineSource u, x⟫ ≤
        ⟪x, quartetPairAvg basePrecision x⟫ + 6 * quartetTau (u * g * u) := by
      refine embed_dense.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_
      rw [pair_form]
      exact hs u v
    have hh := h ((r₈ • Realization.resolvent) (lineSource u))
    rw [line_solve, real_inner_comm (lineSource u), axis_form] at hh
    rw [mul_sub, sub_mul, map_sub]
    linarith only [hh]

/-! ## The inverse on the axis

We price the axis by a polynomial of degree eight. In the Mellin resolvent, adding the
self-energy back cancels degrees three through eight. The remaining argument is quadratic.
-/

def argument : ℕ → ℚ
  | 0 => 15755 / 10000
  | 1 => -1257 / 10000
  | 2 => -3899 / 10000
  | _ => 0

def price (k : ℕ) : ℚ := (argument k - Degree8.d k) / 6

def lag (k : ℕ) : ℚ := if k = 0 then price 0 else price k / 2

namespace Window

open Paley.Tree.Degree8.OuterFiber
open Matrix Finset
open scoped Matrix.Norms.Elementwise
open Paley.Higher.Row13Tree (chunks checkRow posDef_of_sparseCongruence)
open Cholesky (Table every total scaled)

/- Use the windows of OuterFiberGramCert. Subtract a convolution on the first two
sites and decouple the two unused source coordinates. The matrix on the 30 delayed
coordinates is a storage form. Its translates telescope. The packed triangular
matrix checks positivity by a congruence, with the same scales as the tree proof. -/
private def storage : ℕ := chunks [
  0x7db4d7057ffeb39a7ffc03917ffb896f7feb18ee7fee9bef76eddbcd7db4d70580b0e87684a68dfe,
  0x7fff60bb80005a8380000000800000007ffeb39a7ffc03917ffb896f7feb18ee7fee9bef76eddbcd,
  0x800000008000000080000000800000008000000080000000800000007fffffc18000000080000000,
  0x78b11403800000008000000080000000800000007fffff037ffd7cbd78b1140381d90def80b0e876,
  0x7ffffae880009eb28000000080000000800000008000000080000000800000007fffff037ffd7cbd,
  0x8000000080000000800000008000000080000000800000007fffffc17fff609b8000000080000000,
  0x78b114087ffbf1c67ffb5af97feb188b7fee9b6376ed8f8d7d0497bac4467d1e78b114037db4d705,
  0x7fffff037ffd7cbc8000000080000000800000008000000080000000800000007fffff037ffd7cbd,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x7ffd7cbd7ffb23637fea87707fee9a2f76ed8db77d03fc25c27ae9bc7d0497ba7ffd7cbd76eddbcd,
  0x7fffffe17fffa8938000000080000000800000008000000080000000800000007fffffe17fffa893,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x7fffff037fea44ce7fedec3b76ed8c0a7d03fa33c27aea727d03fc2576ed8f8d7fffff037fee9bef,
  0x800000007fffffe1800000008000000080000000800000008000000080000000800000007fffffe1,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x800000007fecc25c76ea82427d03f376c27adb327d03fa3376ed8db77fee9b63800000007feb18ee,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x8000000076e97a5f7d0142c4c27acdb77d03f37676ed8c0a7fee9a2f7feb188b800000007ffb896f,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x800000007c84afa8c1359acf7d0142c476ea82427fedec3b7fea87707ffb5af9800000007ffc0391,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000c105e0527c84afa876e97a5f7fecc25c7fea44ce7ffb23637ffbf1c6800000007ffeb39a,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0xc4467d1e800000008000000080000000800000007fffff037ffd7cbd78b1140878b114037db4d705,
  0x7fffff037ffd7cbc80000000800000007ffbf1c67ffb5af97feb188b7fee9b6376ed8f8d7d0497ba,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x7d0497ba800000008000000080000000800000007fffffe17fffa8937ffd7cbd7ffd7cbd76eddbcd,
  0x7fffffe17fffa89380000000800000007ffb23637fea87707fee9a2f76ed8db77d03fc25c27ae9bc,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x76ed8f8d80000000800000008000000080000000800000007fffffe17fffff037fffff037fee9bef,
  0x800000007fffffe180000000800000007fea44ce7fedec3b76ed8c0a7d03fa33c27aea727d03fc25,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x7fee9b6380000000800000008000000080000000800000008000000080000000800000007feb18ee,
  0x800000008000000080000000800000007fecc25c76ea82427d03f376c27adb327d03fa3376ed8db7,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x7feb188b80000000800000008000000080000000800000008000000080000000800000007ffb896f,
  0x8000000080000000800000008000000076e97a5f7d0142c4c27acdb77d03f37676ed8c0a7fee9a2f,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x7ffb5af980000000800000008000000080000000800000008000000080000000800000007ffc0391,
  0x800000008000000080000000800000007c84afa8c1359acf7d0142c476ea82427fedec3b7fea8770,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x7ffbf1c680000000800000008000000080000000800000008000000080000000800000007ffeb39a,
  0x80000000800000008000000080000000c105e0527c84afa876e97a5f7fecc25c7fea44ce7ffb2363,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x800000008000000080000000b4f2baa9800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x8000000080000000b4f2baa980000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x7ffd7cbc800000008000000080000000800000007fffffe17fffa8937ffd7cbc80009eb280005a83,
  0x7fffff9d800c1f9e8000000080000000800000008000000080000000800000007fffffe17fffa893,
  0x8000000080000000800000007fffffc180000000800000007fff609b800005058000000080000000,
  0x7fffff0380000000800000008000000080000000800000007fffffe17fffff037ffffae87fff60bb,
  0x800c1a397fffff9d800000008000000080000000800000008000000080000000800000007fffffe1,
  0x80000000800000007fffffc17fff609b80000000800000007ffffaa97fffff7d8000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x800000008000000080000000800000008000000080000000800000008000000080000000b4f16b1e,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x8000000080000000800000008000000080000000800000008000000080000000b4f16b1e80000000,
  0x80000000800000008000000080000000800000008000000080000000800000007fff609b7fffffc1,
  0x7fffff7d800005058000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000007fff609b8000050580000000800000007fffff98800acfda8000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000007fffffc180000000,
  0x7ffffaa97fff609b8000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000007ffffaa67fffffd98000000080000000800abe7e7fffff988000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x8000000080000000800000008000000080000000b4f01b9380000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000b4f01b938000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x7fff609b7fffffc18000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000007fffff2f8009741480000000800000007fffffd9800005058000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x7fffffc1800000008000000080000000800000008000000080000000800000008000000080000000,
  0x800000008000000080096eef7fffff2f80000000800000007ffffaa67fff609b8000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000b4eecc078000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0x80000000800000008000000080000000800000008000000080000000800000008000000080000000,
  0xb4eecc07800000008000000080000000800000008000000080000000800000008000000080000000]

private def triangle0 : ℕ := chunks [
  0xffcf80002ffcd1ffdb400008004f0003e00003ff9f7ffe1000020001c00007f67affab9ff9f406e6,
  0x37c002180000ffe55ffeac000080030fffc5fbcabfe1f7ffd2fffa600003ff9e7ff5500001ffe3b,
  0x711ff9d3ff7f7ff1102941fff7bffee80000ffe91ffd6400007ffc4fff8a0000bff357ff5d000020,
  0x50000e00014000c80023000320002c00098000b00122002b40048800030003a0000c01e6803fb00,
  0xf81bbf02a6e050c441ef8699b0c122130dc1d858369b266821cc8425b08053100256001ac3d3f800,
  0x40009800a1000fe0044c006f7ff24fff4e0166bfa5f800010000201b6402b88053b038460565c0a4,
  0x40000800010000200004000080001000020000400007fe86ff7a1fed73fb587fc48ff5cdff60,
  0xffb200003fff97ffff00001fff4c000080000ffffa0001c006a80029016860000400008000100002,
  0xfdcfffc60000400017ffef002e20015bfff87fff100001fff13ffe680000fffa5fff6c00007ff8ef,
  0xe27ff30fffddfffb400007ffc2fff8e00003ffe77ffd100001ffe33ffe780000fffd9fffbc00007f,
  0x2c00048000b0005e000bc001780023000420008c008d801150022a0017400298005700cd60129c01,
  0xa0010c0023800410057e00abc01487fed2fff55fff240716808c300c95ff03400058000b00016000,
  0xe0207a83fc398041eda311fe0540000800010003200064000c800170003200064003c8007d000f,
  0x1000020000400007fffd00002000040c908136f0d55dfc774771e7b9c108c5a00f1401b080a63,
  0xc7f7fd4b0002a1f4bc09f77ffeeff14dffbf3fd85813710000200004000080001000020000400008,
  0x3f93881fe300df5f55141423827d10006225d3c42457fff50d2161684bffc392a630d9020005bf,
  0xba008440000801910111600003fff28076f00021ffd3407dd80002ff4aa03cb400027f2d70548600,
  0x9000ba01f0c002e801390108a004d400ea815b30034201cb40b5e8062500dd20dd7bfc2181e19000,
  0x7fec8ffdfdffd1bffa77fc16ffd49ffc3bffeb8000affff5ff9e4000a801470002a000e400d68003,
  0x88000d0003a00064000080000fffd5fffbbfff87ffa2fff79ffefbffd17ffbefff7dff93bff58,
  0x40000800010000200004000080004ffff60004bfff480014ffffe000040000800010000600004,
  0x901ffef3d0387f0caffee6269040aa981e3700002000040000800010000200004000080001000020,
  0x91008de00263ffcb8159702aae002c4085980ea0fff7a1b82c2f2e7f644fb2f9fc7fbff5d9571910,
  0x3800010004a000c40000800090018e0000c000e8007700001ffe4400bb80000fff86002ec00007fe,
  0xc000980007000420032c00108001d0012a0006c0063801ff0015a001240072800010075e0001c001,
  0xff6ebff207fe60fedb9ff263fee17ffd4ffff5ffff3fe2f800030000e0000c00038001f0000e0001,
  0x9fff94002a8000100001fff33ffeb7ffd8ffe55ffd73ffb27ff2cffebdffd9bfe0a7fcdeffa45,
  0x1000020000400008000b0003e00074002280013000520004400007fffcffff9fffe3fffc800090,
  0x437fff8ff3fdffca400008124f00a520000400008000100002000040000800010000200004000080,
  0xdc01037fe56ffafa01214023d800190121e01fcbfffc8126501fb1ffb24048680354fffb20a76408,
  0x60000400038005d00001ffff4003780002fffaa002ec00007ffcb001da00003ffa28020900001ffc,
  0xc60001c0012800930004a0006c008d80019001ce0073400678002d0052dffe1c0232800030003,
  0x90900e02019e4123380da5011de0028c00138000f01d060000c0008800030000e00074000380007,
  0xffc80050ffd52000040000800d10014a0027c01ab8028f004e600d2c01428026501f420321405b88,
  0x400008000100001fff73ffc67ff98ffdddfff5bffac7ffc90000a0005400098002500049fff9bf,
  0x3203f93fffc7fa06ffde200004098280001000020000400008000100002000040000800010000200,
  0xffe7600823ff2b7fd8300912011e4000c8091100fddfffe4093b80fc2ffd920244c01a17ffd9054,
  0x8002700002000cc0041800010003e0022c000080025001b200003ffeb800f300001ffd8c01078000,
  0x3800630000e00094004880025000320046c000b800e50039600334001380292fff060116c0007,
  0x2dc40486806ff00cf20919c06d1808ed001560007c000480e7f00006000440001800070003a0001c,
  0xfcdfffdc00527feab00002000040068800a50013e00d5c0147802730069a00a14013280fa1019060,
  0x10000200004000080000fffa9ffe0bffbb7fee6fff29ffd93ffdb800030002a0004400108001cff,
  0xd7fe250004e0003bfeee7fff6ffffe6fbe4000080001000020000400008000100002000040000800,
  0x4000080001000020000c0000800010001200024006f8000b00015ffeb4001480022fe335fffcbfff,
  0xc000080001000020000400008000100002000040000800010000200004000080001000020000,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002,
  0xffeffffdffffc00008000100001ffff3ffff80001000020000400007ffff00002000040000800010,
  0x80001000020000400008000100002000040000800010000200004000080001000020000400007f,
  0x4000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0xdfff7c151180fbd00002004f400508000302196015f4000080001000020000400008000100002000,
  0x45a00003ff0f8060500001ff8440248800deff3ca0178402e98000902b4204c23ffff80fad01af,
  0xfd00fc5ffb9c023c8000f0009a00004001c8013700001ffff4008880002fffca008f400007ff33,
  0x178000300012000fc00048000f002360003c0017801310005e00114018c8003d0021e00d2400748,
  0xa400108001f0018600274004780071000b20014400e1800ad000de0002c0003800030016a0000c0,
  0x60000c00028000500019ffffc00017ffa0fffd60000400008000b00012000240015800210003e00,
  0x100002000040000800010000200004000080001000020001c00018001efffe200133fff180015000,
  0x812f0ffffe03eec06b77ffdf054d203c04000080157000be0000c08d580001000020000400008000,
  0x288026500001ffcd4011680000ffc9a0182c00007fe110092200373fcf5805e500b9e000240adb,
  0xec008680345001ce003d403ee7fee1008d600074002d80001000e2005a4000080025002660000c,
  0xff9fffec0058800030005e0000c00048003f000120003c008d8000d0005e004c40016800430062e0,
  0x90005600084000f8002b000420007c00628009d0011e001dc002c8005100386002a4003680014ff,
  0x87fff6ffff1fffec000080003000020000c000180001000020003bfff780001000020002c0004800,
  0x400008000100002000040000800010000200004000080001000020000400007fffeffff1fffdbfff,
  0x4000080001007b60000400007fe850000200003dfd07ffc8fffd9fdecbff537ff7b374ea0000,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002,
  0x100002000040000800010000200004000080001000020000400008000100002000040000800010,
  0x800010000200004000080001000020000400008000100002000040000800010000200004000080,
  0x4000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002000,
  0x305fffec02e18053b0000200004000080001000020000400008000100002000040000800010000,
  0xffc90015200003ffe380090fff99ffd14007f801130000a00a64012b7ffff0070e00e33ffea803b7,
  0xfef800eb0000600024000080005000420000400008002100001fffe4001f80000fffda0011400007,
  0xc0004800030000600084000180009000520002400048005900012000cc003b8002d0002e0036bf,
  0xbe0099c00f6801c3002ca00454007f80597004320057c000d8000700006008ec0000800070000200,
  0x50000e00023fffe80000fffe1fff2c000080001000420006c000c80083000ca00184004180063000,
  0x8000100002000040000800010000200003ffff7fff2ffff5fff6400087ffe0ffffe0000400028000,
  0x15480244ffffe0102c01787ffd5007a2004ebfffd807c7000020000400008000100002000040000,
  0x400108004d00001fffc4002380000fffb2002ac00007ffc700121fff33ffa380115001f600014,
  0xb20001c0018800750005a0004c006b7ffdd001ce0002400078000100036000cc0000800110005e0,
  0x1f0000600004011c800010000e00004000180009000060000c00108000300012000a400048000900,
  0xd800190010a00194003080083000c60017c0133801ed003860059c0089800ff00b2e0085c00af800,
  0xbffea7fff0fffd1fffd4000080003000060001c00027fffcffffe0006bffe6800010000200084000,
  0x400008000100002000040000800010000200004000080001000020000400007fffafffd9fffa,
  0x20000400008000100002000040000803690000200003ff578000100001f1c0bffe77ffef3771e,
  0x100002000040000800010000200004000080001000020000400008000100002000040000800010,
  0x800010000200004000080001000020000400008000100002000040000800010000200004000080,
  0x4000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002000,
  0x2000040000800010000200004000080001000020000400008000100002000040000800010000,
  0x35f006fa00004013d80252ffff20192c02a38000100002000040000800010000200004000080001,
  0x7fffd000b200003fff08005700001ffedc007780000fff66002dc000f7ff0d001de003fc00018,
  0x1f400058002d0010a0009c00138013afffaa002ec00018000d000020002400188000100002000ac0,
  0xa0000c0000800450000200024000080003000160000c00018002d00006000240018800090001600,
  0x5000060004400068000d000220003400068004b0007a000dc00168002300042002b400218002b000,
  0x7fffb00035fffdc000480001000020000c000180004ffffe00003ffef7fff9000020000400028000,
  0x8000100002000040000800010000200004000080001000020000400008000100006000040005,
  0xff14007980000fff66002dc000e7ff0f00202003b40001803e7005c200004015680218ffff2020dc,
  0xfa6002d400048001100002000740021800010001e000dc000080021000ce00003fff18005700001f,
  0x3000160000c00018002d000060002400188000900016001ec00048002b0010600094001280138ff,
  0x68004b0007a000dc0017800230003e002b400208002b00011ffffbffff8004500002000240000800,
  0x4000080001000020000400027fffb0000200004000280005000060004400068000d0002200034000,
  0x4000080001000020000400008000100001ffffbfffe7fffaffffdffffbffff80001000020000,
  0x200004000099c3efffcdfffabb0517ffc0fff960739c000080001000020000400008000100002,
  0x100002000040000800010000200004000080001000020000400008000100002000040000800010,
  0x800010000200004000080001000020000400008000100002000040000800010000200004000080,
  0x4000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002000,
  0x2000040000800010000200004000080001000020000400008000100002000040000800010000,
  0xbd00002002a4022180001000020000400008000100002000040000800010000200004000080001,
  0xfff8001100001fffec000880000fffe6000ac00007fff300045fffebffe9800370019200004004d8,
  0xc00058001d000160001c001b7fff9000660000400018000100006000240000800010001200003f,
  0x60000400308000100006000040000800030000200004000480001000060002c0001800030002e00,
  0x50002e0004400088001700022000440034800550009a000f400178002d001e60016c001e80005000,
  0x80008ffff60000c000080001000020000c00018000100001fffdbfffb80001000020001c00028000,
  0x80001000020000400008000100002000040000800010000200004000080000ffffe0000bfffd,
  0x4400007fff90005600003fff980022ffff5fff54006580035000020033c004080001008a200004,
  0xa000dbfffc8003100006000140000800090001e0000400038000d0000200034000a80000ffffa0,
  0x300002000040001800010000200024000080003000160000c000180017000060002c000d8000b00,
  0xb8001100022001a400298004d0007a000bc0015800f3000b6000ec00038000100002001840000800,
  0x4000080001000020000400008000100009fffe40000800010000e000140002800170002200044000,
  0x400008000100002000040000800010000200003ffff7fffcffff9fffe3ffff7fffcffffe0000,
  0x200004000080001000020000400008000113bddfffdbfffc9a1bb000020000400008000100002,
  0x100002000040000800010000200004000080001000020000400008000100002000040000800010,
  0x800010000200004000080001000020000400008000100002000040000800010000200004000080,
  0x4000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002000,
  0x2000040000800010000200004000080001000020000400008000100002000040000800010000,
  0xfff30004200013ffeb8002b000d20000400488044500002000040000800010000200004000080001,
  0x1800010000600024000080001000120000400008001100001fffec000780000fffea000a400007,
  0x400048000100006000240001800030002a0000c0004800170000e0001c001b7fff900042000040,
  0x2200034000580009000620004c000680003000020000400098000100006000040000800030000200,
  0x100001fffd3ffff80001000020000c0000800010000a000140002800050000a00014000a80011000,
  0x8000100002000040000800010000200013ffff8000affffa0000c000080001000020000400018000,
  0x1080004fffb2001ac0014800010089a00004000080001000020000400008000100002000040000,
  0x400048000f00002000140006800010001a0005400007fffb0001e00003fffc8002b00001fffcc,
  0x1200004000180009000060000c000a80003000120005c00038000700069fffe40010800030000a0,
  0xd00016000240018800130001a0000c0000800010002600004000180001000020000c00008000100,
  0x80002ffffe0000400008000300002000040002800050000a000140002800050002a000440008800,
  0x40000800010000200004000080000ffffe0000400008000100002000040000800010000200004000,
  0x4000080001000060000c21288000100002000040000800010000200004000080001000020000,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002,
  0x1000020000400008000100002000040000800010000200004000080003000020000c0000800010,
  0x180003000060001c000180003000020000400008000300002000040000800010000200004000080,
  0x4000080001000020000400008000100002000040000800010000200004000080003000060000c00,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002000,
  0xffffa0002400007fff70001a0102c000080001000020000400008000100002000040000800010000,
  0x10000200004000180001000020000c0000800010000a00003ffff8000500001ffff4000580000,
  0x800030000200004000180001000020001c0000800030000e0000c00018000cffffe0002c00008,
  0x3c00068000b00012000c400098000d0000200004000080013000020000400008000100002000040,
  0x200003ffff7ffff000020000400018000100002000140002800050000a000140002800150002200,
  0x10000200004000080001000020000400007ffff00005ffffc0000800010000200004000080001000,
  0x8000b00001ffff400047fffefffee0102c0000800010000200004000080001000020000400008000,
  0x5800010000200004000180005000020000c000180001000060001400007ffff0000a00003ffff,
  0x400008000100006000040000800030000200004000380001000060001c00018000300019ffffc,
  0x2a0004400078000d00016000240018800130001a0000c0000800010002600004000080001000020,
  0x10000200004000080000ffffe0000400008000300002000040002800050000a0001400028000500,
  0x8000100002000040000800010000200004000080000ffffe0000400008000100002000040000800,
  0x3fe94800150fad204f63fff77f8b6ffda9feee409db8000100002000040000800010000200004000,
  0xfc0fbfa207f6d4fbad60a65c148f800311376221fd3fffa86b8d0b821ffe04970186cd70002dfe42,
  0xffb5fff7bffdd7ffa8fff75ffda3ffaa7ff68ffd35ff9abff4d7fcceff949ff37bfc147f7eaff169,
  0x7610001e0004c02fe7fefcffe3604dabffab7ff7100245fd3e3fc6b82c1efd73dfc5fbf8907ffdef,
  0x7fffcffff9fffe3fffb7fff6fffea00074000c8000100002004c4000180003002a1fffc3fffa80,
  0x4000080001000020000400008000100002000040000800010000dffff400097ffe900021fffec00,
  0x9f6323f8e77febb2ada22115bffde7a08afe0e5ffdcc4d16815630457e0000400008000100002000,
  0xfffc1ffbfbff797ff10fff4dffecbffe77fadd02b4a0558c0058810d501d61ffef436f985e14fec8,
  0xffa4fff89feec3ffff7fffeffffdfffe3fffb7fff8ffff1fffdbfffc7ffd8fffa1fff63ffef7ffd6,
  0xfed7ff4affec5ffdabffa07ff66ffed9ff363fe767fd30ffc79ff913ff337f79aff7edff574002c7,
  0x1140009800290002200003fffe7fffcffff1fffe4000380002fffca00154000080000fffa5fff63f,
  0x20000400008000100002000040000800010000200004000080001000020000400058001f0003e00,
  0x901041fffe4094380feeffd920248c01aa7ffd9053c20422bfffc7f9feffe460000409268052d000,
  0x7fffcffffdffff3ffeb7ffdcfffb1ffff400017fffcffe15ffd6bffb680051009320123c000c8094,
  0x33d824b901a3a0225c01607ff24ffeb20373bffff80000ffffdffffc00007fffeffff5ffff3fffd,
  0xfaac000080001001c20029c00508036f00526009d401d480289004d20404c064480b770141a01c04,
  0x200003ffea7ff82ffeedffb9bffca7ff64fff6e0000c000980011000420006bfff27fff500149f,
  0xf8ff415ffb8400008130700002000040000800010000200004000080001000020000400008000100,
  0x67ff710008e012740245800190129a0206bfffc8129901fadffb24049480340fffb20a88407f17ff,
  0xbffff7fffeffffdfffebfffd7fffaffff9ffff3fffe7ffd6fffb1fff5bfffd7fffcffff5ffc2bffa,
  0x9ac080a80c89016ee0283403818067d049760347c044b802c4ffe51ffd6c06e67fffeffffdffff,
  0x260008c00127ffe4fffee00143ff548000100002003840053800a1006de00a4c013a803a900512,
  0x10000200004000080001000020000400007ffdcfff1dffe63ff777ffd6ffeadfff240002800150,
  0x117f19afffe5fffebff12800270001dff773fffb7ffff37df2000040000800010000200004000080,
  0x400008000100002000040000800010000200003ffff80009000120037c00058000afff5a000a400,
  0x200004000080000ffffe000040000800010000200004000080001000020000400008000100002000,
  0x2000040000800010000200004000080000ffffdffffbffff800010000200003fffe7ffff0000,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001,
  0x2c280001000020000400008000100002000040000800010000200004000080001000020000400008,
  0xd04030880603000120590c09c37ffff020120372bffef82aa701f9e00004009e800a3000060433c0,
  0xe9fffdbfff57ffeafffd5fff3bffe57ffcefff19ffe3bffc77feeaffdd1ffbfbfee07fe66ffd59fe,
  0xb0014e0026c01ab8005b000aa009ebffa67ff8d00ca5ff473fef87feceffff9ffff3fffe7fff6fff,
  0x80000ffff9ffffc00077ffef0000200004001c8000b000160019c00148002700286000ac0015801d,
  0x800010000200004000080000ffffdfffe3fffb7fff0fffedfffe3fffd8000100002000040000,
  0x400008000100002000040000800010000200004]

private def triangle30 : ℕ := chunks [
  0xfd9a8061500bfe000240b2b8136cffffe0405c06db7ffdf055d603c34000080159000b20000c08d9,
  0xffd3fffb7ffeafffd1fffabffe77ffc8fff9dffe33ffc37ff8effdd1ffb83ff7e7fdc0ffca9ffacb,
  0x3b6002a4004d80359000b60015c013e7ff4cfff1a0195bfe8f7fdf2ffd99ffff3fffd7fffcfffedf,
  0x500019fffec00007ffa0fffd600004000080039000160002c0033800290004e0050c00168002b00,
  0x800010000200004000080001000020001c00018001efffe200133fff180015000060000c0002800,
  0x4000080000f7f41fff23fff67f7b2ffd4dffdecdd3a8000100002000040000800010000200004000,
  0x400008000100002000040000800010000200004000080001000020000401ed8000100001ffa1,
  0x20000400008000100002000040000800010000200004000080001000020000400008000100002,
  0x100002000040000800010000200004000080001000020000400008000100002000040000800010,
  0x800010000200004000080001000020000400008000100002000040000800010000200004000080,
  0xec02e18053d000020000400008000100002000040000800010000200004000080001000020000400,
  0x5fffcbffdd7ffd4fffadfff2c0082801190000a00aac01327ffff0072200e53ffea803c100309fff,
  0x2000040000800010000200003ffff7fffeffffdffff3ffff7fffcfffe9fffdbfffa7fff0fffe,
  0x610014200194003080289003de0070c00da80115001fe016b400f88014500191ffed3ffe480203,
  0xffa80001000060000c000280004ffff9ffffc000d7ffcd000020000400128001b000320022c00338,
  0x400008000100002000040000800010000200004000080000ffff5fffb3fff57ffd4fffe1fffa3f,
  0x8a0046c008080005005760094bffff80415005f1fff5401ed8013affff601f240000800010000200,
  0x100001ffffbffff7fffeffff9ffff3fffe7fff4fffe5fffd3fff87ffeefffe1ffeebffe67ffd8fff,
  0x801ef0038a006dc008a8010100b5e007c400a2800cafff6dfff24010180001000020000400008000,
  0x47fffaffffdfffc3ffe5800010000200094000d80019001160019c0030800a1000ca001840144,
  0x4000080001000020000400007fffefffe5fffebffec80010fffc1ffffc0000800050000a0001c,
  0x200003ff578000100001f1c0bffe77ffef3771e000040000800010000200004000080001000020,
  0x1000020000400008000100002000040000800010000200004000080001000020000400008036900,
  0x8000100002000040000800010000200004000080001000020000400008000100002000040000800,
  0x40000800010000200004000080001000020000400008000100002000040000800010000200004000,
  0x4000080001000020000400008000100002000040000800010000200004000080001000020000,
  0x5120097bfffc8065f00a92000040000800010000200004000080001000020000400008000100002,
  0xff8fffddfffc3fff77ffd6fffb1fff6bffd37ffc4fff95ffd34007b801070000600de401c8800010,
  0x580009001f9ffe3bffd77fffb000020000400007fffeffffdffffbfffe7fffeffff9fffe3fffc7f,
  0x40006800050000a0006c00078000d0007a0003c0007800770007e000e4004f80023000420032c00,
  0x1ffffbffff7fffaffffdffffbffff800010000200004000080001000020000400027fffb00002000,
  0xffff20211c0000800010000200004000080001000020000400008000100002000040000800010000,
  0xffeefffddfff5bffea7ffd8fff4dffefbffe67ff4900212003cc000180401005ea00004015d80222,
  0x7f7ff8efff5dfffe400008000100001ffffbffff7fffeffff9ffff3fffe7fff8ffff1fffe3fff77,
  0x1400028001b0001e00034001e8000f0001e001dc001f800390013e0008c0010800cb00016000240,
  0x15fffec000d7fff700012000040000800030000600013ffff80000fffbdfffe40000800010001a00,
  0x70000200004000080001000020000400008000100002000040000800010000200004000180001000,
  0x800010000200004000080001000020000400008000100002670fbfff37ffeaec145fff03ffe581ce,
  0x8000100002000040000800010000200004000080001000020000400008000100002000040000,
  0x40000800010000200004000080001000020000400008000100002000040000800010000200004,
  0x200004000080001000020000400008000100002000040000800010000200004000080001000020,
  0x1000020000400008000100002000040000800010000200004000080001000020000400008000100,
  0xf7fffcffff9ffff3fffe7fff0fffedfffdbfff6800390019600004004f800bf00002002ac0222800,
  0x3fff67fff3000a6000040000800010000200004000080001000020000400008000100001ffff3fff,
  0x14000c80013000220007c000880011000e2001540026800510005e000b4007b800510006a000c,
  0xfff1ffffbfffe7ffff00002000040000800010000200004000080004ffff2000040000800070000a,
  0x100002000040000800010000200004000080001000020000400008000100001ffffbfffe7fffcf,
  0xfe7fffcffff9fffebfffd7fffcfffe1fffd3fffb7ffed00196000dc0000800d30010a00004022880,
  0xd400187ffeefffe60014c0000800010000200004000080001000020000400007fffeffffdffffbff,
  0xe000140002800190002600044000f8001300022001c4002a8004d000a2000bc0016800f7000a2000,
  0x5fffec00047fffb0000600004000080001000060000c000080000fffedfffdc0000800010000,
  0xa1bb000020000400008000100002000040000800010000200004000080001000020000400007ffff,
  0x8000100002000040000800010000200004000080001000020000400008000113bddfffdbfffc9,
  0x400008000100002000040000800010000200004000080001000020000400008000100002000040,
  0x2000040000800010000200004000080001000020000400008000100002000040000800010000200,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001000,
  0x800010012e0111c00008000100002000040000800010000200004000080001000020000400008000,
  0x80000ffffdffffbffff7fffeffffdffffbfffd7fffaffff5fffc3fffb7fff6fffc6000ac0035,
  0x840005800090006a0002400038002cfffd9fffcc00038000100002000040000800010000200004,
  0x20000bffff80001000020000c0000800010000e0001400028000d0000a00014000e80011000220,
  0x100002000040000800010000200003ffff800010000200004000080001000020000400008000100,
  0xa7fff8fffc6001ac001580001008a200004000080001000020000400008000100002000040000800,
  0x40000800010000200004000080000ffffdffffbffff7fffcffff9ffffbfffd7fff8ffff5fffc3fff,
  0x14000e8001100022000840005800090006a0002400038002cfffd9fffcc000380001000020000,
  0x20000400018000100001fffd3ffff80001000020000c0000800010000e0001400028000d0000a,
  0x1000020000400008000100002000040000800010000200013ffff8000affffa0000c0000800010,
  0x8000100002000040000800010000200004000180003084a2000040000800010000200004000080,
  0x4000080003000020000400008000100002000040000800010000200004000080001000020000400,
  0x2000040000800010000200004000080003000060000c000180003000060001c00018000300002000,
  0x2000040000800010000200004000080001000020000400008000100002000040000800010000,
  0x10000200004000080001000020000400008000100002000040000800010000200004000080001,
  0x80001000020000400008000100001ffffbffff7fffeffff9ffffbffff7fffb0001a0102c00008,
  0x2c000480031000220002c00067fffcffffa00044000080001000020000400008000100002000040,
  0x1ffffc00008000100006000040000800050000a000140003800050000a0005c00088000f0002200,
  0x1000020000400008000100001ffffc00008000100002000040000800010000200004000080001000,
  0x7fffcffffdffffbfffd8040b00002000040000800010000200004000080001000020000400008000,
  0x80001000020000400008000100002000040000800010000200004000080000ffffdffffbffff,
  0x1c0002800050002e0004400088001100016000240018800110001600033fffe7fffd0002200004,
  0x200004000080001000020000400007fffeffffe0000400008000300002000040002800050000a0,
  0x1000020000400008000100002000040000800010000200004000080000ffffe0000bffff8000100,
  0x38002d0004e0006c00128001b001f2003f4007380039000760007402818000100002000040000800,
  0xc12d580e210127e0053c00478005901db60000c0001800030000e00024000380007000160001c001,
  0x40000800d90015a0029c01bb802a90051600dbc0150802810206a033ec05ef8097d00ec201b4,
  0x20183409d58129704fca0249c08a3801b5000660014c004c800f70035a007cc00037f2cf0016e,
  0x450029a003d4020a800010000200004000080001000020000400008000100002000040000800010,
  0x1800030000e0000c000180007000160002c000e80009000160005c001d8003b0016a00084000f80,
  0x9c0020800370006a003b40060800b1001d200324005e801e700176001ec010780141001ce0010c00,
  0x60022c003f8017d0021201183ff8980096faa15ffbd4000080001000220003400068003500052000,
  0x2000040000800010000200004000080001000020000401f2803f90202a0025410ec7f74f013d,
  0x21000160002c000c8000b00076002f4001c800230009a0007c00a78043b0000200004000080001,
  0x7d800d700196008d4006c8008f0041e0050c007380063000060001c0001800030000e0000c00058,
  0x253ea857feed000020000400088000f0001e000ec00178002d00092000f4001d8010f001b6003240,
  0x200004000080001007b200f2c07f68003504391fdc8c04f38008b000fe005f400848045effe1a00,
  0x700076000e400238001d0003a0119400008000100002000040000800010000200004000080001000,
  0x8020f002860039c002380007000060000c000380003000060007400058000b0002e0002c0004800b,
  0x78000d0006a000ac00148004300072000dc0078800c500166003ac0065800bf003e2002fc003e,
  0x3fdc0021821d6fee4a027ac00458007f002fa0042402307ff0f00129f53e3ff77800010000200044,
  0x7fe000040000800010000200004000080001000020000400008000100002000040000803db007a60,
  0x10000200014000180003000320000c0001800130000e0001c004a8000700012000ec00128002500,
  0xe8007f000c6001740128801db0036600584008a800ff00abe0081400a98004f000520006c010b800,
  0x40008800150005a000d400418003f00015fee0c0008800010000200084000c80019000fe0018c002,
  0x4000080001000020000400008000100002000040000801250066600f0403068035f004320036,
  0x320000c000180013000060001c004b8000700012000f4000380027008060000400008000100002,
  0x281004020075400be80129002260172c01168016d000a2000a4000d8024300002000140000800030,
  0x19800830006e0002bfdc280005000020000400118001b000360022400348006500112001a4003280,
  0x400008000100002000040000800010022a00be401c98058f006ba0076c006c800110002a000b400,
  0x60000c0001800950000e0001c001d800090000e01004000080001000020000400008000100002000,
  0x2ca0045c00818056b0041200554002880029000360086c00028000100002000640001800030002,
  0xaff6f200024000080001000420006c000c80081000c60017c004080063000be0095c00f0801b7,
  0x800010000200004008b803010073a0168401b2801e1001b600044000a8002f000660020c001b8,
  0x24c00018000300072000240004803fb0000200004000080001000020000400008000100002000040,
  0x5e000ac004c8003b0004e0014c001980025000560000400008001900002000040009800030000600,
  0x8fffb6000040000800050000a0001400088000d0001a0004c00078000f0008e000e4001a80037000,
  0x8000100002002a4006a802a700116014fbff70801890002e00054001e8002b0015dfff8c000c7f95,
  0x180039000060002401fe800010000200004000080001000020000400008000100002000040000,
  0xcc00608004900062001540019800250007600004000c80001000020004c000080003001260000c,
  0xfae000040000800050000a0001400098000f0001e00054000880011000ae0011c0020800410006e0,
  0x1000020028c005e80295000b6014e3ff65801870002e00054001e8002b0015dfff7c000b7f958ff,
  0x180039000060000c01fd800010000200004000080001000020000400008000100002000040000800,
  0xc00168009f0007a0009c002a800330004a000ac000c80001000020004c000080001001260000c000,
  0xfff640000800010000a000140002800110001a0003400098000f0001e00124001d8003700072000b,
  0x2000040052800c10053200184029f7fecd003120005c000a8003d00056002bbfff080016ff2a5,
  0x10006e000040001803f90000200004000080001000020000400008000100002000040000800010,
  0x1c8002d000520035c002880035000260002c0003800530000200004000980001000020024c000080,
  0x13ff6e8000100002000040002800050000a0005400088000f0002a0004400078005d000960011400,
  0x200004000080001000760024c006380103001c200114001e800050000a0002c00058002100012000,
  0x200004001b800010000600fe4000080001000020000400008000100002000040000800010000,
  0x57000a20010c001a80031001f60017c001f80013000160001c0030800010002600004000080093,
  0x108000700009ffb73ffff80001000020001c000280005000320004c000880019000260004c00368,
  0x40000800010000200004000080035000fe002dc006c800df00062000f4000280005000160002c0,
  0x20000400498000100002000dc000080001007f20000400008000100002000040000800010000200,
  0x5000220003c002f8004d0008e000ec00168002b001b60014c001b80013000160001c002a80013000,
  0x80005000160002c00108000700009ffb63ffff8000100002000140002800050002a0004400078001,
  0x800010000200004000080001000020000400008003700102002ec006f800e300066000f40002,
  0x2400038000d0000200004004a8000100002000e4000080001007f2000040000800010000200004,
  0x2000140001800030000a000140002800110001e0003400068000b000160009c00078000b0001e0,
  0x2d001c9fff6c0021800050000a0002c00048001effffa00013ff6f7fffb000020000400008000100,
  0x8000100002000040000800010000200004000080001000020000400008000100042000bc003d800,
  0x40006800350002a000340007800090000e0004c0000800950000200004001c800010000200fe4000,
  0xfffec000080001000060000c0000800050000a000140003800050000a0005c000980011000220003,
  0x200004000f80027000ea0007400717ffd3000860001400028000b000120007bfffe80004ffdbd,
  0x100072000040000803f90000200004000080001000020000400008000100002000040000800010,
  0x280005000260003c00078000d000160002c00148000f000160003c0004800070001a00254000080,
  0x140005800090003dffff400027fedcffff6000040000800010000200004000280003000060001400,
  0x2000040000800010000200004000080001000020007c0014800770003e00393ffe9800430000a000,
  0x12000140001800030001e00004000080041000020000402018000100002000040000800010000,
  0x100002000040002800030000600014000180003000220003400068000b000120002400128000f,
  0xf8002d00066000dc00058000f0000200004000180003000120000c00007ffbb000020000400008,
  0x402018000100002000040000800010000200004000080001000020000400008000100002000340,
  0xa0005c0009800110001a0002c0005800330002600034000280003000060004c0000800410000200,
  0x30000600024000080000fff75ffffc00008000100006000040000800050000a00014000280005000,
  0x80001000020000400008000100002000040005800170004e00094001b800050001e0000400008000,
  0x78000b0000a0000c00018000f0008200004000080403000020000400008000100002000040000,
  0x400008000100002000140001800030000a0000c0001800110001e00034000580009000120009c,
  0x16000640014800270006e00014000880001000020000c0001800090000200003ffdd80001000020,
  0x400008000100002000040000800010000200004000080001000020000400008000100]

private def triangle65 : ℕ := chunks [
  0x800050000a0000c0001800030000600024000280003000060000c00018000300002000040202,
  0xc0001800070000200003ffe47ffff000020000400008000100002000040000800010000200004,
  0x20000400008000100002000040000800010000e0002c000c8000b00059fffec000680001000020,
  0x30000600034000280003000060000c0001800050000201014000080001000020000400008000100,
  0x47ffff0000200004000080001000020000c00008000100006000040000800070000a000140002800,
  0x40000800010000e00024000c8000900059fffe4000680001000020000c0001800070000200003ffe,
  0xc0001800030000a0101400008000100002000040000800010000200004000080001000020000,
  0x20000400008000100002000040000800010000a00014000280003000060000c00058000500006,
  0x1900012000b3fffc8000d00002000040001800030000e0000400007ffc6ffffe000040000800010,
  0x7980001000020000400008000100002000040000800010000200004000080001000020001c000480,
  0xac0146803750054a00a14082480d0b017de0263403b5806dd04bb2038cc04a680159001160015c07,
  0xe006d400198005300132003d400d6801f10000dfcb3c005b80001000020036c0056800a7006f200a,
  0x2000040000800010000200004000080001000020000400008060d0275604a5c13f2809270228,
  0x3b00096003bc0061800bf001f20035c00a2801cf001660025c012d8016f0087600004000080001,
  0x3f8017d002120117bff8980094faa15ffbd4000080001000220003c00088003500056000ac00228,
  0x40000800010000200004000080001000020000401f2803f90202a0025410ec7f74f013d60022c0,
  0x72003d40069800b5001f60054c0064801d9001aa001ac012d8047900002000040000800010000200,
  0xd0021201183ff8780094fa9f1ffbbc00008000100022000440007800370005e000a400238004d000,
  0x800010000200004000080001000020000401ed803d301fee0010c10eb7f725013d60022c003f8017,
  0x90800dd001960062c0070800d30045e002d4003b80515000020000400008000100002000040000,
  0x424022f7ff0d00129f542bff7680001000020005c00078000f00082000bc0016800610007e000f4,
  0x20000400008000100002000040000803d90079603fb4001a821c8fee460279c00458007f002fa0,
  0x6d004a600774011e8015d00222004bc029f801f90094200004000080001000020000400008000100,
  0x68003500106000f400057fb8300022000040000800210003200074004080063000ea002040031800,
  0x4000080001000020000400008000100002004940199803c100c1a00d7c010c800d90002200054001,
  0x1cc002f80259004d6006bc00af80145001fa015340286800010000200004000080001000020000,
  0x2a000bc0019800830006e0002bfdbc80009000020000400108001f0003200204003c8005f00102,
  0x1000020000400008000100002000040000800010022e00c0401ce805a1006ca00784006d800110,
  0x358006500136001ac003280309003ee0073400d4801210021a01ea40000800010000200004000080,
  0x6c006c800110002a000b40019800830006e0002bfdc280005000020000400138001b000360028400,
  0x200004000080001000020000400008000100002000040000800010022a00be401c98058f006ba007,
  0xa0006c00088000d0003a0004c00078009f0008a000dc0033800350005a010340000800010000,
  0x2a700116014fbff70801890002e00054001e8002b0015dfff8c000b7f958fffb600004000080005,
  0x2078000100002000040000800010000200004000080001000020000400008000100002002a4006a8,
  0x54bffec800010000200014000d8000500022000740006800130013e0003c00238006d00062000dc0,
  0x2000040000800a50018200a6400308053effd9a00624000b800150007a000ac00577ffe10002dfe,
  0x1000220022400208003b0082e0000400008000100002000040000800010000200004000080001000,
  0x8003d00056002bbffef80016ff2b1fff5c0000800010003a000140002800250001e0003c00538001,
  0x80001000020000400008000100002000040051800bd0052a0016c029c7fecb0030e0005c000a,
  0x14000b800150002200284000a800110008a0016c00248041900002000040000800010000200004,
  0x18e0040c0070800450007a0001400028000b0001600084000480002ffdba000040000800010000a0,
  0x1d0000200004000080001000020000400008000100002000040000800010000200004001d8009300,
  0x8000700009ffb63ffff80001000020001c000b800050002a0028c0007800150008e0003c002e804,
  0x4000080001000020000400008003700102002ec006f800e300066000f4000280005000160002c001,
  0x14005580013000220013c0009800110085e000040000800010000200004000080001000020000,
  0x1b20037c00188003d0000a0001400058000b000420001c00027fedcffffe000040000800190000a,
  0x100002000040000800010000200004000080001000020000400008000100002000d4003f800b70,
  0x48001effffa00013ff6f7fffb00002000040000800010012a0001400018003b0000a0000c01fd80,
  0x4000080001000020000400008000100042000bc003d8002d001c9fff6c0021800050000a0002c00,
  0x2000040001800950000200014001d800030000a00fec000080001000020000400008000100002000,
  0x3e000a4003b8001f001c9fff4c0021800050000a0002c00048001effffa00013ff6e7fffb0000,
  0x50000a00fec000080001000020000400008000100002000040000800010000200004000080001,
  0xfe9800430000a000140005800090003dffff400027fedeffff6000040000800950000600004001e8,
  0x400008000100002000040000800010000200004000080001000020007c0013800750003a0038bf,
  0x60000c00048000300001ffeec00008000100002000040000800410000a0000c0202800010000200,
  0x10000200004000080001000020000400008000d0003e000b4001980037000160003c000080001000,
  0x80000fff760000400008000100002001040000800050080a00004000080001000020000400008000,
  0x800010000200004000580019000520009c001b80005000220000400008000300006000240000,
  0xfffc0000800010008600004000080405000020000400008000100002000040000800010000200004,
  0x2000040005800170004e00094001b800050001e000040000800030000600024000080000fff75f,
  0x1000020000400008040500002000040000800010000200004000080001000020000400008000100,
  0x80007000160006400058002cffff600034000080001000060000c00038000100001fff23ffff800,
  0x40000800010080a00004000080001000020000400008000100002000040000800010000200004000,
  0x1c00048001900012000b3fffc8000d00002000040001800030000e0000400007ffc6ffffe0000,
  0x20000402028000100002000040000800010000200004000080001000020000400008000100002,
  0x10000e00024000c8000900059fffe4000680001000020000c0001800070000200003ffe47ffff0,
  0x80001000026fcdc000080001000020000400008000100002000040000800010000200004000080,
  0x4000080001000020000400008000100002000040000800010000200004000080001000020000400,
  0x200004000080001000026fcdc0000800010000200004000080001000020000400008000100002000,
  0x2000040000800010000200004000080001000020000400008000100002000040000800010000,
  0xad000d601044008b81388ffdea0085c0a0d8000100002000040000800010000200004000080001,
  0x800010000200004000080000ffffe0000400008290f139ba1cc7ca9c27f2e515949fd58c000e8,
  0x644803a7c57f11dedff143fe3e7f61efefc9f93e400638113b25d5e0000400008000100002000040,
  0x2000040000800010000200004000080001000020000400007fffd00002000040a79811330d0adfd,
  0x3000020000403cc80be303eb2033e41e147f851033620002400048002900036003e4001680529000,
  0x80031000460048400338057b00002000040000800010000200004000080001000020000400008001,
  0x800010000200004000080001000060000400008063102d3a047c41817801bb02f4e000040005,
  0x5ec018b805a1009920233c0027803ad0003600054004c800430080e000040000800010000200004,
  0x12e000ec020280001000020000400008000100002000040000800010000200004000180001000020,
  0x1000020000400008000100002000040000800010020a00e3c018480775001ae00e1c001e8001500,
  0x800010009a002e400898013f002d600124004a800950007200fe400008000100002000040000800,
  0xc004a80015000820100c000080001000020000400008000100002000040000800010000200004000,
  0x40000800010000200004000080001000020000400008000100002000bc004e8008f0028a000f,
  0x200004000080001000020000400008001100056000e40026800430002e0006c02028000100002,
  0x13000020000403cd80be703ed2033dc1e287f8470338e0000400008000100002000040000800010,
  0x1a816b1023f60c18400d6817cd000020000400008000100002000040000800010000200004000080,
  0x74025880a1f000020000400008000100002000040000800010000200004000080003000020000403,
  0x2000040000800010000200004000080001000020000400008000100006000040000801910064a018,
  0x20000400008000100002000040000800010000200004000080001000020045c020b80323011f,
  0x1000020000400008000100002000040000800010000200004000080001001be00394024180001,
  0x80001000020000400008000100002000040000800010000200004000080001000de0114c00008,
  0x4df9b8000100002000040000800010000200004000080001000020000400008000100002010340,
  0x20000400008000137e6e00004000080001000020000400008000100002000040000800010000200,
  0xf00002000040000800010000200003fffd9bf3700002000040000800010000200004000080001000,
  0x8000137e6e0000400008002909b060000400007fffd000ea0000400009b74f000020000400008001,
  0x8000100002000040000800010000200004df9b80001000020000400008000100002000040000,
  0x4df9b800010000200a6c000a80001000026fcd400008000109b2dff694000080000ffef26dd24,
  0x8ce0000400008a9490000200003fff48a91b000020000400008000137e6e00004000080001000020,
  0x402338000100]

private def adjustment (k i j : ℕ) : ℚ :=
  if 90 ≤ i ∨ 90 ≤ j then
    if k = 0 then (if i = j then Degree8.r / 5 else 0) - base i j
    else -Degree8.OuterFiber.shift (k - 1) i j
  else if i < 2 ∧ j < 2 then -Degree8.r * lag ((2 * (k : ℤ) + j - i).natAbs) else 0

private def potentialForm (i a j b : ℕ) : ℚ :=
  if a = 0 ∨ b = 0 ∨ degree i < a ∨ degree j < b then 0 else
    let p := slot i a - 92
    let q := slot j b - 92
    field storage (30 * min p q + max p q)

/-- Put each lag on the first row or column of its degree rectangle. -/
private def leading (i a j b : ℕ) : ℚ :=
  if a = 0 then
    (if b = 0 then cached base (rep i j) else cached (Degree8.OuterFiber.shift (b - 1)) (rep i j)) +
      adjustment b i j
  else if b = 0 then cached (Degree8.OuterFiber.shift (a - 1)) (rep j i) + adjustment a j i else 0

private def entry (i a j b : ℕ) : ℚ :=
  leading i a j b + (potentialForm i a j b - potentialForm i (a + 1) j (b + 1))

private def windowCell (i a j b : ℕ) := entry i a j b

private def windowQ (p q : ℕ) :=
  windowCell (Degree8.OuterFiber.coord p) (power p) (Degree8.OuterFiber.coord q) (power q)

private def lowerTable : Table := fun i j => roundQ (windowQ i j) - if i = j then 123 else 0

private def tri (j : ℕ) :=
  let start := if j < 30 then 0 else if j < 65 then 30 else 65
  let bits := if j < 30 then triangle0 else if j < 65 then triangle30 else triangle65
  bits >>> (19 * ((j - start) * (245 - j - start) / 2))

private def action (v : ℕ → ℤ) (i : ℕ) := total 122 fun j =>
  (if j ≤ i then lowerTable i j else lowerTable j i) * v j

private def entriesOK := every 122 fun i => every (i + 1) fun j =>
  decide (|lowerTable i j| ≤ 2 ^ 116)

set_option maxHeartbeats 30000000 in
-- Check the input bounds and the 122 packed rows in a single kernel reduction.
set_option maxRecDepth 4096 in
private theorem tri_ok :
    (entriesOK && every 122 (checkRow 122 action tri (2 ^ 129))) = true := by
  decide +kernel

private lemma potentialForm_symm (i a j b : ℕ) : potentialForm i a j b = potentialForm j b i a := by
  unfold potentialForm
  split
  · exact (ite_eq_left (by omega)).symm
  · rw [ite_eq_right (by omega)]
    simp only [min_comm, max_comm]

private lemma main_symm (i j : Fin 92) (a b : ℕ) :
    leading i a j b = leading j b i a := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp only [leading, ha, hb, ↓reduceIte]
  have hp : adjustment 0 i j = adjustment 0 j i := by
    have e : (0 + (j.val : ℤ) - i.val).natAbs = (0 + (i.val : ℤ) - j.val).natAbs := by
      omega
    simp only [adjustment, ↓reduceIte, Nat.cast_zero, mul_zero, e, base, min_comm, max_comm,
      eq_comm (a := i.val), or_comm (a := 90 ≤ i.val), and_comm (a := i.val < 2)]
  rw [(cache i j).1, (cache j i).1, hp]
  simp only [base, min_comm, max_comm]

private lemma symmWindow (i : ℕ) (hi : i < 122) (j : ℕ) (hj : j < 122) :
    windowQ i j = windowQ j i := by
  let x := axis ⟨i, hi⟩
  let y := axis ⟨j, hj⟩
  change windowCell x (power i) y (power j) = windowCell y (power j) x (power i)
  rw [windowCell, windowCell, entry, entry, main_symm, potentialForm_symm x, potentialForm_symm x]

private lemma floor_symm (i : ℕ) (hi : i < 122) (j : ℕ) (hj : j < 122) :
    lowerTable i j = lowerTable j i := by
  simp only [lowerTable, symmWindow i hi j hj, eq_comm (a := i)]

private lemma windowSizes (i : ℕ) (hi : i < 122) (j : ℕ) (hj : j < 122) :
    |lowerTable i j| ≤ 2 ^ 116 := by
  have h := all_lt (Bool.and_eq_true _ _ |>.mp tri_ok).1
  by_cases he : j ≤ i
  · exact of_decide_eq_true (all_lt (h i hi) j (Nat.lt_succ_of_le he))
  rw [floor_symm i hi j hj]
  exact of_decide_eq_true (all_lt (h j hj) i (by omega))

private lemma floor_pos : (scaled 122 lowerTable 1).PosDef := by
  refine posDef_of_sparseCongruence (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ floor_symm
    windowSizes (Bool.and_eq_true _ _ |>.mp tri_ok).2
  intro v i hi
  rw [action, total_eq]
  refine sum_congr rfl fun j hj => ?_
  simp only [floor_symm j (mem_range.mp hj) i hi, ite_self]

private def windowGram : Matrix (Fin 122) (Fin 122) ℝ := of fun i j => (windowQ i j : ℝ)

/-- The floor error is less than one per entry. Subtracting 123 on the diagonal
of the integer matrix makes the discarded part strictly diagonally dominant. -/
private lemma windowGram_pos : windowGram.PosDef := by
  let B := scaled 122 lowerTable 1
  let E := (scaleQ : ℝ) • windowGram - B
  have hB : B.PosDef := floor_pos
  have hM : windowGram.IsSymm := IsSymm.ext fun i j => by
    simp only [windowGram, of_apply, symmWindow _ j.isLt _ i.isLt]
  have hE : E.IsSymm := (hM.smul _).sub (isHermitian_iff_isSymm.mp hB.isHermitian)
  have hb (i j : Fin 122) :
      (if j = i then (123 : ℝ) else 0) ≤ E i j ∧
      E i j < 1 + (if j = i then (123 : ℝ) else 0) := by
    simp only [E, B, windowGram, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, scaled,
      of_apply, Int.cast_one, div_one, lowerTable, Int.cast_sub, apply_ite Int.cast,
      Int.cast_ofNat, Int.cast_zero, Fin.val_inj, eq_comm (a := j)]
    obtain ⟨hl, hu⟩ := roundQ_bounds (windowQ i j)
    constructor <;> linarith only [hl, hu]
  have he : E.PosDef := by
    apply Paley.Higher.posDef_of_strictDiagDom hE
    intro i
    have hi := (hb i i).1
    rw [ite_eq_left rfl] at hi
    have hx (j : Fin 122) : |E i j| ≤ 1 + if j = i then (123 : ℝ) else 0 := by
      rw [abs_of_nonneg (le_trans (by split <;> norm_num) (hb i j).1)]
      exact (hb i j).2.le
    refine (sum_le_sum fun j _ => hx j).trans_lt ?_
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, sum_ite_eq', mem_univ, ↓reduceIte]
    linarith only [hi]
  have hpos : 0 < (scaleQ : ℝ) := by norm_num [scaleQ]
  have hh := (he.add hB).smul (inv_pos.mpr hpos)
  simpa only [E, sub_add_cancel, inv_smul_smul₀ hpos.ne'] using hh

/-! ## Lag sums -/
/-- Moving both degrees by one preserves the lag. The potential vanishes
on the first row and column and just past the last row and column. -/
private lemma telescope (l : ℤ) (i j : Fin 92) :
    (∑ a ∈ range (degree i + 1), ∑ b ∈ range (degree j + 1),
      along l a b (windowCell i a j b)) =
     ∑ a ∈ range (degree i + 1), ∑ b ∈ range (degree j + 1),
      along l a b (leading i a j b) := by
  let f := fun a b => along l a b (potentialForm i a j b)
  have h (a b : ℕ) : along l a b (windowCell i a j b) =
      along l a b (leading i a j b) + (f a b - f (a + 1) (b + 1)) := by
    simp only [f, along, windowCell, entry, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
    split <;> simp
  have edge (a : ℕ) :
      (∑ b ∈ range (degree j + 1), f a b) = ∑ b ∈ range (degree j + 1), f a (b + 1) := by
    rw [sum_range_succ', sum_range_succ (f := fun b => f a (b + 1))]
    simp [f, along, potentialForm]
  simp only [h, sum_add_distrib, sum_sub_distrib, add_eq_left, sub_eq_zero]
  rw [sum_range_succ', sum_range_succ (f := fun a =>
    ∑ b ∈ range (degree j + 1), f (a + 1) (b + 1))]
  simp only [edge]
  congr 1
  simp [f, along, potentialForm]

private def positiveLag (l : ℤ) (i j : Fin 92) : ℚ :=
  if 0 < l ∧ l.natAbs ≤ 4 then Degree8.OuterFiber.shift (l.natAbs - 1) i j +
    adjustment l.natAbs i j else 0

private lemma positiveLag_eq (l : ℤ) (i j : Fin 92) :
    (∑ b ∈ range (degree j), if (b : ℤ) + 1 = l then
      cached (Degree8.OuterFiber.shift b) (rep i j) + adjustment (b + 1) i j else 0) =
      positiveLag l i j := by
  have hd := (inverse_slot j).1
  by_cases h : 0 < l ∧ l.natAbs ≤ 4
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, l = (k : ℤ) + 1 := ⟨l.toNat - 1, by omega⟩
    have hk : k < 4 := by omega
    have he : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [positiveLag, ite_eq_left h]
    simp only [he, Nat.add_sub_cancel, add_left_inj, Int.ofNat_inj,
      sum_ite_eq', mem_range, ((cache i j).2 k hk).1]
    split
    · rfl
    · rename_i hn
      have h₀ : ∀ p : Fin 92, p.val < 2 → degree p = 4 := by decide +kernel
      have hj' : 2 ≤ j.val := by
        by_contra! hh
        exact hn ((h₀ j hh).symm ▸ hk)
      have hzero := (((cache i j).2 k hk).2.resolve_left hn)
      simp [adjustment, hj'.not_gt, hzero]
  · rw [positiveLag, ite_eq_right h]
    refine sum_eq_zero fun k hk => ite_eq_right ?_
    have := mem_range.mp hk
    omega

private def lagSum (l : ℤ) (i j : Fin 92) : ℚ :=
  ∑ a ∈ range (degree i + 1), ∑ b ∈ range (degree j + 1), along l a b (windowCell i a j b)

private lemma lagSum_eq (l : ℤ) (i j : Fin 92) :
    lagSum l i j = positiveLag (-l) j i + (positiveLag l i j +
      if 0 = l then base i j + adjustment 0 i j else 0) := by
  rw [lagSum, telescope, sum_range_succ', ← positiveLag_eq, ← positiveLag_eq]
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    rw [sum_range_succ']
    have e : -1 + -(↑a : ℤ) = l ↔ (a : ℤ) + 1 = -l := by omega
    simp [leading, along, e]
  · rw [sum_range_succ']
    simp [leading, along, (cache i j).1]

/-! ## Sum of translates of the Gram form -/

private lemma collect (u : Cells) (m n : ℤ) (hm : m ∈ u.support) (p q : Fin 122) :
    (∑ r ∈ sites u, impulse u r m p * (windowGram p q * impulse u r n q)) =
    (u m (axis p)).re * ((along (m - n) (power p) (power q) (windowQ p q) : ℝ) *
      (u n (axis q)).re) := by
  have hp := (indices p).2.1.trans (inverse_slot (axis p)).1
  have he : m + (power p : ℤ) ∈ sites u :=
    mem_biUnion.mpr ⟨m, hm, mem_image.mpr ⟨power p, mem_range.mpr (by omega), rfl⟩⟩
  rw [sum_eq_single_of_mem _ he]
  · have e : m + (power p : ℤ) = n + power q ↔ (power q : ℤ) - power p = m - n := by
      omega
    simp only [impulse, e, ↓reduceIte, windowGram, of_apply, along,
      apply_ite Rat.cast, Rat.cast_zero]
    split <;> simp
  · intro r _ hr
    simp [impulse, hr]

private def windowBlock (u : Cells) (m n : ℤ) :=
  ∑ i, ∑ j, (u m i).re * ((lagSum (m - n) i j : ℝ) * (u n j).re)

private lemma windowBlock_eq (u : Cells) (m n : ℤ) (hm : m ∈ u.support) :
    (∑ r ∈ sites u, impulse u r m ⬝ᵥ (windowGram *ᵥ impulse u r n)) = windowBlock u m n := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := sites u), collect u m n hm]
  erw [expand₂ (fun i a j b => (u m i).re *
    ((along (m - n) a b (windowCell i a j b) : ℝ) * (u n j).re))]
  simp only [windowBlock, lagSum, Rat.cast_sum, Finset.sum_mul, Finset.mul_sum]

private lemma windowGram_sum (u : Cells) :
    0 ≤ ∑ m ∈ u.support, ∑ n ∈ u.support, windowBlock u m n := by
  have h : 0 ≤ ∑ r ∈ sites u, (∑ m ∈ u.support, impulse u r m) ⬝ᵥ
      (windowGram *ᵥ ∑ n ∈ u.support, impulse u r n) := by
    refine sum_nonneg fun r _ => ?_
    simpa only [star_trivial] using windowGram_pos.posSemidef.dotProduct_mulVec_nonneg
      (∑ m ∈ u.support, impulse u r m)
  simp only [sum_dotProduct] at h
  simp only [mulVec_sum, dotProduct_sum] at h
  rw [sum_comm] at h
  refine h.trans_eq (sum_congr rfl fun m hm => ?_)
  rw [sum_comm]
  exact sum_congr rfl fun n _ => windowBlock_eq u m n hm

private def correction (l : ℤ) (i j : Fin 92) : ℚ :=
  if l.natAbs ≤ 4 then
    if l < 0 then adjustment l.natAbs j i else adjustment l.natAbs i j
  else 0

private lemma split_entry (l : ℤ) (i j : Fin 92) :
    (lagSum l i j : ℝ) = (lineKernel l i j).re + correction l i j := by
  rw [lagSum_eq]
  rcases lt_trichotomy l 0 with h | rfl | h
  · by_cases hk : l.natAbs ≤ 4 <;>
      simp [lineKernel, positiveLag, correction, hk, h, h.ne, h.ne', h.not_gt]
  · simp [positiveLag, lineKernel, correction]
  · by_cases hk : l.natAbs ≤ 4 <;>
      simp [lineKernel, positiveLag, correction, hk, h, h.ne, h.ne', h.not_gt]

open Realization.Packing (sample sample_pack label K_cast)

private def position (m : ℤ) (i : Fin 92) : ℤ := 2 * m - i.val

private def penalty (m : ℤ) (i : Fin 92) (n : ℤ) (j : Fin 92) : ℝ :=
  if i.val < 2 ∧ j.val < 2 then (lag (position m i - position n j).natAbs : ℝ) else 0

private lemma no_tail {k : ℕ} (hk : 8 < k) : lag k = 0 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp [lag, show 8 + 1 + a = a + 9 by omega, price, argument, Degree8.d]

private lemma correction_eq (m n : ℤ) (i j : Fin 90) :
    (correction (m - n) (left i) (left j) : ℝ) =
      -r₈ * penalty m (left i) n (left j) := by
  have hi : ¬90 ≤ (left i).val := i.isLt.not_ge
  have hj : ¬90 ≤ (left j).val := j.isLt.not_ge
  unfold correction penalty position
  by_cases hs : (left i).val < 2 ∧ (left j).val < 2
  · rw [ite_eq_left hs]
    split
    · split
      · have he : (2 * ((m - n).natAbs : ℤ) + (left i).val - (left j).val).natAbs =
            (2 * m - (left i).val - (2 * n - (left j).val)).natAbs := by omega
        simp only [adjustment, hi, hj, hs.1, hs.2, he, false_or, and_self, ↓reduceIte,
          Rat.cast_mul, Rat.cast_neg]
      · have he : (2 * ((m - n).natAbs : ℤ) + (left j).val - (left i).val).natAbs =
            (2 * m - (left i).val - (2 * n - (left j).val)).natAbs := by omega
        simp only [adjustment, hi, hj, hs.1, hs.2, he, false_or, and_self, ↓reduceIte,
          Rat.cast_mul, Rat.cast_neg]
    · rw [no_tail (by omega)]
      simp
  · have ht : ¬((left j).val < 2 ∧ (left i).val < 2) := fun h => hs h.symm
    simp only [hs, ↓reduceIte, mul_zero]
    simp only [adjustment, hi, hj, ht, hs, false_or, ↓reduceIte, ite_self, Rat.cast_zero]

private lemma sample_bound (v : FreeFourInv →₀ ℝ) :
    let F := fun (m : ℤ) (i : Fin 92) (n : ℤ) (j : Fin 92) => (lagSum (m - n) i j : ℝ)
    0 ≤ Realization.Packing.sites v (fun m i => Realization.Packing.sites v (F m i)) := by
  intro F
  let u := pack label 0 v
  have hh : 0 ≤ sample u (fun m i => sample u (F m i)) := by
    refine (windowGram_sum u).trans_eq ?_
    simp only [Realization.Packing.sample, Finsupp.sum, Finset.mul_sum, windowBlock, F]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun n _ => sum_congr rfl fun j _ => ?_
    rw [mul_comm (lagSum (m - n) i j : ℝ)]
  have he (f : ℤ → Fin 92 → ℝ) :
      sample u f = -Realization.Packing.sites v f := by
    simp [u, sample_pack, Realization.Packing.ports]
  simp only [he] at hh
  simpa only [Realization.Packing.sites, mul_neg, sum_neg_distrib, neg_neg] using hh

private def axisCost (v : FreeFourInv →₀ ℝ) : ℝ :=
  Realization.Packing.sites v (fun m i => Realization.Packing.sites v (penalty m i))

private lemma cost_bound (v : FreeFourInv →₀ ℝ) : axisCost v ≤ degree8TreeQuad v := by
  have hh : 0 ≤ Realization.Packing.sites v (fun m i =>
      Realization.Packing.sites v (Realization.Packing.entry m i)) - r₈ * axisCost v := by
    refine (sample_bound v).trans_eq ?_
    dsimp only
    simp only [axisCost, Realization.Packing.sites, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [split_entry, correction_eq, K_cast, Complex.ofReal_re, Realization.Packing.entry]
    ring
  rw [Realization.Packing.sites_sites, Realization.Packing.packed_quad,
    Degree8.OuterFiber.treeForm] at hh
  apply le_of_mul_le_mul_left _ degree8_r_pos
  linarith only [hh, branch_comparison v]

def tariff : BaseFn := ∑ j ∈ range 9, (price j : ℝ) • chebT j

private lemma orthogonal (j k : ℕ) :
    quartetTau (chebT j * chebT k) =
      if j = k then (if k = 0 then 1 else 1 / 2) else 0 := by
  have h (m : ℕ) : quartetTau (chebT m) = if m = 0 then 1 else 0 := by
    cases m with
    | zero => exact quartetTau_one
    | succ m => simpa using quartetTau_chebT_succ m
  simp only [chebT_mul_chebT, chebBaseMul, evalLin_cons, evalLin_nil, add_zero, map_smul,
    map_add, h, smul_eq_mul, absDiff]
  split_ifs <;> first | omega | norm_num

private lemma tariff_mean (k : ℕ) : quartetTau (tariff * chebT k) = (lag k : ℝ) := by
  simp only [tariff, sum_mul, smul_mul_assoc, map_sum, map_smul, orthogonal, smul_eq_mul,
    mul_ite, mul_zero, sum_ite_eq', mem_range]
  by_cases hk : k < 9
  · rw [ite_eq_left hk]
    by_cases h : k = 0 <;> simp [h, lag]
    ring
  · rw [ite_eq_right hk, no_tail (by omega), Rat.cast_zero]

private def cosine (m : ℤ) := chebT m.natAbs

private def sine (m : ℤ) : BaseFn :=
  ⟨fun i => Real.sin (m * Real.arccos i), by fun_prop⟩

private lemma phase_pair (m n : ℤ) :
    cosine m * cosine n + sine m * sine n = chebT (m - n).natAbs := by
  ext i
  have h (k : ℤ) : chebT k.natAbs i = Real.cos (k * Real.arccos i) := by
    rw [← Source.phase_re, phase, Complex.exp_ofReal_mul_I_re]
  change chebT m.natAbs i * chebT n.natAbs i +
    Real.sin (m * Real.arccos i) * Real.sin (n * Real.arccos i) = _
  rw [h, h, h, Int.cast_sub, sub_mul, Real.cos_sub]

private def waveAt (f : ℤ → BaseFn) (m : ℤ) (i : Fin 92) : BaseFn :=
  if i.val < 2 then f (position m i) else 0

private lemma wave_penalty (m n : ℤ) (i j : Fin 92) :
    quartetTau (tariff * (waveAt cosine m i * waveAt cosine n j +
      waveAt sine m i * waveAt sine n j)) = penalty m i n j := by
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · simp only [waveAt, penalty, hi, hj, and_self, ↓reduceIte, phase_pair, tariff_mean]
    simp [waveAt, penalty, hj]
  simp [waveAt, penalty, hi]

open scoped Classical in
private def wave (f : ℤ → BaseFn) (v : FreeFourInv →₀ ℝ) : BaseFn :=
  ∑ x ∈ v.support with inSpineCells 8 x, v x • waveAt f (label x).1 (left (label x).2)

private lemma cost_eq (v : FreeFourInv →₀ ℝ) :
    quartetTau (tariff * (wave cosine v * wave cosine v + wave sine v * wave sine v)) =
      axisCost v := by
  classical
  simp only [wave, axisCost, Realization.Packing.sites, sum_mul, mul_sum, ← sum_add_distrib,
    map_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← wave_penalty]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, map_add, map_smul, smul_eq_mul]
  ring_nf

open scoped Classical in
private lemma cosine_word (x : FreeFourInv) :
    (if inSpineCells 8 x then waveAt cosine (label x).1 (left (label x).2) else 0) =
      wordSymbol x := by
  have he := Spine.reconstruct x
  cases h : (spineAddress x).1.2 with
  | some c =>
    have hc : c ∈ x.val := by rw [he, h]; simp
    have hn : ¬Source.axis x := by
      intro ha
      have := ha c hc
      rcases spineAddress_offLine x h with rfl | rfl <;> simp at this
    rw [Source.off_symbol x hn]
    have ht : 2 ≤ (left (label x).2).val := by
      simp only [label, h, Realization.Packing.slotAt, Realization.Packing.branchSlot,
        left, Fin.val_castAdd]
      omega
    simp [waveAt, ht.not_gt]
  | none =>
    rw [h, spine_empty x h] at he
    have hy : x.val = (spineAddress x).1.1 := by simpa [rootWord] using he
    have hx : Source.axis x := by
      unfold Source.axis
      rw [hy]
      simpa only [onLine, decide_eq_true_eq] using (Spine.line_data x).1
    have ht : inSpineCells 8 x := by simp [inSpineCells, spineKept, h]
    have hp := Source.pos_axis x hx 0 (.inl rfl)
    simp only [Source.shift, ↓reduceIte, add_zero] at hp
    rw [ite_eq_left ht, Source.axis_symbol x hx, ← hp]
    have ha : (left (label x).2).val < 2 := by
      simp [left, label, h, Realization.Packing.slotAt]
      omega
    rw [waveAt, ite_eq_left ha]
    simp [cosine, position, left, label, h, Realization.Packing.slotAt, hy]

private lemma wave_pairing (v : FreeFourInv →₀ ℝ) (u : BaseFn) :
    quartetTau (wave cosine v * u) = ⟪lineSource u, embed v⟫ := by
  classical
  rw [real_inner_comm, Realization.embed_inner]
  simp only [wave, sum_filter, sum_mul, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← Source.pairing, ← cosine_word]
  split <;> simp

theorem lineTest_of_tariff (g : BaseFn) (hg : ∀ i, 0 < g i)
    (hp : ∀ i, 1 / g i ≤ 6 * tariff i) : LineTest g := by
  intro u v
  let c := wave cosine v
  let s := wave sine v
  have h : 0 ≤ quartetTau (tariff * (c * c + s * s) + (6 : ℝ) • (u * g * u) -
      (2 : ℝ) • (c * u)) := by
    apply quartetTau_pos
    intro i
    change 0 ≤ tariff i * (c i * c i + s i * s i) + 6 * (u i * g i * u i) -
      2 * (c i * u i)
    have ht := (div_le_iff₀ (hg i)).mp (hp i)
    have ht' : 0 ≤ tariff i := by linarith [hp i, one_div_pos.mpr (hg i)]
    apply nonneg_of_mul_nonneg_left _ (show 0 < 6 * g i by linarith [hg i])
    linarith only [sq_nonneg (c i - 6 * g i * u i),
      mul_le_mul_of_nonneg_right ht (sq_nonneg (c i)),
      mul_nonneg (mul_nonneg ht' (hg i).le) (sq_nonneg (s i))]
  unfold c s at h
  rw [map_sub, map_add, cost_eq, map_smul, map_smul, wave_pairing, smul_eq_mul,
    smul_eq_mul] at h
  linarith only [cost_bound v, h]

end Window

/-! ## Exact checks for the two scalar inequalities

We interpolate a common upper bound on the two stereographic charts.
The reciprocal and the R-transform are both convex on the relevant interval.
The guards pay separately for the curvature of the price and the shift.
-/

namespace Scalar

open Degree8.OuterFiber (qsum qsum_eq)
open Row6BranchAndScalarCertPush (term series moment_eq total_real)

private def scale : ℚ := 3 * Degree8.b' / 4

private def rate (j : ℕ) : ℚ := 6 * price j

private def cost (f : ℕ → ℚ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 9, (f j : ℝ) * Real.cos (j * x)

private def margin (f : ℕ → ℚ) : ℝ :=
  (∑ j ∈ Finset.range 9, |(f j : ℝ)| * (4 * (j : ℝ) ^ 2 + 2 * j)) / (8 * 64 ^ 2)

private def harmonic (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => x
  | k + 2 => 2 * x * harmonic x (k + 1) - harmonic x k

private def sampleAt (f : ℕ → ℚ) (s : ℤ) (i : ℕ) : ℚ :=
  let t := (i : ℚ) / 64
  let x := s * ((1 - t ^ 2) / (1 + t ^ 2))
  qsum 9 fun j => f j * harmonic x j

private def allowance (f : ℕ → ℚ) : ℚ :=
  qsum 9 (fun j => |f j| * (4 * (j : ℚ) ^ 2 + 2 * j)) / (8 * 64 ^ 2)

private def low (f : ℕ → ℚ) (s : ℤ) (i : ℕ) := sampleAt f s i - allowance f

private def samples (s : ℤ) (i : ℕ) : ℝ := 1 / (low rate s i : ℝ)

private lemma harmonic_eq {θ : ℝ} {x : ℚ} (hx : (x : ℝ) = Real.cos θ) (j : ℕ) :
    (harmonic x j : ℝ) = Real.cos (j * θ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [harmonic]
  | one => simp [harmonic, hx]
  | more j h₀ h₁ =>
    rw [harmonic, Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, hx, h₀, h₁]
    push_cast
    rw [show ((j : ℝ) + 2) * θ = ((j : ℝ) + 1) * θ + θ by ring, Real.cos_add]
    have h := Real.cos_sub (((j : ℝ) + 1) * θ) θ
    rw [show ((j : ℝ) + 1) * θ - θ = (j : ℝ) * θ by ring] at h
    linarith only [h]

private lemma low_eq (f : ℕ → ℚ) {s : ℤ} (hs : s = 1 ∨ s = -1) (i : ℕ) :
    (low f s i : ℝ) = cost f (stereoTheta s (i / (64 : ℝ))) - margin f := by
  have hc : (((s : ℚ) * ((1 - (i / (64 : ℚ)) ^ 2) /
      (1 + (i / (64 : ℚ)) ^ 2)) : ℚ) : ℝ) = Real.cos (stereoTheta s (i / (64 : ℝ))) := by
    push_cast
    exact (stereo_coordinates hs _).1.symm
  simp only [low, sampleAt, allowance, cost, margin, qsum_eq, Rat.cast_sub, Rat.cast_sum,
    Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_abs, harmonic_eq hc]

private def upper (x : ℚ) : ℚ :=
  let q := scale / (2 * x)
  let u := q.num
  let v := (q.den : ℤ)
  let y := (2 * scale / x) ^ 2
  (series u v : ℚ) / ((v : ℚ) ^ 118 * x) +
    (term u v 59 : ℚ) / ((v : ℚ) ^ 118 * x) * (y / (1 - y))

private def checkAt (s : ℤ) (i : ℕ) : Prop :=
  let a := low rate s i
  let x := a + low Degree8.d s i
  0 < a ∧ 1 / a ≤ 106 / 100 ∧ 2 * scale < x ∧ upper x < 1 / a

private instance (s : ℤ) (i : ℕ) : Decidable (checkAt s i) := by
  unfold checkAt
  infer_instance

set_option maxHeartbeats 200000000 in
-- Check 65 rational nodes with 60 exact moment terms per node.
set_option maxRecDepth 4096 in
private lemma right_checked : ∀ i : Fin 65, checkAt 1 i := by decide +kernel

set_option maxHeartbeats 200000000 in
-- Check 65 rational nodes with 60 exact moment terms per node.
set_option maxRecDepth 4096 in
private lemma left_checked : ∀ i : Fin 65, checkAt (-1) i := by decide +kernel

private lemma cast_scale : (scale : ℝ) = beta := by simp [scale, beta]

private lemma cast_term {x : ℝ} {U V : ℤ} (hv : 0 < (V : ℝ))
    (hr : beta / (2 * x) = (U : ℝ) / V) (j : ℕ) (hj : j < 60) :
    beta ^ (2 * j) * (semicircleSumEvenMoment j : ℝ) / x ^ (2 * j + 1) =
      (term U V j : ℝ) / ((V : ℝ) ^ 118 * x) := by
  calc
    _ = (Row6BranchAndScalarCertPush.momentNum j : ℝ) * (beta / (2 * x)) ^ (2 * j) / x := by
      rw [moment_eq _ hj, semicircleSumEvenMoment]
      push_cast
      rw [pow_succ, div_pow, mul_pow, pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num]
      ring
    _ = _ := by
      rw [hr, term]
      push_cast
      rw [pow_sub₀ _ hv.ne' (by omega : 2 * j ≤ 118), div_pow]
      field_simp

private lemma beta_positive : 0 < beta := by norm_num [beta, Degree8.b']

private lemma cauchy_upper (x : ℚ) (hx : 2 * beta < (x : ℝ)) :
    semicircleCauchy beta x ≤ (upper x : ℝ) := by
  let q := scale / (2 * x)
  let U := q.num
  let V := (q.den : ℤ)
  have hv : 0 < (V : ℝ) := by
    unfold V
    exact_mod_cast q.den_pos
  have hr : beta / (2 * (x : ℝ)) = (U : ℝ) / V := by
    have he := congrArg (Rat.cast : ℚ → ℝ) q.num_div_den
    rw [← cast_scale]
    simpa only [U, V, q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_mul,
      Rat.cast_ofNat, Int.cast_natCast] using he.symm
  refine (semicircleCauchy_le_trunc beta_positive hx 59).trans_eq ?_
  change _ = (((series U V : ℚ) / ((V : ℚ) ^ 118 * x) +
    (term U V 59 : ℚ) / ((V : ℚ) ^ 118 * x) *
      ((2 * scale / x) ^ 2 / (1 - (2 * scale / x) ^ 2)) : ℚ) : ℝ)
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_pow, Rat.cast_intCast, cast_scale]
  rw [cast_term hv hr 59 (by decide), Row6BranchAndScalarCertPush.series, total_real,
    Finset.sum_div]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j hj =>
    cast_term hv hr j (Finset.mem_range.mp hj))

private def limit := semicircleCauchy beta (21 * beta / 10)

private lemma exterior : 2 * beta < 21 * beta / 10 := by linarith [beta_positive]

private lemma node {s : ℤ} (hs : s = 1 ∨ s = -1) (i : ℕ) (hi : i ≤ 64) :
    samples s i ∈ Set.Ioc 0 limit ∧
      1 / samples s i ≤ (low rate s i : ℝ) ∧
      semicircleAvgRTransform beta (samples s i) ≤ (low Degree8.d s i : ℝ) := by
  have h : checkAt s i := by
    rcases hs with rfl | rfl
    · exact right_checked ⟨i, by omega⟩
    · exact left_checked ⟨i, by omega⟩
  let x := low rate s i + low Degree8.d s i
  have hx : 2 * beta < (x : ℝ) := by
    rw [← cast_scale]
    exact_mod_cast h.2.2.1
  have ha : 0 < (low rate s i : ℝ) := by exact_mod_cast h.1
  have hmem : samples s i ∈ Set.Ioc 0 limit := by
    refine ⟨one_div_pos.mpr ha, le_trans ?_ (semicircleCauchy_ge_inv beta_positive exterior)⟩
    have hl : samples s i ≤ 106 / 100 := by
      have ht : 1 / low rate s i ≤ (106 : ℚ) / 100 := h.2.1
      simpa only [samples, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (show ((1 / low rate s i : ℚ) : ℝ) ≤ ((106 / 100 : ℚ) : ℝ) from
          Rat.cast_le.mpr ht)
    exact hl.trans (by norm_num [beta, Degree8.b'])
  refine ⟨hmem, by simp [samples], ?_⟩
  have hu : semicircleCauchy beta x < samples s i :=
    (cauchy_upper x hx).trans_lt (by unfold samples; exact_mod_cast h.2.2.2)
  obtain ⟨hp, he⟩ := semicircleCauchy_rTransform beta_positive exterior hmem
  by_contra! ht
  have ht' : (x : ℝ) ≤ 1 / samples s i + semicircleAvgRTransform beta (samples s i) := by
    rw [show (1 : ℝ) / samples s i = (low rate s i : ℝ) by simp [samples]]
    rw [show (x : ℝ) = (low rate s i : ℝ) + (low Degree8.d s i : ℝ) from Rat.cast_add ..]
    exact add_le_add_right ht.le _
  exact hu.not_ge (he.symm.le.trans ((semicircleCauchy_strictAnti beta_positive).antitoneOn
    (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hp) ht'))

private lemma interpolate {s : ℤ} (hs : s = 1 ∨ s = -1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let g := gridInterp 64 (samples s) t
    g ∈ Set.Ioc 0 limit ∧ 1 / g ≤ cost rate (stereoTheta s t) ∧
      semicircleAvgRTransform beta g ≤ cost Degree8.d (stereoTheta s t) := by
  have hm (i : ℕ) (hi : i ≤ 64) := (node hs i hi).1
  have hc : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x => 1 / x) := by
    simpa only [zpow_neg_one, one_div] using (convexOn_zpow (𝕜 := ℝ) (-1))
  have h₁ := self_energy_gt_convex_interp_of_grid (m := 8) (gVals := samples) (δ := 0)
    (by decide : 0 < 64) (fun j => (rate j : ℝ)) hc hs (fun i hi => (hm i hi).1)
    (fun i hi => by
      rw [add_zero]
      exact (node hs i hi).2.1.trans_eq (low_eq rate hs i)) ht
  have h₂ := self_energy_gt_convex_interp_of_grid (m := 8) (gVals := samples) (δ := 0)
    (by decide : 0 < 64) (fun j => (Degree8.d j : ℝ))
    (convexOn_semicircleAvgRTransform beta_positive exterior) hs
    (fun i hi => Set.Ioc_subset_Icc_self (hm i hi))
    (fun i hi => by
      rw [add_zero]
      exact (node hs i hi).2.2.trans_eq (low_eq Degree8.d hs i)) ht
  rw [add_zero] at h₁ h₂
  refine ⟨?_, h₁, h₂⟩
  unfold gridInterp
  split
  · exact hm _ le_rfl
  next hlt =>
    have hn := mul_nonneg ht.1 (by positivity : (0 : ℝ) ≤ (64 : ℕ))
    have hi : ⌊t * (64 : ℕ)⌋₊ < 64 := (Nat.floor_lt hn).mpr (by push_cast; linarith)
    exact (convex_Ioc (0 : ℝ) limit) (hm _ hi.le) (hm _ hi)
      (sub_nonneg.mpr (Nat.lt_floor_add_one _).le) (sub_nonneg.mpr (Nat.floor_le hn))
      (by ring)

private lemma both (i : Base) :
    ∃ g ∈ Set.Ioc 0 limit, 1 / g ≤ 6 * Window.tariff i ∧
      semicircleAvgRTransform beta g ≤ shift i := by
  obtain ⟨s, t, hs, ht, ha⟩ := chart_cover i
  obtain ⟨hm, hp, he⟩ := interpolate hs ht
  refine ⟨_, hm, hp.trans_eq ?_, he.trans_eq ?_⟩
  · simp only [cost, rate, Window.tariff, Rat.cast_mul, Rat.cast_ofNat, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, chebT_apply, ha, Finset.mul_sum, mul_assoc]
  · simp only [cost, shift, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, chebT_apply, ha]

private lemma positive (i : Base) : 0 < 6 * Window.tariff i := by
  obtain ⟨_, hm, hp, _⟩ := both i
  exact (one_div_pos.mpr hm.1).trans_le hp

private def envelope : BaseFn :=
  ⟨fun i => 1 / (6 * Window.tariff i),
    continuous_const.div (by fun_prop) fun i => (positive i).ne'⟩

private lemma envelope_pos (i : Base) : 0 < envelope i := one_div_pos.mpr (positive i)

private lemma envelope_cauchy (i : Base) :
    2 * beta < 1 / envelope i + shift i ∧
      semicircleCauchy beta (1 / envelope i + shift i) ≤ envelope i := by
  obtain ⟨g, hm, hp, he⟩ := both i
  have hle : envelope i ≤ g := by
    change 1 / (6 * Window.tariff i) ≤ g
    rw [div_le_iff₀ (positive i), mul_comm]
    exact (div_le_iff₀ hm.1).mp hp
  have hi : envelope i ∈ Set.Ioc 0 limit := ⟨envelope_pos i, hle.trans hm.2⟩
  have hr := ((strictMonoOn_semicircleAvgRTransform beta_positive exterior).monotoneOn
    (Set.Ioc_subset_Icc_self hi) (Set.Ioc_subset_Icc_self hm) hle).trans he
  obtain ⟨hx, hy⟩ := semicircleCauchy_rTransform beta_positive exterior hi
  have hh := add_le_add_right hr (1 / envelope i)
  exact ⟨hx.trans_le hh, ((semicircleCauchy_strictAnti beta_positive).antitoneOn
    (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (hx.trans_le hh)) hh).trans_eq hy⟩

theorem cauchyTest : CauchyTest := by
  have ht : LineTest envelope := Window.lineTest_of_tariff envelope envelope_pos
    (fun i => by change 1 / (1 / (6 * Window.tariff i)) ≤ _; simp)
  exact ⟨envelope, fun i =>
    ⟨(axis_le_iff _).mpr ht i, envelope_pos i, envelope_cauchy i⟩⟩

end Scalar

/-! ## Consequences

The analytic comparison holds for every vector in the sign corner, including all
polynomial trials. For the scalar trace chosen by the path construction, the
identification of its moments with this representation uses open-word cancellation.
-/

theorem sourceBound_semiweight : SourceBound Degree8.b' semiweight :=
  source_of_cauchy Scalar.cauchyTest

/-- The optimized moment bound in the reduced representation. -/
theorem amalgamated_momentBound_semiweight (x : H) (hx : row6P x = x) :
    4 * budget semiweight.M⁻¹ (3 * ⟪row6P row5Vac, x⟫)
      (3 * ⟪reprOp edge row5Vac, x⟫) ≤ 6 * ⟪x, reprOp (pencil b₈ semiweight) x⟫ := by
  apply (optimize semiweight_moment_posDef _ _ _).mp
  intro a d
  refine le_trans ?_ (sourceBound_semiweight x hx a d)
  simp only [value, src, inner_add_left, real_inner_smul_left]
  exact le_of_eq (by ring)

theorem momentBound_semiweight_of_trialLaw (h : TrialLaw Degree8.b' semiweight) :
    MomentBound Degree8.b' semiweight :=
  moment_of_law semiweight_moment_posDef h sourceBound_semiweight

include ho in
theorem tree_trials_semiweight (L : OpenCombo) (hl : Trial Degree8.b' semiweight L)
    (a d : ℝ) :
    gain Degree8.b' semiweight L a d ≤ treeValue Realization.semiweightInv a d :=
  tree_trials_of_cauchy ho Scalar.cauchyTest L hl a d

include ho in
theorem momentBound_semiweight_of_openWord : MomentBound Degree8.b' semiweight :=
  moment_of_source ho sourceBound_semiweight

include ho in
theorem rows7To12_of_openWord_only : Bounds :=
  bounds_of_moment ho (momentBound_semiweight_of_openWord ho)

end Paley.FreeProb.Rows7To12MomentBoundDischargePush

end
