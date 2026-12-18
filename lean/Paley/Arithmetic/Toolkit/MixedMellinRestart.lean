/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.RestartExceptionClosure
import all Paley.Arithmetic.Toolkit.RestartExceptionClosure
import all Paley.Arithmetic.Toolkit.RankOneClassification
import all Paley.Arithmetic.Toolkit.MultiStepDilatedChains
import all Paley.Arithmetic.Toolkit.RankOneTransitions
import all Paley.Arithmetic.Toolkit.MovingBettiControl
import all Paley.Arithmetic.Toolkit.OrdinaryChains
import all Paley.Arithmetic.Toolkit.MixedOneUMellinOrdinary
import all Paley.Arithmetic.Toolkit.TwoUOrdinaryAndMixed
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Row5ThreeMellinClosure
import all Paley.Arithmetic.Row5PureCovariantMarginalClosure

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

/-!
# Mellin insertions and moving columns

Keep the expansion of the actual sheaf throughout a conference step.
Both first-degree Mellin axes on a point restart with a rank-two sheaf.
A translated Kummer line reduces to the opposite axis on a point.

For higher degrees, slide through dilation blocks or remove nested pairs.
Three reflected blocks have a direct trace bound. Rotate the shortest
block into the pointwise estimate to keep the exponential base at three.
The gap test is separate from these matrix identities. In particular,
two consecutive Mellin insertions separated only by a dilation gap fail
that test. The family in `three_mellin_restarts` passes it.

The separation proof tests both cuts of `wave62dNewWitness` against
their reversed matrices. This rules out semantic reductions as well
as syntactic ones. The same finite field detects the closing return.
-/

noncomputable section

namespace Paley.Arithmetic.AppendixAColumnL2

open AlgebraicGeometry WeilSheaf FiniteField Matrix
open TameCurveBound LegendreSheaf LegendreSymPower
open QuadraticGauss QuadraticKummer NecklaceMC NecklaceSealing
open AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2 AppendixATameFourier
open AppendixAMellinMulti AppendixAMellinStep AppendixAOrdinary
open Row5ExactFrozen Row5TwoUCollapse MellinOnlyPathClassification
open Row5OddInversionCovarianceClosure Row5EvenInversionAndPureCovariantClosure
open Row5MellinCommutationCollapsePush
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Paley.FreeProb.Row5DetRuleAndCenterComplete

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "E" => PadicAlgCl 2
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)
local notation "U" => confTorusOp K
local notation "T" y:max => ({0, 1, (y : K)} : Finset K)
local notation "Act" => fun π ↦ Spectral.pgl2Act (Quartet.permPGL (K := K) π)
local notation "B" => openPathNormBound
local notation "len" => wordComplexity
local notation "u" => OpenLetter.det DetLetter.confStep
local notation "d₀" => OpenLetter.det (DetLetter.mask true false)

section Geometry

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {ψ : AddChar K E} {hψ : ψ ≠ 1}
  {S Z : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
  {r t R n : ℕ} {v : Kˣ → ℝ} {ε : ℝ} {y : Kˣ}

/-- The Euler characteristic and the expansion over all extensions belong to F. -/
structure ExpandedMovingStage (ι : E →+* ℂ) {S : Finset K}
    (F : WeilSheaf K 2 (puncturedAffineLine K S)) (r : ℕ) (v : Kˣ → ℝ) (ε : ℝ) : Prop where
  profile : MovingProfile ι F r
  expansion : MovingExpansion F
  approx : torusL2 (movingTrace ι F - v) ≤ ε

theorem ExpandedMovingStage.stage (p : ExpandedMovingStage ι F r v ε) :
    MovingStage ι F r v ε :=
  ⟨p.profile.geom, p.profile.pure, p.profile.rank, p.approx⟩

/-- An arbitrary conference step preserves the expansion, including the two
constant twists that normalize the inverse Fourier partner. -/
theorem ExpandedMovingStage.step (hq : Fintype.card K % 4 = 1)
    (s : MovingStep ι hψ Z r t R) (p : ExpandedMovingStage ι s.input r v ε) :
    ExpandedMovingStage ι (movingOutput ι hψ s.raw) t (U *ᵥ v)
      (movingStepError K Z.card R t + ε) := by
  refine ⟨s.output, ?_, ?_⟩
  · have m := (RegularExpansion.masked p.expansion (Finset.empty_subset _)).1
    have hd := m.direct (isLisse_maskTwistOnPunctured _ _ _ s.profile.geom.1)
    have hg := RegularExpansion.of_direct s.lisse (hd.middle s.ft s.inv s.full)
    exact (hg.normalize _).normalize _
  refine (torusL2_step_sub_le (matOpNormLe_confTorusOp hq)
    (movingTrace ι s.input) _ _).trans ?_
  rw [one_mul]
  exact add_le_add (s.error hq) p.approx

/-- Exact dimension on the common open, with no assumption on the initial column. -/
theorem ExpandedMovingStage.betti (p : ExpandedMovingStage ι F r v ε)
    (hq : Fintype.card K % 4 = 1) (hr : 2 ≤ r) (x : Kˣ) :
    let A := cutColumn (kummerStart x) (kummerStart_stage ι hq x).geom.1
      (show _ ⊆ _ ∪ S from Finset.subset_union_left)
    let G := cutColumn F p.profile.geom.1
      (show _ ⊆ ({0, (x : K)} : Finset K) ∪ _ from Finset.subset_union_right)
    ∃ (ha : A.IsLisse) (hg : G.IsLisse),
      movingBetti A G ha hg = (((({0, (x : K)} : Finset K) ∪ S).card - 1 : ℕ) : ℝ) * r := by
  let k := kummerStart_stage ι hq x
  have hl : ({0, (x : K)} : Finset K) ⊆ {0, (x : K)} ∪ S := Finset.subset_union_left
  have ht : S ⊆ ({0, (x : K)} : Finset K) ∪ S := Finset.subset_union_right
  obtain ⟨g, w, a⟩ := columnSheaf_properties _ _ (covers_cut k.geom.1 hl) k.geom k.pure k.rank
  exact ⟨g.1, (p.profile.cut ht).geom.1, movingBetti_eq_of_profile
    (quadraticLine_cut_kummerStart x k.geom.1 hl) g.1 w a (p.profile.cut ht)
    (p.expansion.cut p.profile.geom.1 ht) hr⟩

theorem ExpandedMovingStage.pair (p : ExpandedMovingStage ι F r v ε)
    (hq : Fintype.card K % 4 = 1) (hr : 2 ≤ r) (x : Kˣ) :
    PairExit ι (prepCol Uᵀ x) v (1 / q) ε
      ((((({0, (x : K)} : Finset K) ∪ S).card - 1 : ℕ) : ℝ) * r * Real.sqrt q / N) := by
  rw [confTorusOp_transpose hq]
  refine .geometric (kummerStart_stage ι hq x) p.stage (by simp) (by omega) ?_
  obtain ⟨a, b, he⟩ := p.betti hq hr x
  exact ⟨a, b, by rw [he]⟩

/-- The old nonquadratic obstruction itself supplies a moving mark.
Keep that mark and run through the entire remaining list of gaps. -/
theorem BlockedAt.continue_chain (h : BlockedAt ι n v) (hq : Fintype.card K % 4 = 1)
    (hψ : ψ ≠ 1) {gs : List (List DetLetter)} (hg : ∀ g ∈ gs, IsMaskPermWord g) :
    ∃ y z : Kˣ, y ≠ 1 ∧ z ≠ 1 ∧ Act (restartPerm gs) (some (y : K)) = some (z : K) ∧
      MarkedApprox ι (n + gs.length) z (evalOpenPath K hq (chainPath gs) *ᵥ v) := by
  obtain ⟨_, f, s, ⟨y, G, hy, p, w, _, rfl⟩, hs, he⟩ := h
  have hr : 1 ≤ 2 * 3 ^ n := by exact Nat.succ_le_of_lt (by positivity)
  have ha : MarkedApprox ι n y v := ⟨_, s, .sheaf p w hr, hs, he⟩
  obtain ⟨z, hz, e, h⟩ := ha.chain hq hψ hy hg
  exact ⟨y, z, hy, hz, e, h⟩

end Geometry

section Insert

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {ψ : AddChar K E}
  {n : ℕ} {v : Kˣ → ℝ} {y z : Kˣ} {s : ℝ}

private lemma twist_column {F : WeilSheaf K 2 (puncturedAffineLine K (T y))}
    (p : MovingProfile ι F 2) (w : Restartable F) (hz : z = 1 ∨ z = y)
    (h : torusL2 (movingTrace ι F - v) ≤ 4 / Real.sqrt N) :
    ∃ G : WeilSheaf K 2 (puncturedAffineLine K (T y)), MovingProfile ι G 2 ∧ Restartable G ∧
      torusL2 (movingTrace ι G - transKummerVec K z * v) ≤ 4 / Real.sqrt N := by
  have hm : {(z : K)} ⊆ T y := by rcases hz with rfl | rfl <;> simp
  let G := maskTwistOnPunctured _ _ hm F
  refine ⟨G, ⟨isGeometricallyIrreducible_maskTwistOnPunctured _ _ hm p.geom,
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ hm p.pure,
    fun x ↦ (finrank_stalk_maskTwistOnPunctured _ _ hm F x).trans (p.rank x),
    ((Paired.regular w).masked hm).2.trans p.euler⟩, Paired.mask w _ hm, ?_⟩
  have he : movingTrace ι G = transKummerVec K z * movingTrace ι F := by
    ext x
    simp only [G, movingTrace, h_raw, Pi.mul_apply, transKummerVec]
    split_ifs <;> simp [map_traceFunction_maskTwistOnPunctured, mask]
  rw [he, ← mul_sub]
  refine le_trans ?_ h
  apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by positivity)
  rw [Pi.mul_apply, mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_quadraticChar_le_one _)

/-- Either point exit, including the stationary puncture, starts a rank-two
model for the first Mellin axis. The scalar accounts for the column normalization. -/
theorem mellin_point_stage (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (hz : z = 1 ∨ z = y) :
    ∃ F : WeilSheaf K 2 (puncturedAffineLine K (T y)), Restartable F ∧
      ExpandedMovingStage ι F 2 (transKummerVec K z * dilatedLegendreVec K z)
        (4 / Real.sqrt N) ∧
      torusL2 (Real.sqrt (N / q) • movingTrace ι F - prepCol (mellinOp K hq 1 0) z) ≤
        4 / Real.sqrt N := by
  obtain ⟨F, p, w, h⟩ := dilation_cost ι hq hz
  obtain ⟨G, a, b, e⟩ := twist_column p w hz h
  refine ⟨G, b, ⟨a, b.expansion, e⟩, ?_⟩
  have he : prepCol (mellinOp K hq 1 0) z =
      Real.sqrt (N / q) • (transKummerVec K z * dilatedLegendreVec K z) := by
    ext x
    have ht : Real.sqrt q ≠ 0 := by positivity
    rw [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, mul_left_comm, ← prepCol_conf_mask_conf hq,
      prepCol, prepCol, mellinOp_one_zero_apply_hadamard hq, AppendixASheaf.confTorusOp_apply hq,
      hadW, transKummerVec, ← mul_assoc (Real.sqrt q), mul_inv_cancel_left₀ ht]
    ring
  rw [he]
  exact cost_scale (by rw [abs_of_nonneg (by positivity)]; exact scale_le) e

/-- Conjugating by the first mask exchanges the axes. On the input point
this is a scalar, and on the output it is a twist of the same rank. -/
theorem axis_point_stage (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (hy : y ≠ 1) (hz : z = 1 ∨ z = y) {a b : ℕ} (hab : a + b = 1) :
    ∃ (F : WeilSheaf K 2 (puncturedAffineLine K (T y))) (c : ℝ),
      MovingProfile ι F 2 ∧ Restartable F ∧ |c| ≤ 1 ∧
      torusL2 (c • movingTrace ι F - prepCol (mellinOp K hq a b) z) ≤ 4 / Real.sqrt N := by
  obtain ⟨F, w, p, h⟩ := mellin_point_stage ι hq hz
  have hc : |Real.sqrt (N / q)| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact scale_le
  rcases (show a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨F, _, p.profile, w, hc, h⟩
  obtain ⟨t, G, _, ht, pg, wg, he⟩ := gap_data hq
    (not_mem_punctures_of_ne_one (val_ne_one_of_ne_one hy)) p.profile w
    (g := [.mask true false]) (by simp [IsMaskPermWord])
  simp only [gapPerm, pgl2Act_permPGL_one, Option.some.injEq] at ht
  subst t
  simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
    Matrix.mul_one] at he
  let D := maskMat K true false
  let d := maskVal K true false z
  have hd : |d| ≤ 1 := abs_maskVal_le_one _ _ _
  have hx : prepCol D z = d • prepCol 1 z := by
    ext x
    by_cases h : x = z <;> simp [D, d, maskMat, prepCol, h, mul_comm]
  refine ⟨G, d * Real.sqrt (N / q), pg, wg, ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans hd
  rw [mellinOp_zero_one_eq_d0_conj hq, prep_mul, hx, mulVec_smul, ← prep_mul,
    Matrix.mul_one, prep_mul, mul_smul, he]
  apply cost_scale hd
  rw [← mulVec_smul, ← mulVec_sub]
  exact (torusL2_mulVec_le (matOpNormLe_maskMat K true false) _).trans
    (by rw [one_mul]; exact h)

omit [Fact (ringChar K ≠ 2)] in
private lemma axis_norm (hq : Fintype.card K % 4 = 1) {a b : ℕ} (hab : a + b = 1) :
    Quartet.matOpNormLe (mellinOp K hq a b) 2 := by
  rcases (show a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [one_add_one_eq_two] using matOpNormLe_mellinOp_uncond (K := K) hq 1 0
  simpa [one_add_one_eq_two] using matOpNormLe_mellinOp_uncond (K := K) hq 0 1

/-- Either first-degree axis after a point costs one step. -/
theorem marked_mellin_point (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (hy : y ≠ 1) (hz : z = 1 ∨ z = y) (hs : |s| ≤ 1) {a b : ℕ} (hab : a + b = 1)
    (he : torusL2 (s • prepCol 1 z - v) ≤ restartCost K n) :
    MarkedApprox ι (n + 1) y (mellinOp K hq a b *ᵥ v) := by
  obtain ⟨F, c, p, w, hc, h⟩ := axis_point_stage ι hq hy hz hab
  refine ⟨_, s * c, .sheaf p w
    (le_mul_of_one_le_right (by decide) (one_le_pow₀ (by decide))),
    by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans hs, ?_⟩
  rw [mul_smul]
  refine (torusL2_step_sub_le (axis_norm hq hab) (s • prepCol 1 z) _ _).trans ?_
  rw [mulVec_smul, ← prep_mul, Matrix.mul_one]
  have he' := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)
  refine (add_le_add (cost_scale hs h) he').trans ?_
  have hb := base_cost (K := K) (n := n)
  unfold restartCost at hb ⊢
  rw [pow_succ]
  simp only [div_eq_mul_inv] at hb ⊢
  linarith [inv_nonneg.mpr (Real.sqrt_nonneg N)]

/-- On a translated Kummer line, slide across its defining conference
step, restart at the point on the opposite axis and apply the step back. -/
theorem marked_mellin_line (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (hy : y ≠ 1) (hz : z = 1 ∨ z = y) (hs : |s| ≤ 1) {a b : ℕ} (hab : a + b = 1)
    (he : torusL2 (s • transKummerVec K z - v) ≤ restartCost K n) :
    MarkedApprox ι (n + 2) y (mellinOp K hq a b *ᵥ v) := by
  obtain ⟨F, c, p, w, hc, h⟩ := axis_point_stage ι hq hy hz (a := b) (b := a) (by omega)
  obtain ⟨f, t, hf, ht, hk⟩ := marked_conference (n := n + 1) hq hψ hy p w
    (le_mul_of_one_le_right (by decide) (one_le_pow₀ (by decide)))
  have hl := cost_scale hs (torusL2_transKummerVec_sub_le hq z)
  rw [torusL2_sub_comm] at hl
  have hv := cost_add hl he
  refine ⟨f, s * (c * t), hf, ?_, ?_⟩
  · rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) ht).trans hc)).trans hs
  rw [mul_smul, mul_smul]
  refine (torusL2_step_sub_le (axis_norm hq hab) (s • prepCol U z) _ _).trans ?_
  rw [mulVec_smul, ← prep_mul, ← conf_mul_mellinOp hq, prep_mul]
  have hu := torusL2_step_sub_le (matOpNormLe_confTorusOp hq)
    (c • movingTrace ι F) (c • t • f) (prepCol (mellinOp K hq b a) z)
  rw [mulVec_smul, one_mul] at hu
  refine (add_le_add (cost_scale hs (hu.trans (add_le_add (cost_scale hc hk) h)))
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2))).trans ?_
  have hb := base_cost (K := K) (n := n)
  have hi := inv_card_bound (K := K)
  unfold restartCost at hb ⊢
  simp only [pow_succ, div_eq_mul_inv] at hb hi ⊢
  linarith [inv_nonneg.mpr (Real.sqrt_nonneg N)]

/-- No reinitialization hypothesis on the marked state is needed for a
transported block. This keeps the same witness for the entire prefix. -/
theorem MarkedApprox.transport (h : MarkedApprox ι n y v) (hq : Fintype.card K % 4 = 1)
    (a b : ℕ) (l : List DetLetter) (w : OpenPath) :
    ∃ (f : Kˣ → ℝ) (c : ℝ), MarkedState ι n y f ∧ |c| ≤ 1 ∧
      torusL2 (evalOpenPath K hq w *ᵥ (mellinOp K hq a b *ᵥ
        (evalOpenPath K hq (l.map .det) *ᵥ (c • f))) -
        evalOpenPath K hq w *ᵥ (mellinOp K hq a b *ᵥ
          (evalOpenPath K hq (l.map .det) *ᵥ v))) ≤
        B (w ++ [.mellin a b]) * restartCost K n := by
  obtain ⟨f, c, p, hc, he⟩ := h
  refine ⟨f, c, p, hc, ?_⟩
  have ht := torusL2_evalOpenPath_sub_le hq (w ++ [.mellin a b])
    (evalOpenPath K hq (l.map .det) *ᵥ (c • f)) (evalOpenPath K hq (l.map .det) *ᵥ v)
  rw [evalOpenPath_append, evalOpenPath, evalOpenPath, Matrix.mul_one,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub (evalOpenPath K hq (l.map .det))] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    ((torusL2_evalOpenPath_det_mulVec_le hq l _).trans he) (openPathNormBound_nonneg _))

end Insert

private lemma bound_ge_one (w : OpenPath) : 1 ≤ B w := by
  induction w with
  | nil => exact le_rfl
  | cons l w ih =>
    apply one_le_mul_of_one_le_of_one_le _ ih
    cases l with
    | det => exact le_rfl
    | ordinary d => simp [openLetterNormBound]
    | mellin a b =>
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos a)
        (by exact_mod_cast Nat.succ_pos b)

section OneStep

variable (hq : Fintype.card K % 4 = 1) {a b : OpenPath}
local notation "M" => evalOpenPath K hq
local notation "H" => mellinOp K hq 1 0

private lemma first_norm : Quartet.matOpNormLe H 2 := by
  simpa [one_add_one_eq_two] using matOpNormLe_mellinOp_uncond hq 1 0

private lemma ordinary_factor (ha : IsOrdinaryGap a) :
    ∃ f : Kˣ → ℝ, (∀ x, |f x| ≤ B a) ∧ M a = diagonal f * permTorusMat K (netPerm a) := by
  refine ⟨fun x ↦ ∑ y, M a x y, fun x ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    (AppendixAOrdinary.row hq _ ha x), ?_⟩
  ext x y
  rw [Matrix.diagonal_mul, permTorusMat_apply]
  split
  next he =>
    rw [mul_one, Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
    intro z _ hz
    by_contra h
    exact hz (Units.ext (Option.some.inj ((Spectral.pgl2Act_bijective _).injective
      ((AppendixAOrdinary.support hq _ ha x z h).trans he.symm))))
  next he =>
    rw [mul_zero]
    exact by_contra fun h ↦ he (AppendixAOrdinary.support hq _ ha x y h)

private lemma plain_diag (ha : IsOrdinaryGap a) (hp : netPerm a = 1) :
    ∃ f : Kˣ → ℝ, (∀ x, |f x| ≤ B a) ∧ M a = diagonal f := by
  obtain ⟨f, h, e⟩ := ordinary_factor hq ha
  exact ⟨f, h, by rw [e, hp, permTorusMat_one_eq, Matrix.mul_one]⟩

include hq in
private lemma perm_near (π : Equiv.Perm (Fin 3)) :
    ∃ i j, Near (permTorusMat K π * U)
      (maskMat K i j * (U * (maskMat K i j * permTorusMat K π))) 39 := by
  have aux {π : Equiv.Perm (Fin 3)} {i j : Bool} {n : ℕ} (hn : n ≤ 13)
      (s : CollapseSteps n [.perm π, .confStep]
        [.mask i j, .confStep, .mask i j, .perm π]) :
      ∃ i j, Near (permTorusMat K π * U)
        (maskMat K i j * (U * (maskMat K i j * permTorusMat K π))) 39 := by
    refine ⟨i, j, ?_⟩
    have h := remBound_of_collapseSteps hq s
    have he : 3 * (n : ℝ) ≤ 39 := by exact_mod_cast (show 3 * n ≤ 39 by omega)
    simpa only [Near, List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
      Matrix.mul_one] using h.mono he
  rcases Row5AllSingleUClosed.perm_cases π with rfl | rfl | rfl | rfl | rfl | rfl
  · exact aux (by decide) steps_one
  · exact aux (by decide) steps_Rj
  · exact aux (by decide) steps_Rr
  · exact aux (by decide) steps_RjRr
  · exact aux (by decide) steps_RrRj
  · exact aux (by decide) steps_Rx

private lemma scaled_hadamard {f g : Kˣ → ℝ} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hf : ∀ z, |f z| ≤ x) (hg : ∀ z, |g z| ≤ y) :
    |(H * diagonal f * U * diagonal g).trace| ≤ x * y * (2 * N / Real.sqrt q) := by
  have aux {v : Kˣ → ℝ} {c : ℝ} (hc : 0 < c) (h : ∀ z, |v z| ≤ c) (z : Kˣ) :
      |(c⁻¹ • v) z| ≤ 1 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < c⁻¹),
      inv_mul_le_iff₀ hc, mul_one]
    exact h z
  have ht := abs_trace_mellin_one_zero_diag_conf_diag_le hq (aux hx hf) (aux hy hg)
  rw [diagonal_smul, diagonal_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < x⁻¹), abs_of_pos (by positivity : 0 < y⁻¹),
    inv_mul_le_iff₀ hy, inv_mul_le_iff₀ hx, ← mul_assoc] at ht
  exact ht

/-- One conference step and a first Mellin letter. Both ordinary gaps may
contain any number of insertions of arbitrary degrees. Only their joint
permutation matters. The transported permutation costs at most 39. -/
theorem abs_trace_first_one_conf (ha : IsOrdinaryGap a) (hb : IsOrdinaryGap b)
    (hp : netPerm a * netPerm b = 1) :
    |(H * (M a * U * M b)).trace / N| ≤ 80 * (B a * B b) / Real.sqrt q := by
  obtain ⟨f, hf, e⟩ := ordinary_factor hq ha
  obtain ⟨i, j, hn⟩ := perm_near hq (netPerm a)
  let l : List DetLetter := [.mask i j, .perm (netPerm a)]
  have hl : IsOrdinaryGap (l.map .det ++ b) :=
    gap_append (gap_det (by simp [l, IsMaskPermWord])) hb
  obtain ⟨g, hg, he⟩ := plain_diag hq hl (by simpa [l, netPerm] using hp)
  rw [bound_append, openPathNormBound_map_det, one_mul] at hg
  simp only [l, List.map_cons, List.map_nil, evalOpenPath_append, evalOpenPath, evalOpenLetter,
    evalDetLetter, Matrix.mul_one] at he
  have hx := lt_of_lt_of_le zero_lt_one (bound_ge_one a)
  have hy := lt_of_lt_of_le zero_lt_one (bound_ge_one b)
  have hd := Quartet.matOpNormLe_diagonal hx.le hf
  have ht := NonRetainedDetSheafPush.abs_trace_sub_le_of_near
    (((hn.mul_left hd).mul_right (matOpNormLe_evalOpenPath_uncond hq b)).mul_left
      (first_norm hq))
  rw [e, Matrix.mul_assoc (diagonal f)]
  have hs : ∀ x, |(f * maskVal K i j) x| ≤ B a := by
    intro x
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (Row5ResidualSingleMellin.abs_maskVal_le_one _ _ _)).trans (hf x)
  have hv := scaled_hadamard hq hx hy hs hg
  rw [Matrix.mul_assoc (diagonal f) (maskMat K i j * _), Matrix.mul_assoc (maskMat K i j),
    Matrix.mul_assoc U, he, ← Matrix.mul_assoc (diagonal f) (maskMat K i j), maskMat,
    diagonal_mul_diagonal] at ht
  simp only [Matrix.mul_assoc] at hv
  rw [abs_div, Nat.abs_cast]
  have hu := sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ht)
  refine (div_le_div_of_nonneg_right hu (by positivity)).trans ?_
  simp only [add_div]
  have hk := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (B a * 39 * B b))
    (by positivity) (sqrt_card_le_card_units hq)
  have ht' := div_le_div_of_nonneg_right hv (show 0 ≤ N by positivity)
  rw [show B a * B b * (2 * N / Real.sqrt q) / N = 2 * (B a * B b) / Real.sqrt q by
    field_simp] at ht'
  simp only [div_eq_mul_inv] at ht' hk ⊢
  exact (add_le_add hk ht').trans_eq (by ring)

end OneStep

section ShortPaths

local notation "m" => OpenLetter.mellin 1 0
variable (hq : Fintype.card K % 4 = 1) {w v : OpenPath}
local notation "H" => mellinOp K hq 1 0
local notation "M" => evalOpenPath K hq

private lemma first_entry (x y : Kˣ) : |H x y| ≤ 2 / Real.sqrt q := by
  rw [mellinOp_one_zero_apply_hadamard hq, AppendixASheaf.confTorusOp_apply hq,
    ← mul_assoc, mul_inv_cancel_left₀ (by positivity : Real.sqrt q ≠ 0),
    hadW, conf_d0_conf_apply hq, abs_mul, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_of_le_one_left (by positivity) (abs_quadraticChar_le_one _)).trans ?_
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
    (abs_quadraticChar_le_one _)).trans (abs_torusVertexV_le_two hq _)) (by positivity)

theorem abs_trace_first_ordinary (hw : IsOrdinaryGap w) :
    |(H * M w).trace / N| ≤ 2 * B w / Real.sqrt q := by
  rw [Matrix.trace_mul_comm, abs_div, Nat.abs_cast, Matrix.trace]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  calc
    _ ≤ (∑ _x : Kˣ, B w * (2 / Real.sqrt q)) / N := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity)
      intro x _
      rw [diag_apply, Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (AppendixAOrdinary.row hq _ hw x)
        (by positivity : 0 ≤ 2 / Real.sqrt q))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (first_entry hq y x) (abs_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (by positivity : N ≠ 0)]
      ring

private def confBit : OpenLetter → Bool
  | .det .confStep => true
  | _ => false

private def inactive (w : OpenPath) : Prop :=
  ∀ a b, OpenLetter.mellin a b ∈ w → a = 0 ∧ b = 0

private def light (w : OpenPath) : Prop :=
  inactive w ∧ (w.countP confBit = 0 ∨ w.countP confBit = 1 ∧ netPerm w = 1)

private lemma net_prod (x y : OpenPath) : netPerm (x ++ y) = netPerm x * netPerm y := by
  simp [netPerm]

private lemma light_rotate {x y : OpenPath} (h : light (x ++ y)) : light (y ++ x) := by
  simp only [light, inactive, List.mem_append, List.countP_append, net_prod] at h ⊢
  rw [add_comm, mul_eq_one_comm]
  exact ⟨fun a b h' ↦ h.1 a b h'.symm, h.2⟩

private lemma light_mask (h : light w) : light (w ++ [d₀]) := by
  simpa [light, inactive, confBit, net_prod, show netPerm [d₀] = 1 by simp [netPerm]] using h

private lemma inactive_plain (h : inactive w) (hc : w.countP confBit = 0) :
    ∃ l : OpenPath, IsOrdinaryGap l ∧ B l = B w ∧ netPerm l = netPerm w ∧ M w = M l := by
  induction w with
  | nil => exact ⟨[], by simp [IsOrdinaryGap], rfl, rfl, rfl⟩
  | cons s w ih =>
    have ht := List.countP_eq_zero.mp hc
    obtain ⟨l, hl, hb, hp, he⟩ := ih (fun a b ha ↦ h a b (List.mem_cons_of_mem _ ha))
      (List.countP_eq_zero.mpr fun x hx ↦ ht x (List.mem_cons_of_mem _ hx))
    by_cases hs : IsOrdinaryGap [s]
    · refine ⟨[s] ++ l, gap_append hs hl, ?_, ?_, ?_⟩
      all_goals
        first
        | rw [bound_append, hb, ← bound_append]; rfl
        | rw [net_prod, hp, ← net_prod]; rfl
        | simp only [List.singleton_append, evalOpenPath, he]
    have hm : s = .mellin 0 0 := by
      cases s with
      | mellin a b =>
        obtain ⟨rfl, rfl⟩ := h a b List.mem_cons_self
        rfl
      | ordinary => simp [IsOrdinaryGap] at hs
      | det d =>
        have := ht _ List.mem_cons_self
        cases d <;> simp_all [IsOrdinaryGap, confBit]
    subst s
    refine ⟨l, hl, ?_, ?_, ?_⟩
    · simpa [openPathNormBound, openLetterNormBound] using hb
    · simpa [netPerm] using hp
    rw [evalOpenPath, evalOpenLetter, zero_op hq, Matrix.one_mul, he]

private lemma light_trace (h : light w) :
    |(H * M w).trace / N| ≤ 80 * B w / Real.sqrt q := by
  rcases h with ⟨h, hc | ⟨hc, hp⟩⟩
  · obtain ⟨l, hl, hb, _, he⟩ := inactive_plain hq h hc
    rw [he, ← hb]
    refine (abs_trace_first_ordinary hq hl).trans ?_
    have := openPathNormBound_nonneg l
    gcongr
    norm_num
  obtain ⟨x, hx, he⟩ := List.countP_pos_iff.mp (show 0 < w.countP confBit by omega)
  have : x = u := by
    cases x with
    | det d => cases d <;> simp_all [confBit]
    | _ => contradiction
  subst x
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
  simp only [List.countP_append, List.countP_cons_of_pos he] at hc
  obtain ⟨l, hl, hf, h₁, e₁⟩ := inactive_plain (w := a) hq
    (fun i j hi ↦ h i j (List.mem_append_left _ hi)) (by omega)
  obtain ⟨k, hk, hg, h₂, e₂⟩ := inactive_plain (w := b) hq
    (fun i j hi ↦ h i j (List.mem_append_right _ (List.mem_cons_of_mem _ hi))) (by omega)
  have hm : netPerm l * netPerm k = 1 := by rw [h₁, h₂]; simpa [netPerm] using hp
  rw [evalOpenPath_append, evalOpenPath, evalOpenLetter, evalDetLetter, e₁, e₂,
    ← Matrix.mul_assoc (M l), bound_append, show B (u :: b) = B b by
      simp [openPathNormBound, openLetterNormBound], ← hf, ← hg]
  exact abs_trace_first_one_conf hq hl hk hm

end ShortPaths

section Detection

open Row5ResidualSingleMellin

variable {v w a b : OpenPath}

private lemma mixed_cost (h : MixedGap w) : 2 ≤ B w ∧ IsOrdinaryGap w := by
  cases h with
  | @single s g k hs hg hk =>
    refine ⟨?_, gap_append (gap_append (gap_det hg) (by simp [IsOrdinaryGap])) (gap_det hk)⟩
    rw [bound_append, bound_append, openPathNormBound_map_det, openPathNormBound_map_det,
      one_mul, mul_one]
    have : 2 ≤ (s : ℝ) + 1 := by exact_mod_cast (show 2 ≤ s + 1 by omega)
    simpa [openPathNormBound, openLetterNormBound] using this
  | @pair s t g k l hs hg hk hl =>
    refine ⟨?_, gap_append (gap_det hg) (two_gap hk hl)⟩
    rw [bound_append, openPathNormBound_map_det, one_mul, two_bound]
    have : 1 ≤ (s : ℝ) + t := by exact_mod_cast (show 1 ≤ s + t by omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) t]

private lemma plain_stats (h : IsOrdinaryGap w) :
    inactive w ∧ w.countP confBit = 0 := by
  constructor
  · intro i j hi
    exact False.elim (h _ hi)
  apply List.countP_eq_zero.mpr
  intro l hl
  have he := h _ hl
  cases l with
  | det d => cases d <;> simp_all [confBit]
  | _ => simp_all [confBit]

private lemma masks_stats {g : List DetLetter} (h : (splitMasks g).2 = []) :
    IsOrdinaryGap (g.map .det) ∧ netPerm (g.map .det) = 1 := by
  induction g with
  | nil => exact ⟨by simp [IsOrdinaryGap], rfl⟩
  | cons l g ih =>
    cases l with
    | mask i j =>
      obtain ⟨hg, hp⟩ := ih h
      exact ⟨gap_append
          (by simp [IsOrdinaryGap] : IsOrdinaryGap [.det (.mask i j)]) hg,
        by simpa [netPerm] using hp⟩
    | _ => simp [splitMasks] at h

private lemma joint_stats (ha : IsOrdinaryGap a) (hb : IsOrdinaryGap b)
    (hp : netPerm a = 1) (hr : netPerm b = 1) :
    light (a ++ [u] ++ b) := by
  obtain ⟨hi, hx⟩ := plain_stats ha
  obtain ⟨hj, hy⟩ := plain_stats hb
  refine ⟨?_, .inr ?_⟩
  · simp only [inactive, List.mem_append, List.mem_singleton] at *
    grind
  rw [List.countP_append, List.countP_append, hx, hy, net_prod, net_prod, hp, hr]
  simp [netPerm, List.countP_cons, confBit]

private lemma mixed_stats (h : MixedGap w ∨ ∃ c, OneUMixedGap c w) : 2 ≤ B w ∧ light w := by
  rcases h with hm | ⟨c, h⟩
  · obtain ⟨hb, hg⟩ := mixed_cost hm
    exact ⟨hb, (plain_stats hg).1, .inl (plain_stats hg).2⟩
  cases h with
  | @left v g i j hv hp hk =>
    obtain ⟨hl, he⟩ := masks_stats (g := g) (by rw [hk])
    refine ⟨?_, joint_stats hl (mixed_cost hv).2 he hp⟩
    simpa only [bound_append, openPathNormBound_map_det,
      show B [u] = 1 by simp [openPathNormBound, openLetterNormBound],
      one_mul] using (mixed_cost hv).1
  | @right v g i j hv hp hk =>
    obtain ⟨hl, he⟩ := masks_stats (g := g) (by rw [hk])
    refine ⟨?_, joint_stats (mixed_cost hv).2 hl hp he⟩
    simpa only [bound_append, openPathNormBound_map_det,
      show B [u] = 1 by simp [openPathNormBound, openLetterNormBound],
      mul_one] using (mixed_cost hv).1

private lemma zero_indices {i j : ℕ} (h : B [.mellin i j] ≤ 1) : i = 0 ∧ j = 0 := by
  change ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * 1 ≤ 1 at h
  rw [mul_one] at h
  have : (i + 1) * (j + 1) ≤ 1 := by exact_mod_cast h
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul] at this
  omega

private lemma prepend_zero (h : light w) : light (.mellin 0 0 :: w) := by
  refine ⟨?_, ?_⟩
  · intro i j hi
    rcases List.mem_cons.mp hi with he | he
    · simpa using he
    exact h.1 i j he
  simpa [netPerm, confBit] using h.2

-- Even zero-degree Mellin letters are legal in a reduction target.
private lemma mixed_light (h : MixedTerminal w) (hb : B w = 2) : light w := by
  have strip {x y : OpenPath} (hx : 2 ≤ B x) (he : B x * B y = 2) : B y ≤ 1 := by
    nlinarith [bound_ge_one y]
  cases h with
  | @single i j v hv =>
    obtain ⟨hx, hl⟩ := mixed_stats hv
    have he : B [.mellin i j] * B v = 2 := by rw [← bound_append]; exact hb
    obtain ⟨rfl, rfl⟩ := zero_indices (strip hx ((mul_comm _ _).trans he))
    exact prepend_zero hl
  | @pair i j k l v hv =>
    obtain ⟨hx, hl⟩ := mixed_stats hv
    have hp : 2 ≤ B ([.mellin i j] ++ v) := by
      rw [bound_append]
      exact hx.trans (le_mul_of_one_le_left (openPathNormBound_nonneg _) (bound_ge_one _))
    rw [bound_append] at hb
    obtain ⟨rfl, rfl⟩ := zero_indices (strip hp hb)
    rw [bound_append] at hb
    rw [show B [.mellin 0 0] = 1 by norm_num [openPathNormBound, openLetterNormBound],
      mul_one] at hb
    obtain ⟨rfl, rfl⟩ := zero_indices (strip hx ((mul_comm _ _).trans hb))
    exact light_rotate (x := [.mellin 0 0]) (y := .mellin 0 0 :: v)
      (prepend_zero (prepend_zero hl))

private def onlyMellin (w : OpenPath) : Prop :=
  ∀ l ∈ w, l = .ordinary 0 ∨ ∃ i j, l = .mellin i j

private lemma free_letters (h : len w = 0) :
    onlyMellin w ∧ inactive w ∧ w.countP confBit = 0 := by
  have H (l : OpenLetter) (hl : l ∈ w) : l = .ordinary 0 ∨ l = .mellin 0 0 := by
    obtain ⟨x, y, rfl⟩ := List.append_of_mem hl
    rw [wordComplexity_append, wordComplexity_cons] at h
    cases l with
    | det => simp [OpenLetter.complexity] at h
    | ordinary => simp_all [OpenLetter.complexity]
    | mellin =>
      simp only [OpenLetter.complexity] at h
      split_ifs at h <;> simp <;> omega
  refine ⟨fun l hl ↦ (H l hl).imp_right fun e ↦ ⟨0, 0, e⟩, ?_,
    List.countP_eq_zero.mpr fun l hl ↦ ?_⟩
  · intro i j hi
    simpa using H _ hi
  rcases H _ hl with rfl | rfl <;> simp [confBit]

private lemma short_target (hb : B w = 2) (hc : len w ≤ 2) : light w ∨ onlyMellin w := by
  obtain ⟨l, hl, hn⟩ : ∃ l ∈ w, openLetterNormBound l ≠ 1 := by
    by_contra! he
    have : B w = 1 := List.prod_eq_one fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact he _ hx
    linarith
  have h₂ : 2 ≤ l.complexity := by
    cases l with
    | det => exact False.elim (hn rfl)
    | ordinary d =>
      by_contra! h
      simp [OpenLetter.complexity] at h
      simp [openLetterNormBound, max_eq_right (show d ≤ 1 by omega)] at hn
    | mellin i j =>
      have : i ≠ 0 ∨ j ≠ 0 := by
        by_contra! h
        simp [openLetterNormBound, h] at hn
      simp only [OpenLetter.complexity]
      split_ifs <;> omega
  obtain ⟨x, y, rfl⟩ := List.append_of_mem hl
  rw [wordComplexity_append, wordComplexity_cons] at hc
  obtain ⟨hx, hi, h₁⟩ := free_letters (w := x) (by omega)
  obtain ⟨hy, hj, h₃⟩ := free_letters (w := y) (by omega)
  cases l with
  | det => contradiction
  | ordinary =>
    left
    refine ⟨?_, .inl (by simp [confBit, h₁, h₃])⟩
    intro i j hm
    simp at hm
    exact hm.elim (hi i j) (hj i j)
  | mellin i j =>
    right
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hx _ h
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr ⟨_, _, rfl⟩
    exact hy _ h

end Detection

section Test

local notation "m" => OpenLetter.mellin 1 0

/-- A Mellin insertion followed by the first mask. -/
def wave62dNewWitness : OpenPath := [m, d₀]

private def candidate (w : OpenPath) : Prop := w = [m, d₀] ∨ w = [d₀, m]

private lemma test_field :
    ∃ (k : Type) (_ : Field k) (_ : Fintype k) (_ : DecidableEq k),
      Fintype.card k % 4 = 1 ∧ Fintype.card k = 5 ^ 28 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let k := GaloisField 5 28
  let : Fintype k := Fintype.ofFinite _
  have he : Fintype.card k = 5 ^ 28 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 _ (by decide)]
  exact ⟨k, inferInstance, inferInstance, inferInstance, by rw [he]; decide, he⟩

variable {w v : OpenPath} (hq : Fintype.card K % 4 = 1)
local notation "H" => mellinOp K hq 1 0
local notation "D" => maskMat K true false
local notation "M" => evalOpenPath K hq

private lemma mellin_cov (h : onlyMellin w) : Cov false false (M w) := by
  induction w with
  | nil => exact cov_path (w := []) hq (by simp)
  | cons l w ih =>
    have ht := ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha)
    rcases h _ List.mem_cons_self with rfl | ⟨i, j, rfl⟩
    · have hd : ordinaryOp K 0 = 1 := by simp [ordinaryOp]
      rw [evalOpenPath, evalOpenLetter, hd, Matrix.one_mul]
      exact ht
    exact (cov_letter (s := .mellin i j) hq trivial).mul ht

private lemma test_small (h : light v ∨ onlyMellin v) (hb : B v = 2) :
    |(D * H * M v).trace / N| ≤ 160 / Real.sqrt q ∧
      |(H * D * M v).trace / N| ≤ 160 / Real.sqrt q := by
  rcases h with h | h
  · have hl := light_trace hq (light_mask h)
    have hr := light_trace hq (light_rotate (light_mask h))
    rw [Matrix.mul_assoc D, Matrix.trace_mul_comm, Matrix.mul_assoc H, Matrix.mul_assoc H]
    norm_num only [evalOpenPath_append, evalOpenPath, evalOpenLetter, evalDetLetter,
      Matrix.mul_one, bound_append,
      show B [d₀] = 1 by simp [openPathNormBound, openLetterNormBound],
      hb, mul_one, one_mul] at hl hr
    exact ⟨hl, hr⟩
  have hc : Cov false false H := cov_letter (s := m) hq trivial
  have hv := mellin_cov hq h
  rw [Matrix.mul_assoc D, Matrix.mul_assoc H, Matrix.trace_mul_comm H, Matrix.mul_assoc D,
    trace_mask_d0_mul_dilCov_eq_zero hq (hc.mul hv) rfl,
    trace_mask_d0_mul_dilCov_eq_zero hq (hv.mul hc) rfl]
  simp only [zero_div, abs_zero, and_self]
  positivity

private lemma test_gap {A X Y : Matrix Kˣ Kˣ ℝ} (hn : Near X Y (374 * (3 : ℝ) ^ 2 * 2))
    (ha : Quartet.matOpNormLe A 2) (he : (A * X).trace = (H * H).trace)
    (hy : |(A * Y).trace / N| ≤ 160 / Real.sqrt q) (hc : Fintype.card K = 5 ^ 28) : False := by
  have hd := NonRetainedDetSheafPush.abs_trace_sub_le_of_near (hn.mul_left ha)
  rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : 0 < N)] at hy
  have ht := (sub_le_iff_le_add.mp ((le_abs_self _).trans hd)).trans
    (add_le_add le_rfl ((le_abs_self _).trans hy))
  rw [he, trace_mellinOp_one_zero_sq hq, card_units_real hq, hc, Nat.cast_pow, Nat.cast_ofNat,
    show Real.sqrt ((5 : ℝ) ^ 28) = 5 ^ 14 by
      rw [show 28 = 14 * 2 by rfl, pow_mul, Real.sqrt_sq (by positivity)]] at ht
  norm_num at ht

-- The shortening and mixed terminals are semantic. Test both cyclic cuts
-- against the reversed matrix, whose pairing with the original is macroscopic.
private lemma reject_target (h : candidate w) (s : MixedReduction w v)
    (ht : light v ∨ onlyMellin v) : False := by
  obtain ⟨k, _, _, _, hk, hc⟩ := test_field
  have hb : B w = 2 := by
    rcases h with rfl | rfl <;> norm_num [openPathNormBound, openLetterNormBound]
  have hl : len w = 3 := by rcases h with rfl | rfl <;> rfl
  have hn := s.2 k hk
  rw [hb, hl, Nat.cast_ofNat] at hn
  obtain ⟨ha, hr⟩ := test_small hk ht (s.1.trans hb)
  have hd := matOpNormLe_maskMat k true false
  rcases h with rfl | rfl
  · refine test_gap hk hn (by simpa using Quartet.matOpNormLe_mul hd (first_norm hk)) ?_ ha hc
    simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one,
      ← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, maskMat_d0_mul_self,
      Matrix.one_mul]
  refine test_gap hk hn (by simpa using Quartet.matOpNormLe_mul (first_norm hk) hd) ?_ hr hc
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (maskMat k true false), maskMat_d0_mul_self, Matrix.one_mul]

end Test

section Separation

local notation "m" => OpenLetter.mellin 1 0
variable {w v a b : OpenPath}

private lemma candidate_rotate (h : candidate (a ++ b)) : candidate (b ++ a) := by
  simp only [candidate, List.append_eq_cons_iff, List.singleton_eq_append_iff] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨_, rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩) |
    (⟨rfl, rfl⟩ | ⟨_, rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩) <;> simp [candidate]

private lemma no_first (h : IsOrdinaryGap w) : m ∉ w := fun he ↦ h m he

private lemma no_first_chain (gs : List (List DetLetter)) : m ∉ chainPath gs := by
  induction gs with
  | nil => simp [chainPath]
  | cons g gs ih => simp [chainPath, ih]

private lemma ordinary_no_first (h : IsClosedOrdinaryPath w) : m ∉ w := by
  have red {x y : OpenPath} (hr : OrdinaryReduction x y) : m ∈ x ↔ m ∈ y := by
    induction hr <;> simp_all
  obtain ⟨x, y, rfl, v, hr, i, j, rfl, ht⟩ := h
  have hn : m ∉ j ++ i := by
    generalize j ++ i = l at ht ⊢
    cases ht with
    | fixed ha => exact no_first ha
    | single ha hb => simp [no_first ha, no_first hb]
    | pair _ ha hb => exact no_first (two_gap ha hb)
  simp only [List.mem_append] at hn ⊢
  intro h
  exact hn (List.mem_append.mp ((red hr).mp (List.mem_append.mpr h.symm))).symm

private lemma candidate_data (h : candidate (a ++ b)) :
    netPerm (b ++ (correction a).map .det) = 1 ∧
      (m ∈ b ++ (correction a).map .det ∨ B (b ++ (correction a).map .det) = 1) := by
  simp only [candidate, List.append_eq_cons_iff, List.singleton_eq_append_iff] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨_, rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩) |
    (⟨rfl, rfl⟩ | ⟨_, rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩) <;>
    simp [correction, netPerm, parity, invBit, openPathNormBound, openLetterNormBound]

private lemma candidate_mixed (h : candidate w) (hw : ClosedMixedPath w) : False := by
  obtain ⟨x, y, rfl, v, hs, a, b, rfl, ht⟩ := hw
  have hc := candidate_rotate h
  have hb : B (b ++ a) = 2 := by
    rw [bound_append, mul_comm, ← bound_append, hs.1]
    generalize y ++ x = l at hc ⊢
    rcases hc with rfl | rfl <;> norm_num [openPathNormBound, openLetterNormBound]
  exact reject_target hc hs (.inl (light_rotate (mixed_light ht hb)))

private lemma old_exclusion (hw : RestartClosed w) : ¬ candidate w := by
  induction hw
  case rotate _ ih => exact fun h ↦ ih (candidate_rotate h)
  all_goals
    intro h
    have hem := (show ∀ x, candidate x → m ∈ x from by
      rintro x (rfl | rfl) <;> simp) _ h
  case marked ha _ _ => exact (List.mem_append.mp hem).elim (no_first ha) (no_first_chain _)
  case sheaf ha _ => exact (List.mem_append.mp hem).elim (no_first ha) (no_first_chain _)
  case ordinary ho => exact ordinary_no_first ho hem
  case mixed hm => exact candidate_mixed h hm
  case shorten w v s hl _ _ =>
    have hb : B w = 2 := by
      rcases h with rfl | rfl <;> norm_num [openPathNormBound, openLetterNormBound]
    have he : len w = 3 := by rcases h with rfl | rfl <;> rfl
    exact reject_target h s (short_target (s.1.trans hb) (by omega))
  case convolution _ hg =>
    obtain ⟨hp, he⟩ := candidate_data h
    rcases hg with hg | hg | ⟨_, hn⟩
    · obtain ⟨hb, ha⟩ := mixed_cost hg
      exact he.elim (no_first ha) (by intro; linarith)
    · obtain ⟨hb, hi, _⟩ := mixed_stats (.inr hg)
      exact he.elim (fun e ↦ by have := hi 1 0 e; simp at this) (by intro; linarith)
    exact hn hp
  case reflected w hr =>
    obtain ⟨x, y, he, _⟩ := hr
    have : OpenLetter.det (.perm permRr) ∈ w := by simp [he]
    rcases h with rfl | rfl <;> simp at this
  case axis ha => rcases ha with rfl | rfl <;> simp [candidate] at h
  case drop n g k x y _ _ _ _ =>
    have ht : u ∈ x ++ [u] ++ g ++ [u] ++ y := by simp
    have he : ∀ v, candidate v → u ∉ v := by rintro v (rfl | rfl) <;> simp
    exact he _ h ht

theorem wave62dNewWitness_not_restartClosed : ¬ RestartClosed wave62dNewWitness :=
  fun h ↦ old_exclusion h (.inl rfl)

end Separation

section Three

open Row5PureCovariantMarginalClosure Row5ThreeMellinClosurePush

variable (hq : Fintype.card K % 4 = 1) {p r s : OpenPath}

/-- A block of arbitrary Mellin letters, conference steps, first masks and
inversions, with the indicated inversion parity and no residual character. -/
def MellinBlock (i : Bool) (w : OpenPath) : Prop :=
  (∀ l ∈ w, IsOddInvDilationLetter l) ∧ parity invBit w = i ∧ parity charBit w = false

-- Charge each conference phase to its own letter. The factor for the number
-- of summands uses the Mellin degree alone.
include hq in
omit [DecidableEq K] in
private lemma row_model [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
    (w : OpenPath) (x : Kˣ) (hx : x ≠ 1) :
    ‖modelRow ι w x‖ ≤ 2 * 10 ^ len w / Real.sqrt q := by
  let ps := effectivePairs w
  let d := Row5PureCovariantMarginalClosure.degree ps
  let j := (phaseDegree w).natAbs
  have hs : d + j ≤ len w := size_control w
  have hj : 2 + (j : ℝ) ≤ 2 * 10 ^ j := by
    have : j + 1 ≤ 10 ^ j := Nat.lt_pow_self (by decide)
    exact_mod_cast (show 2 + j ≤ 2 * 10 ^ j by omega)
  let C := (2 + (j : ℝ)) * 5 ^ d / Real.sqrt q
  have aux (l : List Pair) (h : ∀ a ∈ l, a ∈ expansion ps) :
      ‖(l.map (fun a ↦ modelTerms ι w a x)).sum‖ ≤ l.length * C := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul,
        add_comm (_ * C)]
      refine (norm_add_le ..).trans (add_le_add ?_
        (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)))
      refine (virtual_bound ι (phaseDegree w) hq a.1 a.2 x hx).trans ?_
      unfold C j
      gcongr
      · norm_num
      exact degree_bound ps _ (h _ List.mem_cons_self)
  have hl : ((expansion ps).length : ℝ) ≤ 2 ^ d := by exact_mod_cast expansion_length ps
  refine (aux _ fun _ h ↦ h).trans ((mul_le_mul_of_nonneg_right hl
    (by unfold C; positivity)).trans ?_)
  unfold C
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (2 : ℝ) ^ d * (2 * 10 ^ j * 5 ^ d) := by gcongr
    _ = 2 * 10 ^ (d + j) := by
      rw [pow_add, show (10 : ℝ) ^ d = 2 ^ d * 5 ^ d by rw [← mul_pow]; norm_num]
      ring
    _ ≤ 2 * 10 ^ len w := by gcongr; norm_num

/-- Off the identity, the pointwise cost of a whole block is at most ten
per letter. In particular we can pay it on the shortest of three blocks. -/
theorem mellin_block_off_one (hs : ∀ l ∈ s, IsOddInvDilationLetter l) (x : Kˣ) (hx : x ≠ 1) :
    |evalOpenPath K hq s 1 x| ≤ 10 * 10 ^ len s / Real.sqrt q := by
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  refine (norm_le_norm_sub_add _ (modelRow ι s x)).trans
    ((add_le_add (rowApprox ι hq hs x) (row_model hq ι s x hx)).trans ?_)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [show (2 : ℝ) ^ len s ≤ 10 ^ len s by gcongr; norm_num]

private lemma letter_cost (n : ℕ) : (n : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h : n < 2
    · interval_cases n <;> norm_num
    rw [Nat.cast_succ, pow_succ]
    have : (2 : ℝ) ≤ n := by exact_mod_cast le_of_not_gt h
    linarith

private lemma cheap (w : OpenPath) : B w ≤ (3 / 2 : ℝ) ^ len w := by
  induction w with
  | nil => simp [openPathNormBound, wordComplexity_nil]
  | cons l w ih =>
    rw [wordComplexity_cons, pow_add]
    refine mul_le_mul ?_ ih (openPathNormBound_nonneg w) (by positivity)
    cases l with
    | det => norm_num [OpenLetter.complexity, openLetterNormBound]
    | ordinary n =>
      cases n with
      | zero => norm_num [OpenLetter.complexity, openLetterNormBound]
      | succ n => simpa [OpenLetter.complexity, openLetterNormBound] using letter_cost (n + 1)
    | mellin i j =>
      have h (a : ℕ) : ((a + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) ^ (if 0 < a then a + 1 else 0) := by
        cases a with
        | zero => norm_num
        | succ a => simpa using letter_cost (a + 1 + 1)
      rw [OpenLetter.complexity, pow_add]
      exact mul_le_mul (h i) (h j) (by positivity) (by positivity)

private lemma pay_shortest (h : 2 * len s ≤ len p + len r) :
    B p * B r * 10 ^ len s ≤ 3 ^ (len p + len r + len s) := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (cheap p) (cheap r)
    (openPathNormBound_nonneg _) (by positivity)) (by positivity : (0 : ℝ) ≤ 10 ^ len s)).trans ?_
  have ht : (10 : ℝ) ^ len s ≤ 2 ^ (len p + len r) * 3 ^ len s := by
    refine (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10)
      (by norm_num : (10 : ℝ) ≤ 2 ^ 2 * 3) (len s)).trans ?_
    rw [mul_pow, ← pow_mul]
    gcongr
    norm_num
  rw [← pow_add, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity), pow_add _ _ (len s)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)

end Three

section Interleaved

open Row5ThreeMellinClosurePush

/-- The two bits choose the coordinates on either side of the reflection. -/
def turnBlock (w : OpenPath) (i j : Bool) : OpenPath :=
  w ++ [.det (.perm ((if i then permRj else 1) * permRr * (if j then permRj else 1)))]

variable (hq : Fintype.card K % 4 = 1) {p r s : OpenPath} {i j k l a b : Bool}
local notation "M" => evalOpenPath K hq

private lemma straighten_block (h : MellinBlock (xor i j) p) :
    ∃ f, swapEnds K i * M p * swapEnds K j = convMat f ∧
      Quartet.matOpNormLe (convMat f) (B p) := by
  have hc := cov_path hq h.1
  rw [h.2.1, h.2.2] at hc
  exact straightBlock hq _ _ hc (matOpNormLe_evalOpenPath_uncond hq p)

private lemma triple_sum (hp : MellinBlock (xor b i) p) (hr : MellinBlock (xor j k) r)
    (hs : MellinBlock (xor l a) s) :
    |(M (turnBlock p i j ++ turnBlock r k l ++ turnBlock s a b)).trace| ≤
      5 * B p * B r * B s + q * (B p * B r * (10 * 10 ^ len s / Real.sqrt q)) := by
  obtain ⟨f, ef, hf⟩ := straighten_block hq hp
  obtain ⟨g, eg, hg⟩ := straighten_block hq hr
  obtain ⟨h, eh, hh⟩ := straighten_block hq hs
  have ho (v : Kˣ) (hv : v ≠ 1) : |h v| ≤ 10 * 10 ^ len s / Real.sqrt q := by
    have he := congrArg (fun A : Matrix Kˣ Kˣ ℝ ↦ A 1 v) eh.symm
    simp only [convMat_apply, inv_one, mul_one] at he
    rw [he]
    cases l <;> cases a <;>
      simp only [swapEnds, Bool.false_eq_true, ↓reduceIte, permTorusMat_one_eq,
        Matrix.one_mul, Matrix.mul_one, mul_permRj_apply, permRj_mul_apply, inv_one] <;>
      exact mellin_block_off_one hq hs.1 _ (by simp [hv])
  have ht := abs_trace_three_reflections hf hg hh (by positivity) ho
  rw [← ef, ← eg, ← eh] at ht
  have et (w : OpenPath) (c d : Bool) :
      M (turnBlock w c d) = M w * permTorusMat K (Row5ThreeMellinClosurePush.orient c d) := by
    rw [turnBlock, evalOpenPath_append, evalOpenPath, evalOpenPath, Matrix.mul_one]
    rfl
  simp only [evalOpenPath_append, et, Row5ThreeMellinClosurePush.orient_eq, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ (swapEnds K b)]
  simpa only [Matrix.mul_assoc] using ht

private lemma triple_short (hp : MellinBlock (xor b i) p) (hr : MellinBlock (xor j k) r)
    (hs : MellinBlock (xor l a) s) (ht : 2 * len s ≤ len p + len r) :
    let w := turnBlock p i j ++ turnBlock r k l ++ turnBlock s a b
    |openPathNormTrace K hq w| ≤ 20 * 3 ^ len w / Real.sqrt q := by
  intro w
  have hn : len p + len r + len s ≤ len w := by
    simp only [w, turnBlock, wordComplexity_append]
    omega
  have hb : B s ≤ (10 : ℝ) ^ len s :=
    (openPathNormBound_le_two_pow_complexity _).trans (by gcongr; norm_num)
  have hx := openPathNormBound_nonneg p
  have hy := openPathNormBound_nonneg r
  have hz := openPathNormBound_nonneg s
  have hd : B p * B r * 10 ^ len s ≤ 3 ^ len w :=
    (pay_shortest ht).trans (pow_le_pow_right₀ (by norm_num) hn)
  have hc := (mul_le_mul_of_nonneg_left hb (mul_nonneg hx hy)).trans hd
  rw [openPathNormTrace, abs_div, Nat.abs_cast]
  refine (div_le_div_of_nonneg_right (triple_sum hq hp hr hs) (by positivity)).trans ?_
  have he := scaleEstimate hq (mul_nonneg (mul_nonneg hx hy) hz)
    (by positivity : (0 : ℝ) ≤ B p * B r * 10 ^ len s)
  refine le_trans (le_trans (le_of_eq ?_) he) ?_
  · ring
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Three independent blocks with no degree or length cutoff. Rotate to
put the least expensive pointwise estimate on the exceptional matching. -/
theorem abs_trace_three_restart_blocks (hp : MellinBlock (xor b i) p)
    (hr : MellinBlock (xor j k) r) (hs : MellinBlock (xor l a) s) :
    let w := turnBlock p i j ++ turnBlock r k l ++ turnBlock s a b
    |openPathNormTrace K hq w| ≤ 20 * 3 ^ len w / Real.sqrt q := by
  dsimp only
  by_cases ht : 2 * len s ≤ len p + len r
  · exact triple_short hq hp hr hs ht
  by_cases hu : 2 * len p ≤ len r + len s
  · rw [List.append_assoc, openPathNormTrace_append_comm, wordComplexity_append_comm]
    exact triple_short hq hr hs hp hu
  rw [openPathNormTrace_append_comm, wordComplexity_append_comm, ← List.append_assoc]
  exact triple_short hq hs hp hr (by omega)

end Interleaved

section Tracking

variable {n : ℕ} {v w : OpenPath} {gs : List (List DetLetter)}

private lemma small_scale [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {y : Kˣ}
    {f : Kˣ → ℝ} {c : ℝ} (h : MarkedApprox ι n y f) (hc : |c| ≤ 1) :
    MarkedApprox ι n y (c • f) := by
  obtain ⟨g, s, p, hs, he⟩ := h
  refine ⟨g, c * s, p, ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hs
  rw [mul_smul]
  exact cost_scale hc he

/-- The three rank-two exits (shifted, dilated and quartic), both point
exits and both small exits use the same budget for all subsequent gaps. -/
theorem quadratic_continuation [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
    (hq : Fintype.card K % 4 = 1) {ψ : AddChar K E} (hψ : ψ ≠ 1) {y : Kˣ} (hy : y ≠ 1)
    (a b c : Bool) (hg : ∀ g ∈ gs, IsMaskPermWord g) :
    ∃ z : Kˣ, z ≠ 1 ∧ Act (restartPerm gs) (some (y : K)) = some (z : K) ∧
      MarkedApprox ι gs.length z (evalOpenPath K hq (chainPath gs) *ᵥ
        (U *ᵥ quadraticVec y a b c)) := by
  obtain ⟨f, p, h⟩ := quadratic_exit ι hq hy a b c
  have hm : MarkedApprox ι 0 y (U *ᵥ quadraticVec y a b c) := by
    refine ⟨f, 1, ?_, abs_one.le, ?_⟩
    · cases p with
      | small => exact .small
      | point hz => exact .point hz
      | higher hp hw => exact .sheaf hp hw (by simp)
    rw [one_smul]
    exact h.trans (le_trans (by gcongr; norm_num) base_cost)
  simpa only [zero_add] using hm.chain hq hψ hy hg

/-- Normalize each full column by the product of the letter norms. The
integer counts geometric steps, separately from that product. -/
def TrackedColumns (n : ℕ) (w : OpenPath) : Prop :=
  B w * 3 ^ n ≤ 3 ^ len w ∧
  ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] [Fact (ringChar k ≠ 2)]
    (hq : Fintype.card k % 4 = 1) (ι : E →+* ℂ) (y : kˣ), y ≠ 1 →
    ∃ z : kˣ, z ≠ 1 ∧ Spectral.pgl2Act (Quartet.permPGL (K := k) (netPerm w))
      (some (y : k)) = some (z : k) ∧
      MarkedApprox ι n z (prepCol ((B w)⁻¹ • evalOpenPath k hq w) y)

theorem TrackedColumns.empty : TrackedColumns 0 [] := by
  refine ⟨by simp [openPathNormBound, wordComplexity_nil], ?_⟩
  intro k _ _ _ _ hq ι y hy
  refine ⟨y, hy, by simp [netPerm, pgl2Act_permPGL_one], ?_⟩
  simp only [openPathNormBound, List.map_nil, List.prod_nil, inv_one, one_smul, evalOpenPath]
  refine ⟨_, 1, .point (.inr rfl), abs_one.le, ?_⟩
  simpa [torusL2, torusL2Sq] using (by unfold restartCost; positivity : 0 ≤ restartCost k 0)

/-- Apply any list of restart gaps to a normalized column, including one
that was produced by a Mellin insertion. -/
theorem TrackedColumns.chain (h : TrackedColumns n w) (hg : ∀ g ∈ gs, IsMaskPermWord g) :
    TrackedColumns (n + gs.length) (chainPath gs ++ w) := by
  constructor
  · rw [bound_append, normBound_chainPath, one_mul, wordComplexity_append, add_comm _ (len w),
      pow_add, pow_add, ← mul_assoc]
    exact mul_le_mul h.1 (pow_le_pow_right₀ (by norm_num) (chain_length gs))
      (by positivity) (by positivity)
  intro k _ _ _ _ hq ι y hy
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed k E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime k (ringChar k)).ne_zero.symm)
  obtain ⟨z, hz, he, p⟩ := h.2 k hq ι y hy
  obtain ⟨t, ht, et, pt⟩ := p.chain hq hψ hz hg
  refine ⟨t, ht, ?_, ?_⟩
  · rw [net_prod, netPerm_chain, pgl2Act_permPGL_mul, he]
    exact et
  rw [bound_append, normBound_chainPath, one_mul, evalOpenPath_append, ← Matrix.mul_smul,
    prep_mul]
  exact pt

/-- A point certificate for the incoming column. It can be at the fixed
puncture or at the current moving mark. -/
def PointColumns (n : ℕ) (w : OpenPath) : Prop :=
  B w * 3 ^ n ≤ 3 ^ len w ∧
  ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (hq : Fintype.card k % 4 = 1)
    (y : kˣ), y ≠ 1 → ∃ (z t : kˣ) (c : ℝ), z ≠ 1 ∧
    Spectral.pgl2Act (Quartet.permPGL (K := k) (netPerm w)) (some (y : k)) = some (z : k) ∧
    (t = 1 ∨ t = z) ∧ |c| ≤ 1 ∧
    torusL2 (c • prepCol 1 t - prepCol ((B w)⁻¹ • evalOpenPath k hq w) y) ≤ restartCost k n

/-- A full mask and permutation gap gives the required input, including
permutations with a missing row. -/
theorem PointColumns.gap {g : List DetLetter} (hg : IsMaskPermWord g) :
    PointColumns 0 (g.map .det) := by
  refine ⟨?_, ?_⟩
  · rw [openPathNormBound_map_det, pow_zero, mul_one]
    exact one_le_pow₀ (by norm_num)
  intro k _ _ _ hq y hy
  obtain ⟨z, hz, he⟩ := exists_pgl2Act_some (gapPerm g)
    (not_mem_punctures_of_ne_one (val_ne_one_of_ne_one hy))
  obtain ⟨t, c, ht, hc, hm⟩ := point_mark (y := y) (b := torusUnit hz) hq hg he (.inr rfl)
  refine ⟨torusUnit hz, t, c, fun h ↦ ne_one_of_not_mem_punctures hz
    (congrArg Units.val h), by rw [net_det]; exact he, ht, hc, ?_⟩
  rw [← prep_mul, Matrix.mul_one] at hm
  rw [openPathNormBound_map_det, inv_one, one_smul, hm, sub_self]
  simpa [torusL2, torusL2Sq] using (by unfold restartCost; positivity : 0 ≤ restartCost k 0)

private lemma prep_smul (A : Matrix Kˣ Kˣ ℝ) (c : ℝ) (x : Kˣ) :
    prepCol (c • A) x = c • prepCol A x := by
  ext
  simp only [prepCol, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Restart on either first-degree axis at any certified point exit. -/
theorem PointColumns.axis (h : PointColumns n w) {a b : ℕ} (hab : a + b = 1) :
    TrackedColumns (n + 1) (.mellin a b :: w) := by
  have hb : B (.mellin a b :: w) = 2 * B w ∧ len (.mellin a b :: w) = 2 + len w := by
    rcases (show a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by norm_num [openPathNormBound, openLetterNormBound], rfl⟩
  constructor
  · rw [hb.1, hb.2, pow_add (3 : ℝ) 2, pow_succ (3 : ℝ) n]
    linarith [h.1, show (0 : ℝ) ≤ 3 ^ len w by positivity]
  intro k _ _ _ _ hq ι y hy
  obtain ⟨z, t, c, hz, he, ht, hc, hm⟩ := h.2 k hq y hy
  refine ⟨z, hz, by simpa [netPerm] using he, ?_⟩
  have hp := small_scale (marked_mellin_point ι hq hz ht hc hab hm)
    (by norm_num : |(2 : ℝ)⁻¹| ≤ 1)
  rw [evalOpenPath, evalOpenLetter, hb.1, mul_inv, ← smul_smul, prep_smul,
    ← Matrix.mul_smul, prep_mul]
  exact hp

/-- The nonidentity test applies on the far side of all the insertions. -/
theorem TrackedColumns.trace (h : TrackedColumns n v) (hq : Fintype.card K % 4 = 1)
    (hw : IsOrdinaryGap w) (hp : netPerm w * netPerm v ≠ 1) :
    |openPathNormTrace K hq (w ++ v)| ≤ 36 * 3 ^ len (w ++ v) / Real.sqrt q := by
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hv := zero_lt_one.trans_le (bound_ge_one v)
  have hn := Quartet.matOpNormLe_smul (matOpNormLe_evalOpenPath_uncond hq v) (B v)⁻¹
  rw [abs_of_pos (by positivity : 0 < (B v)⁻¹), inv_mul_cancel₀ hv.ne'] at hn
  have ht := trace_marked ι hq hw hn hp (h.2 K hq ι)
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_div_assoc, abs_mul,
    abs_of_pos (by positivity : 0 < (B v)⁻¹), inv_mul_le_iff₀ hv] at ht
  rw [openPathNormTrace, evalOpenPath_append, wordComplexity_append, pow_add]
  refine ht.trans ?_
  have hx : B w ≤ 3 ^ len w :=
    (openPathNormBound_le_two_pow_complexity w).trans (by gcongr; norm_num)
  have he := mul_le_mul hx h.1 (mul_nonneg hv.le (by positivity)) (by positivity)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Tracking

section Closure

variable {v w : OpenPath}
local notation "m" => OpenLetter.mellin 1 0

/-- The base cases concern individual columns or explicit block shapes.
The rules may be applied again after changing the cut or removing a pair. -/
inductive ExtendedRestartClosed : OpenPath → Prop
  | old {w : OpenPath} (h : RestartClosed w) : ExtendedRestartClosed w
  | columns {w v : OpenPath} {n : ℕ} (hw : IsOrdinaryGap w) (hv : TrackedColumns n v)
      (hp : netPerm w * netPerm v ≠ 1) : ExtendedRestartClosed (w ++ v)
  | first {w : OpenPath} (hw : IsOrdinaryGap w) : ExtendedRestartClosed (m :: w)
  | one {v w : OpenPath} (hv : IsOrdinaryGap v) (hw : IsOrdinaryGap w)
      (hp : netPerm v * netPerm w = 1) : ExtendedRestartClosed (m :: (v ++ [u] ++ w))
  | triple {p r s : OpenPath} {i j k l a b : Bool}
      (hp : MellinBlock (xor b i) p) (hr : MellinBlock (xor j k) r)
      (hs : MellinBlock (xor l a) s) :
      ExtendedRestartClosed (turnBlock p i j ++ turnBlock r k l ++ turnBlock s a b)
  | even {w : OpenPath} (h : EvenCore w) : ExtendedRestartClosed w
  | odd {w : OpenPath} (h : OddCore w) : ExtendedRestartClosed w
  | rotate {a b : OpenPath} (h : ExtendedRestartClosed (b ++ a)) : ExtendedRestartClosed (a ++ b)
  | rewrite {w v : OpenPath} (hl : len v ≤ len w)
      (he : ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (hq : Fintype.card k % 4 = 1),
        evalOpenPath k hq w = evalOpenPath k hq v)
      (h : ExtendedRestartClosed v) : ExtendedRestartClosed w
  | shorten {w v : OpenPath} (s : MixedReduction w v) (hl : len v < len w)
      (h : ExtendedRestartClosed v) : ExtendedRestartClosed w
  | drop {n : ℕ} {g h : OpenPath} (a b : OpenPath) (s : TransportedGap n g h)
      (hn : n ≤ 40 * len g)
      (hw : ExtendedRestartClosed (a ++ h ++ b)) :
      ExtendedRestartClosed (a ++ [u] ++ g ++ [u] ++ b)

private lemma budget (hq : Fintype.card K % 4 = 1) {c : ℝ} (hc : c ≤ 10000)
    (h : |openPathNormTrace K hq w| ≤ c * B w / Real.sqrt q) :
    |openPathNormTrace K hq w| ≤ 10000 * 3 ^ len w / Real.sqrt q := by
  have hm : B w ≤ 3 ^ len w :=
    (openPathNormBound_le_two_pow_complexity _).trans (by gcongr; norm_num)
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul hc hm (openPathNormBound_nonneg _) (by norm_num)) (by positivity))

private lemma first_budget (hq : Fintype.card K % 4 = 1)
    (h : |(mellinOp K hq 1 0 * evalOpenPath K hq w).trace / N| ≤
      80 * B w / Real.sqrt q) :
    |openPathNormTrace K hq (m :: w)| ≤ 10000 * 3 ^ len (m :: w) / Real.sqrt q := by
  apply budget hq (c := 40) (by norm_num)
  rw [openPathNormTrace, evalOpenPath, evalOpenLetter,
    show B (m :: w) = 2 * B w by norm_num [openPathNormBound, openLetterNormBound],
    ← mul_assoc]
  exact h.trans_eq (by ring)

/-- Uniform over the full field range, with the same constant as the old closure. -/
theorem ExtendedRestartClosed.trace (hq : Fintype.card K % 4 = 1)
    (h : ExtendedRestartClosed w) :
    |openPathNormTrace K hq w| ≤ 10000 * 3 ^ len w / Real.sqrt q := by
  induction h with
  | old h => exact h.trace hq
  | columns hw hv hp =>
    refine (hv.trace hq hw hp).trans ?_
    gcongr
    norm_num
  | @first w hw =>
    apply first_budget
    refine (abs_trace_first_ordinary hq hw).trans ?_
    have := openPathNormBound_nonneg w
    gcongr
    norm_num
  | one hv hw hp =>
    apply first_budget
    rw [evalOpenPath_append, evalOpenPath_append, evalOpenPath, evalOpenPath,
      evalOpenLetter, evalDetLetter, Matrix.mul_one, bound_append, bound_append,
      show B [u] = 1 by simp [openPathNormBound, openLetterNormBound], mul_one]
    exact abs_trace_first_one_conf hq hv hw hp
  | triple hp hr hs =>
    refine (abs_trace_three_restart_blocks hq hp hr hs).trans ?_
    gcongr
    norm_num
  | even h => exact budget hq (by norm_num) (abs_openPathNormTrace_evenCore_le hq h)
  | @odd w h =>
    apply budget hq (c := 3) (by norm_num)
    refine (abs_openPathNormTrace_oddCore_le hq h).trans ?_
    rw [← card_units_real hq, Real.sqrt_div (by norm_num), mul_comm 3, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (two_div_sqrt_card_units_le hq))
      (openPathNormBound_nonneg _)
    gcongr
    norm_num [Real.sqrt_le_iff]
  | rotate _ ih =>
    rw [openPathNormTrace_append_comm, wordComplexity_append_comm]
    exact ih
  | rewrite hl he _ ih =>
    rw [openPathNormTrace, he K hq]
    refine ih.trans ?_
    gcongr
    norm_num
  | shorten s hl _ ih => exact shorten_cost hq s hl ih
  | drop _ _ s hn _ ih => exact removal_cost hq s hn ih

theorem openWordCancellationOn_extendedRestartClosed :
    OpenWordCancellationOn ExtendedRestartClosed :=
  ⟨10000, 3, by norm_num, by norm_num, fun _ h _ _ _ _ hq _ ↦ h.trace hq⟩

theorem extended_restart_reduction (P : OpenPath → Prop) :
    OpenWordCancellationOn P ↔
      OpenWordCancellationOn (fun w ↦ P w ∧ ¬ ExtendedRestartClosed w) := by
  refine ⟨fun h ↦ h.mono fun _ hw ↦ hw.1, fun h ↦ ?_⟩
  exact (openWordCancellationOn_or openWordCancellationOn_extendedRestartClosed h).mono
    fun w hw ↦ (em (ExtendedRestartClosed w)).imp_right fun hn ↦ ⟨hw, hn⟩

theorem extended_restart_residual_iff :
    Paley.FreeProb.Rows6To23.OpenWordCancellationStmt ↔
      OpenWordCancellationOn (fun w ↦ AdmissibleOpenPath w ∧ ¬ ExtendedRestartClosed w) :=
  openWordCancellationStmt_iff.trans (extended_restart_reduction _)

theorem wave62dNewWitness_separation :
    AdmissibleOpenPath wave62dNewWitness ∧ ¬ RestartClosed wave62dNewWitness ∧
      ExtendedRestartClosed wave62dNewWitness :=
  ⟨⟨⟨m, List.mem_cons_self, rfl⟩, by simp [wave62dNewWitness, AdmissibleFrom]⟩,
    wave62dNewWitness_not_restartClosed, .first (by simp [IsOrdinaryGap])⟩

theorem extended_restart_strict :
    {w | AdmissibleOpenPath w ∧ RestartClosed w} ⊂
      {w | AdmissibleOpenPath w ∧ ExtendedRestartClosed w} := by
  obtain ⟨ha, hn, he⟩ := wave62dNewWitness_separation
  exact ⟨fun _ h ↦ ⟨h.1, .old h.2⟩, fun h ↦ hn (h (a := wave62dNewWitness) ⟨ha, he⟩).2⟩

/-- This is stronger than inadmissibility. The numerical lower bound on the
return contradicts the uniform trace estimate itself. -/
theorem closing_return_excluded_extended :
    let gs : List (List DetLetter) := [[], [.mask true false], []]
    ¬ AdmissibleOpenPath (signedPath gs) ∧ ¬ ExtendedRestartClosed (signedPath gs) := by
  intro gs
  refine ⟨closing_return_excluded.2.2, ?_⟩
  rw [show signedPath gs = returnDet.map .det by rfl]
  intro h
  obtain ⟨k, _, _, _, hk, hc⟩ := test_field
  have ht := (abs_le.mp (h.trace hk)).2
  have hl := (abs_le.mp (return_trace hk)).1
  rw [show len (returnDet.map .det) = 8 from rfl, hc, Nat.cast_pow, Nat.cast_ofNat,
    show Real.sqrt ((5 : ℝ) ^ 28) = 5 ^ 14 by
      rw [show 28 = 14 * 2 by rfl, pow_mul, Real.sqrt_sq (by positivity)]] at ht
  rw [card_units_real hk, hc] at hl
  norm_num at ht hl
  linarith

end Closure

section Families

/-- A string of unpaired conference steps, each followed by the first mask. -/
def restartStrip : ℕ → List DetLetter
  | 0 => []
  | n + 1 => .confStep :: .mask true false :: restartStrip n

private lemma strip_block (n a b : ℕ) :
    MellinBlock false (.mellin a b :: (restartStrip n).map .det) := by
  induction n with
  | zero => simp [MellinBlock, parity, invBit, charBit, IsOddInvDilationLetter, restartStrip]
  | succ n ih =>
    simpa [MellinBlock, parity, invBit, charBit, IsOddInvDilationLetter, restartStrip] using ih

/-- A reflection after the strip takes the path out of the pair stabilizer. -/
def reflectionGap (n : ℕ) : List DetLetter := restartStrip n ++ [.perm permRr]

theorem reflectionGap_outside (n : ℕ) : isOutsidePairStabGap (reflectionGap n) := by
  have he : gapPerm (reflectionGap n) = permRr := by
    induction n with
    | zero => simp [reflectionGap, restartStrip, gapPerm]
    | succ n ih => exact ih
  intro h
  have hp := h.1
  rw [perm_det, net_det, he] at hp
  exact (by decide : permRr 2 ≠ 2) hp

/-- The three Mellin degrees and the three conference counts are independent.
The path passes the original gap test even when all counts are positive. -/
theorem three_mellin_restarts {a b c d e f : ℕ} (hab : 0 < a + b) (hcd : 0 < c + d)
    (hef : 0 < e + f) (i j k : ℕ) :
    let w := [.mellin a b] ++ (reflectionGap i).map .det ++
      [.mellin c d] ++ (reflectionGap j).map .det ++
      [.mellin e f] ++ (reflectionGap k).map OpenLetter.det
    AdmissibleOpenPath w ∧ ExtendedRestartClosed w := by
  intro w
  constructor
  · apply admissibleOpenPath_append_det_right
    refine ⟨⟨.mellin a b, by simp, rfl⟩, ?_⟩
    simp [List.append_assoc, AdmissibleFrom, admissibleFrom_append_det, reflectionGap_outside,
      hab, hcd, hef]
  have ht := ExtendedRestartClosed.triple (i := false) (j := false) (k := false)
    (l := false) (a := false) (b := false) (strip_block i a b) (strip_block j c d)
    (strip_block k e f)
  simpa [w, turnBlock, reflectionGap, List.append_assoc] using ht

private lemma chain_spelling (gs : List (List DetLetter)) :
    ∃ k : List DetLetter, chainPath gs = k.map .det := by
  induction gs with
  | nil => exact ⟨[], rfl⟩
  | cons g gs ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨.confStep :: (g ++ k), by simp [chainPath, hk]⟩

/-- An ordinary insertion, any number of restart gaps in all six charts,
and a Mellin insertion with a free mask and permutation suffix. -/
theorem mixed_axis_restarts {d a b : ℕ} (hd : 2 ≤ d) (hab : a + b = 1)
    {gs : List (List DetLetter)}
    (hg : ∀ g ∈ gs, IsMaskPermWord g) {l : List DetLetter} (hl : IsMaskPermWord l)
    (hp : restartPerm gs * gapPerm l ≠ 1) :
    let w := [.ordinary d] ++ (chainPath gs ++ (.mellin a b :: l.map OpenLetter.det))
    AdmissibleOpenPath w ∧ ExtendedRestartClosed w := by
  intro w
  have em : OpenLetter.mellin a b :: l.map .det =
      [.mellin a b] ++ l.map OpenLetter.det := rfl
  constructor
  · obtain ⟨k, hk⟩ := chain_spelling gs
    unfold w
    rw [hk, em, ← List.append_assoc, ← List.append_assoc]
    apply admissibleOpenPath_append_det_right
    refine ⟨⟨.ordinary d, by simp, rfl⟩, ?_⟩
    simp [AdmissibleFrom, admissibleFrom_append_det, hd, hab]
  apply ExtendedRestartClosed.columns (by simp [IsOrdinaryGap])
    (((PointColumns.gap hl).axis hab).chain hg)
  rw [net_prod, netPerm_chain, em, net_prod, net_det]
  simpa [netPerm] using hp

/-- An ordinary insertion on either side of a conference step.
The degrees may coincide and the permutation is the identity. -/
theorem mixed_two_ordinary {d e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e) :
    let w := [OpenLetter.mellin 1 0, .ordinary d, u, .ordinary e]
    AdmissibleOpenPath w ∧ ExtendedRestartClosed w := by
  intro w
  refine ⟨⟨⟨.mellin 1 0, by simp [w], rfl⟩, ?_⟩, ?_⟩
  · simp [w, AdmissibleFrom, hd, he, isOutsideMaskPermGap_confStep]
  exact .one (v := [.ordinary d]) (w := [.ordinary e]) (by simp [IsOrdinaryGap])
    (by simp [IsOrdinaryGap]) (by simp [netPerm])

end Families

section Nesting

variable {v w a b : OpenPath}

/-- A local replacement is valid at any cut, including inside another pair. -/
def PeelsTo (w v : OpenPath) : Prop :=
  ∀ x y : OpenPath, ExtendedRestartClosed (x ++ v ++ y) → ExtendedRestartClosed (x ++ w ++ y)

theorem PeelsTo.refl (w : OpenPath) : PeelsTo w w := fun _ _ h ↦ h

theorem PeelsTo.trans (h : PeelsTo w v) (k : PeelsTo v a) : PeelsTo w a :=
  fun x y hxy ↦ h x y (k x y hxy)

theorem PeelsTo.append (h : PeelsTo w v) (k : PeelsTo a b) : PeelsTo (w ++ a) (v ++ b) := by
  intro x y hxy
  rw [← List.append_assoc] at hxy
  have ht := k (x ++ v) y hxy
  rw [List.append_assoc] at ht
  simpa only [List.append_assoc] using h x (a ++ y) ht

theorem PeelsTo.close (h : PeelsTo w v) (hc : ExtendedRestartClosed v) :
    ExtendedRestartClosed w := by
  simpa using h [] [] (by simpa using hc)

/-- A single unpaired conference step can cross an entire sliding word. -/
theorem SlidingGap.peels (h : SlidingGap w v) : PeelsTo ([u] ++ w) (v ++ [u]) := by
  intro x y hxy
  refine .rewrite ?_ ?_ hxy
  · simp only [wordComplexity_append, h.cost.2]
    omega
  intro k _ _ _ hq
  simp only [evalOpenPath_append, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one,
    h.slide hq]

theorem PeelsTo.returnDet : PeelsTo (AppendixAColumnL2.returnDet.map .det) [] := by
  intro x y hxy
  refine .shorten (.of_ordinary (.append (.append (.refl _)
    (.shorter return_collapse (by simp))) (.refl _))) ?_ hxy
  simp only [wordComplexity_append, wordComplexity_map_det, List.length_nil]
  have : AppendixAColumnL2.returnDet.length = 8 := rfl
  omega

/-- Both directions of a slide are stored. Thus the result of removing an
inner pair can itself be slid through the next outer pair. -/
structure RestartNest (w v a : OpenPath) : Prop where
  peel : PeelsTo w v
  forward : ∃ n, TransportedGap n v a ∧ n ≤ 40 * len v
  backward : ∃ n, TransportedGap n a v ∧ n ≤ 40 * len a

theorem RestartNest.mellin (i j : ℕ) :
    RestartNest [.mellin i j] [.mellin i j] [.mellin j i] :=
  ⟨.refl _, ⟨0, .exactGap (.mellin i j .nil), Nat.zero_le _⟩,
    ⟨0, .exactGap (.mellin j i .nil), Nat.zero_le _⟩⟩

theorem RestartNest.stable {n : ℕ} (h : TransportedGap n w w) (hn : n ≤ 40 * len w) :
    RestartNest w w w :=
  ⟨.refl _, ⟨n, h, hn⟩, ⟨n, h, hn⟩⟩

theorem RestartNest.permutation (π : Equiv.Perm (Fin 3)) :
    ∃ i j : Bool,
      let g : OpenPath := [.det (.mask i j), .det (.perm π)]
      RestartNest g g g := by
  obtain ⟨i, j, n, hn, h⟩ := transported_mask π
  exact ⟨i, j, .stable h (hn.trans (by change 40 ≤ 40 * 2; decide))⟩

private lemma add_transport {p r s t : OpenPath}
    (h : ∃ n, TransportedGap n p r ∧ n ≤ 40 * len p)
    (k : ∃ n, TransportedGap n s t ∧ n ≤ 40 * len s) :
    ∃ n, TransportedGap n (p ++ s) (r ++ t) ∧ n ≤ 40 * len (p ++ s) := by
  obtain ⟨i, hi, ei⟩ := h
  obtain ⟨j, hj, ej⟩ := k
  exact ⟨_, hi.append hj, by rw [wordComplexity_append]; omega⟩

/-- Concatenation permits multiple insertions at the same nesting depth. -/
theorem RestartNest.append {x y z : OpenPath} (h : RestartNest w v a)
    (k : RestartNest x y z) : RestartNest (w ++ x) (v ++ y) (a ++ z) :=
  ⟨h.peel.append k.peel, add_transport h.forward k.forward,
    add_transport h.backward k.backward⟩

theorem RestartNest.wrap (h : RestartNest w v a) : RestartNest ([u] ++ w ++ [u]) a v := by
  refine ⟨?_, h.backward, h.forward⟩
  obtain ⟨n, s, hn⟩ := h.forward
  intro x y hxy
  have ht := ExtendedRestartClosed.drop x y s hn hxy
  rw [List.append_assoc] at ht
  simpa only [List.append_assoc] using h.peel (x ++ [u]) ([u] ++ y) ht

theorem MellinNest.restart (h : MellinNest w) : ∃ v a, RestartNest w v a := by
  induction h with
  | core => exact ⟨_, _, .mellin _ _⟩
  | wrap _ s hn _ ih =>
    obtain ⟨v, a, k⟩ := ih
    exact ⟨_, _, by simpa only [List.append_assoc] using
      ((RestartNest.stable s hn).append k).wrap⟩

end Nesting

section Alternating

variable {p r s v w : OpenPath}

/-- A restart block can be replaced inside any larger word by a word
of Mellin letters, unpaired conference steps, inversions and first masks. -/
structure RestartBlock (w v : OpenPath) : Prop where
  peel : PeelsTo w v
  letters : ∀ x ∈ v, IsOddInvDilationLetter x

theorem RestartBlock.direct (h : ∀ x ∈ v, IsOddInvDilationLetter x) : RestartBlock v v :=
  ⟨.refl _, h⟩

theorem RestartBlock.nested (h : RestartNest w v p) (hv : ∀ x ∈ v, IsOddInvDilationLetter x) :
    RestartBlock w v :=
  ⟨h.peel, hv⟩

theorem RestartBlock.append (h : RestartBlock w v) (g : RestartBlock p r) :
    RestartBlock (w ++ p) (v ++ r) :=
  ⟨h.peel.append g.peel, fun x hx ↦ (List.mem_append.mp hx).elim (h.letters x) (g.letters x)⟩

/-- Insert an arbitrary list of blocks. A block can have its own depth,
transported permutations, or unpaired conference steps. -/
theorem RestartBlock.flatten {xs ys : List OpenPath} (h : List.Forall₂ RestartBlock xs ys) :
    RestartBlock xs.flatten ys.flatten := by
  induction h with
  | nil => exact .direct (by simp)
  | cons h _ ih => exact h.append ih

/-- Each entry specifies a gap and the two indices of the next insertion.
A final deterministic gap allows an insertion at either boundary. -/
def alternatingPath (xs : List (List DetLetter × ℕ × ℕ)) (g : List DetLetter) : OpenPath :=
  (xs.flatMap fun t ↦ t.1.map .det ++ [.mellin t.2.1 t.2.2]) ++ g.map .det

theorem RestartBlock.alternating {xs : List (List DetLetter × ℕ × ℕ)} {g : List DetLetter}
    (hx : ∀ t ∈ xs, ∀ l ∈ t.1, IsOddInvDilationLetter (.det l))
    (hg : ∀ l ∈ g, IsOddInvDilationLetter (.det l)) :
    RestartBlock (alternatingPath xs g) (alternatingPath xs g) := by
  apply direct
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨t, ht, hl⟩ := List.mem_flatMap.mp hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
      exact hx t ht a ha
    rw [List.mem_singleton.mp hl]
    trivial
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
  exact hg a ha

theorem RestartBlock.mixed (h : RestartBlock w v) (hp : MixedGap p) :
    ExtendedRestartClosed (w ++ p) :=
  (h.peel.append (.refl p)).close (.old (.dilation h.letters hp))

theorem RestartBlock.convolution (h : RestartBlock w v)
    (hp : ConvolutionGap (p ++ (correction v).map .det)) :
    ExtendedRestartClosed (w ++ p) :=
  (h.peel.append (.refl p)).close (.old (.convolution h.letters hp))

/-- Each of the three runs may itself be an alternating list of any length.
The parity conditions are tested after all local replacements. -/
theorem RestartBlock.three {x y : OpenPath}
    (hp : RestartBlock p x) (hr : RestartBlock r y) (hs : RestartBlock s v)
    (hx : parity invBit x = false ∧ parity charBit x = false)
    (hy : parity invBit y = false ∧ parity charBit y = false)
    (hv : parity invBit v = false ∧ parity charBit v = false) :
    ExtendedRestartClosed
      (turnBlock p false false ++ turnBlock r false false ++ turnBlock s false false) := by
  apply PeelsTo.close (((hp.peel.append (.refl _)).append
    (hr.peel.append (.refl _))).append (hs.peel.append (.refl _)))
  exact .triple (i := false) (j := false) (k := false) (l := false) (a := false) (b := false)
    ⟨hp.letters, hx⟩ ⟨hr.letters, hy⟩ ⟨hs.letters, hv⟩

end Alternating

section Characters

variable {y : Kˣ} {w : OpenPath}
local notation "τ" => Row5OddInversionCovarianceClosure.twist
local notation "σ" => Row5OddInversionCovarianceClosure.scale

private lemma twist_scale (a i : Bool) (x z : Kˣ) :
    τ a (σ i x * z) = τ a x * τ a z := by
  cases a <;> cases i <;>
    simp only [Row5OddInversionCovarianceClosure.twist, Row5OddInversionCovarianceClosure.scale,
      Bool.false_eq_true, ↓reduceIte, one_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      map_mul, Int.cast_mul, quadraticChar_inv_real _ x.ne_zero]

private lemma twist_norm (a : Bool) (c : ℝ) : torusL2 (c • (τ a : Kˣ → ℝ)) = |c| := by
  have he (x : Kˣ) : τ a x ^ 2 = 1 := by
    cases a
    · simp [Row5OddInversionCovarianceClosure.twist]
    rw [sq]
    exact quadraticChar_mul_self_unit _ x.ne_zero
  simp only [torusL2, torusL2Sq, Pi.smul_apply, smul_eq_mul, mul_pow, he, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀
      (by positivity : N ≠ 0), Real.sqrt_sq_eq_abs]

/-- The two characters at the origin form an invariant pair for every
dilation block. The character parity alone decides which one comes out. -/
theorem origin_line_block (hq : Fintype.card K % 4 = 1)
    (hw : ∀ l ∈ w, IsOddInvDilationLetter l) (a : Bool) :
    ∃ c : ℝ, |c| ≤ B w ∧ evalOpenPath K hq w *ᵥ τ a = c • τ (xor (parity charBit w) a) := by
  let A := evalOpenPath K hq w
  let i := parity invBit w
  let b := parity charBit w
  let c := (A *ᵥ τ a) 1
  have h : Cov i b A := cov_path hq hw
  have he : A *ᵥ τ a = c • τ (xor b a) := by
    ext x
    have ht : τ (xor b a) x = τ b x * τ a x := by
      cases b <;> cases a <;> first | exact (quadraticChar_mul_self_unit _ x.ne_zero).symm |
        simp [Row5OddInversionCovarianceClosure.twist]
    simp only [Pi.smul_apply, smul_eq_mul, ht, c, mulVec, dotProduct, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft (σ i x)).symm _ _ ?_
    intro z
    obtain ⟨t, rfl⟩ := (Equiv.mulLeft (σ i x)).surjective z
    rw [Equiv.symm_apply_apply, show Equiv.mulLeft (σ i x) t = σ i x * t from rfl,
      twist_scale, show A x (σ i x * t) = τ b x * A 1 t by simpa using h 1 t x]
    ring
  refine ⟨c, ?_, he⟩
  have hn := torusL2_mulVec_le (matOpNormLe_evalOpenPath_uncond hq w) (τ a)
  have hl : torusL2 (τ a : Kˣ → ℝ) = 1 := by simpa using twist_norm (K := K) a 1
  rw [hl, mul_one, he, twist_norm] at hn
  exact hn

/-- The first conference step after this block is small. Every subsequent
letter, including any further Mellin or ordinary insertion, costs only its norm. -/
theorem origin_line_continuation (hq : Fintype.card K % 4 = 1) (hy : y ≠ 1)
    (hw : ∀ l ∈ w, IsOddInvDilationLetter l) (a : Bool) (p : OpenPath) :
    torusL2 (evalOpenPath K hq (p ++ [u] ++ w) *ᵥ quadraticVec y a false false) ≤
      B p * B w / Real.sqrt q := by
  have he (b : Bool) : quadraticVec y b false false = τ b := by
    ext
    simp [quadraticVec, maskVal, Row5OddInversionCovarianceClosure.twist]
  obtain ⟨c, hc, ht⟩ := origin_line_block hq hw a
  rw [evalOpenPath_append, evalOpenPath_append, evalOpenPath, evalOpenPath, evalOpenLetter,
    evalDetLetter, Matrix.mul_one, ← mulVec_mulVec, ← mulVec_mulVec, he a, ht, mulVec_smul,
    ← he, mul_div_assoc]
  refine (torusL2_mulVec_le (matOpNormLe_evalOpenPath_uncond hq p) _).trans
    (mul_le_mul_of_nonneg_left (torusL2_le_of_abs_le ?_) (openPathNormBound_nonneg _))
  intro x
  rw [Pi.smul_apply, smul_eq_mul, quadratic_transform hq y hy, abs_mul]
  apply le_trans (mul_le_mul hc (show |quadraticValue y x (xor (parity charBit w) a)
    false false| ≤ 1 / Real.sqrt q from ?_) (abs_nonneg _) (openPathNormBound_nonneg _))
  · rw [mul_one_div]
  cases xor (parity charBit w) a <;>
    rw [quadraticValue, abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  · exact div_le_div_of_nonneg_right (abs_quadraticChar_le_one _) (by positivity)
  rw [abs_one]

end Characters

section Interior

variable {v : OpenPath}

/-- Slide through a block in a single calculation. Both the first mask and
the conference step exchange the two indices, so only one parity is needed. -/
theorem mellin_slide_block (hq : Fintype.card K % 4 = 1)
    (hv : ∀ l ∈ v, IsOddInvDilationLetter l) (a b : ℕ) :
    mellinOp K hq a b * evalOpenPath K hq v = evalOpenPath K hq v *
      mellinOp K hq (if parity charBit v then b else a)
        (if parity charBit v then a else b) := by
  obtain ⟨f, _, he⟩ := corrected_convolution hq hv
  have hc (i j : ℕ) :
      convMat f * mellinOp K hq i j = mellinOp K hq i j * convMat f := by
    rw [mellinOp_eq_convMat_mellinKernel, convMat_mul, convMat_mul, mconv_comm]
  rw [he, ← Matrix.mul_assoc, Matrix.mul_assoc _ (convMat f), hc, ← Matrix.mul_assoc]
  congr 1
  simp only [correction, List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter,
    evalDetLetter, Matrix.mul_one]
  cases parity invBit v <;> cases parity charBit v <;>
    simp only [Bool.false_eq_true, ↓reduceIte, permTorusMat_one_eq, Matrix.one_mul,
      Paley.FreeProb.Row5RuleAndCenterClosing.maskMat_false_false, Matrix.mul_one,
      ← Matrix.mul_assoc, mellinMat_mul_invPerm, Matrix.one_mul] <;>
    first | rw [← mask_d0_mul_mellinMat] |
      rw [Matrix.mul_assoc, Matrix.mul_assoc, mask_d0_mul_mellinMat]

/-- An insertion at any cut of a dilation block can be moved to its end,
even if the block contains other insertions. -/
theorem PeelsTo.mellin (hv : ∀ l ∈ v, IsOddInvDilationLetter l) (a b : ℕ) :
    PeelsTo (.mellin a b :: v) (v ++ [.mellin (if parity charBit v then b else a)
      (if parity charBit v then a else b)]) := by
  intro x y h
  refine .rewrite ?_ ?_ h
  · simp only [wordComplexity_append, wordComplexity_cons, wordComplexity_nil,
      OpenLetter.complexity]
    cases parity charBit v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  intro k _ _ _ hq
  simp only [evalOpenPath_append, evalOpenPath, evalOpenLetter, Matrix.mul_one,
    mellin_slide_block hq hv]

private lemma chain_append (gs ks : List (List DetLetter)) :
    chainPath (gs ++ ks) = chainPath gs ++ chainPath ks := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [chainPath, ih, List.append_assoc]

/-- Both restart counts are unrestricted. The first chain can visit all
six charts. In the second chain, first masks and inversions let the
insertion slide to the point at the beginning of the column calculation. -/
theorem mixed_axis_interior {d a b : ℕ} (hd : 2 ≤ d) (hab : a + b = 1)
    {gs ks : List (List DetLetter)} (hg : ∀ g ∈ gs ++ ks, IsMaskPermWord g)
    (hk : ∀ g ∈ ks, ∀ l ∈ g, IsOddInvDilationLetter (.det l))
    {l : List DetLetter} (hl : IsMaskPermWord l)
    (hp : restartPerm (gs ++ ks) * gapPerm l ≠ 1) :
    let w := [.ordinary d] ++ chainPath gs ++ (.mellin a b :: chainPath ks) ++ l.map .det
    AdmissibleOpenPath w ∧ ExtendedRestartClosed w := by
  intro w
  constructor
  · obtain ⟨r, hr⟩ := chain_spelling gs
    obtain ⟨s, hs⟩ := chain_spelling ks
    unfold w
    rw [hr, hs, show OpenLetter.mellin a b :: s.map .det =
      [.mellin a b] ++ s.map OpenLetter.det from rfl, ← List.append_assoc]
    apply admissibleOpenPath_append_det_right
    apply admissibleOpenPath_append_det_right
    refine ⟨⟨.ordinary d, by simp, rfl⟩, ?_⟩
    simp [AdmissibleFrom, admissibleFrom_append_det, hd, hab]
  have hc : ∀ x ∈ chainPath ks, IsOddInvDilationLetter x := by
    clear hp hg w
    induction ks with
    | nil => simp [chainPath]
    | cons g ks ih =>
      rw [chainPath]
      simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
      exact ⟨trivial, hk _ List.mem_cons_self, ih fun r hr ↦ hk r (List.mem_cons_of_mem _ hr)⟩
  apply PeelsTo.mellin hc a b
  have h := (mixed_axis_restarts hd (a := if parity charBit (chainPath ks) then b else a)
    (b := if parity charBit (chainPath ks) then a else b) (by split <;> omega) hg hl hp).2
  simpa only [chain_append, List.append_assoc, List.cons_append, List.nil_append] using h

end Interior

end Paley.Arithmetic.AppendixAColumnL2
