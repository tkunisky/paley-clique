/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic

/-!
# A spectral realization of the centered sign moments

Take a weak limit of the shifted empirical spectra on the full chart, retaining the
mass outside the sign space. Rescaling by the radius puts the spectrum in the domain
of the vertex multiplication representation. The law here is determined by the
physical moments. Its comparison with an auxiliary tree edge is a separate question.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Rows7And8And10SignModelPush

open MeasureTheory Filter Topology QuartetFreeMoments QuartetMomentBridge
open Rows7To12FromOpenWordCascadePush Rows6And8And10ChartBridge Row10AndRow7OpenWordBridge
open Row12SpectralTailAndAnchorBridge Paley.Tree Paley.Tree.Realization
open scoped RealInnerProductSpace

private theorem radius_pos (b l g a : ℝ) : 0 < signRadius b l g a := by
  unfold signRadius signOpRadius
  linarith [le_abs_self (1 - b), le_abs_self b, abs_nonneg (1 - b), abs_nonneg b,
    abs_nonneg l, abs_nonneg g, abs_nonneg a]

private def scaled (r x : ℝ) := (r + x) / r

private theorem scaled_cont (r : ℝ) : Continuous (scaled r) := by
  unfold scaled
  fun_prop

private def law (b l g a : ℝ) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :=
  (signOpEmpiricalMeasure b l g a p hp).map (scaled (signRadius b l g a))

private theorem law_mem (b l g a : ℝ) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∀ᵐ x ∂law b l g a p hp, x ∈ Set.Icc (0 : ℝ) 2 := by
  unfold law
  rw [ae_map_iff (p := fun x => x ∈ Set.Icc (0 : ℝ) 2)
    (scaled_cont _).measurable.aemeasurable measurableSet_Icc]
  have hs : ∀ᵐ x ∂signOpEmpiricalMeasure b l g a p hp,
      x ∈ Set.Icc (-signRadius b l g a) (signRadius b l g a) :=
    ae_mem_Icc_empiricalSpectralMeasure _
      (QuartetUnconditionalMellin.abs_eigenvalue_signOp_le_unconditional b l g a p hp)
  filter_upwards [hs] with x hx
  have hr := radius_pos b l g a
  exact ⟨div_nonneg (by linarith [hx.1]) hr.le, (div_le_iff₀ hr).mpr (by linarith [hx.2])⟩

private theorem law_pow (b l g a : ℝ) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (k : ℕ) :
    let r := signRadius b l g a
    r ^ k * (∫ x, x ^ k ∂law b l g a p hp) =
      normTrace ((r • 1 + Quartet.signOp b l g a p) ^ k) := by
  intro r
  have ha := Quartet.signOp_isHermitian (b := b) (lam := l) (gam := g) (eta := a) hp
  rw [law, integral_map (scaled_cont _).measurable.aemeasurable
    (continuous_pow k).aestronglyMeasurable, signOpEmpiricalMeasure,
    integral_empiricalSpectralMeasure, normTrace, ← mul_div_assoc, Finset.mul_sum]
  conv_rhs => rw [← specFun_id ha, ← specFun_const ha r, ← specFun_add, ← specFun_pow,
    trace_specFun]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_pow, scaled, mul_div_cancel₀ _ (radius_pos b l g a).ne']
  rfl

private def laws (b l g a : ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  letI : Fact (primeModFourSeq n).val.Prime := ⟨(primeModFourSeq n).property.1⟩
  let ν : ProbabilityMeasure ℝ :=
    ⟨signOpEmpiricalMeasure b l g a _ (primeModFourSeq n).property.2,
      isProbabilityMeasure_signOpEmpiricalMeasure b l g a _ (primeModFourSeq n).property.2
        (by have := primeModFourSeq_ge_thirteen n; omega)⟩
  ν.map (scaled (signRadius b l g a))

private theorem laws_mem (b l g a : ℝ) (n : ℕ) :
    ∀ᵐ x ∂(laws b l g a n : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 2 := by
  let : Fact (primeModFourSeq n).val.Prime := ⟨(primeModFourSeq n).property.1⟩
  exact law_mem b l g a _ (primeModFourSeq n).property.2

abbrev moments (b l g a : ℝ) :=
  modelMoment (signComboShift b l g a (signRadius b l g a))

private theorem convergence (ho : Rows6To23.OpenWordCancellationStmt)
    (b l g a : ℝ) (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun n => signRadius b l g a ^ k * ∫ x, x ^ k ∂(laws b l g a n : Measure ℝ))
      atTop (𝓝 (moments b l g a k)) := by
  obtain ⟨D, -, hd⟩ := moment_comparison ho (represents_sign b l g a (signRadius b l g a))
  have ht := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp primeModFourSeq_tendsto_atTop)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := D ^ k)).div_atTop ht)
  filter_upwards [primeModFourSeq_tendsto_atTop.eventually (eventually_ge_atTop 40)]
    with n hn
  let : Fact (primeModFourSeq n).val.Prime := ⟨(primeModFourSeq n).property.1⟩
  rw [Real.norm_eq_abs]
  have h := hd _ hn (primeModFourSeq n).property.2 k hk
  rw [← law_pow b l g a _ (primeModFourSeq n).property.2] at h
  exact h

/-- The scaled spectral variable is supported on the positive half of the vertex interval. -/
structure SpectralLaw (b l g a : ℝ) where
  ν : ProbabilityMeasure ℝ
  support : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 2
  moment : ∀ k : ℕ, moments b l g a k =
    signRadius b l g a ^ k * ∫ x, x ^ k ∂(ν : Measure ℝ)

theorem exists_law (ho : Rows6To23.OpenWordCancellationStmt) (b l g a : ℝ) :
    Nonempty (SpectralLaw b l g a) := by
  let S : Set (ProbabilityMeasure ℝ) := {μ | ∀ _ : ℕ, μ (Set.Icc (0 : ℝ) 2)ᶜ ≤ 0}
  have hcomp : IsCompact S :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ : ℕ => (0 : NNReal)) (K := fun _ : ℕ => Set.Icc (0 : ℝ) 2)
      tendsto_const_nhds (fun _ => isCompact_Icc) (Or.inr fun _ _ _ => Set.Subset.rfl)
  have hmem : ∀ n, laws b l g a n ∈ S := fun n _ =>
    le_of_eq ((ProbabilityMeasure.null_iff_toMeasure_null _ _).mpr
      (ae_iff.mp (laws_mem b l g a n)))
  obtain ⟨ν, hν, σ, hσ, ht⟩ := hcomp.isSeqCompact hmem
  have hs : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 2 :=
    ae_iff.mpr ((ProbabilityMeasure.null_iff_toMeasure_null ν (Set.Icc (0 : ℝ) 2)ᶜ).mp
      (le_antisymm (hν 0) bot_le))
  refine ⟨⟨ν, hs, fun k => ?_⟩⟩
  by_cases hk : k = 0
  · subst k
    simp [moments, modelMoment_zero ho]
  have sub : Set.Icc (0 : ℝ) 2 ⊆ Set.Icc (-2 : ℝ) 2 :=
    Set.Icc_subset_Icc (by norm_num) le_rfl
  have hw := tendsto_integral_pow_of_weak_tendsto (by norm_num : (0 : ℝ) ≤ 2) ht
    (fun n => (laws_mem b l g a (σ n)).mono fun _ hx => sub hx) (hs.mono fun _ hx => sub hx) k
  exact tendsto_nhds_unique ((convergence ho b l g a k hk).comp hσ.tendsto_atTop)
    (hw.const_mul _)

variable {b l g a : ℝ}

namespace SpectralLaw

variable (s : SpectralLaw b l g a)

abbrev μ := (s.ν : Measure ℝ)

def coord (r : ℝ) : VertexAlgebra := ⟨fun t => r * t.val, by fun_prop⟩

/-- Multiplication by the shifted eigenvalue in the limiting chart law. -/
def shifted := multiplication s.μ (coord (signRadius b l g a))

theorem shifted_symm : SymOp s.shifted := multiplication_symm _ _

private theorem in_interval : ∀ᵐ x ∂s.μ, x ∈ Set.Icc (-2 : ℝ) 2 :=
  s.support.mono fun _ hx => ⟨le_trans (by norm_num) hx.1, hx.2⟩

theorem shifted_pos : PosOp s.shifted := by
  apply multiplication_pos
  filter_upwards [s.in_interval, s.support] with x hx hs
  rw [clip_eq hx]
  exact mul_nonneg (signRadius_nonneg ..) hs.1

theorem modelMoment_eq_hilbert (k : ℕ) :
    moments b l g a k = ⟪unitVector s.μ, (s.shifted ^ k) (unitVector s.μ)⟫ := by
  rw [s.moment, shifted, ← map_pow, unitVector_state, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [s.in_interval] with x hx
  rw [clip_eq hx, ← mul_pow]
  rfl

/-- Upper form bound on the physical operator after removing the scalar shift. -/
def Upper (e : ℝ) : Prop :=
  ∀ v : VertexH s.μ, ⟪v, s.shifted v⟫ ≤ (signRadius b l g a + max 0 e) * ⟪v, v⟫

theorem comparison {e : ℝ} (ho : Rows6To23.OpenWordCancellationStmt) (hu : s.Upper e) :
    SignComparison b l g a e := by
  apply signComparison_of_form ho
  intro n
  change moments b l g a (2 * n + 1) ≤ _ * moments b l g a (2 * n)
  have hs : SymOp (s.shifted ^ n) := by
    rw [shifted, ← map_pow]
    exact multiplication_symm _ _
  rw [s.modelMoment_eq_hilbert, s.modelMoment_eq_hilbert, two_mul, add_assoc, pow_add,
    pow_succ', pow_add, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    ← hs (unitVector s.μ), ← hs (unitVector s.μ)]
  exact hu _

private theorem tail_null {e q : ℝ} (hc : SignComparison b l g a e)
    (hq : signRadius b l g a + max 0 e < q) :
    s.μ {x | q ≤ signRadius b l g a * x} = 0 := by
  let r := signRadius b l g a
  let δ := (q - (r + max 0 e)) / 2
  have hr : 0 < r := radius_pos ..
  have hd : 0 < δ := half_pos (sub_pos.mpr hq)
  have he : 0 < r + (max 0 e + δ) := by positivity
  have hlt : r + (max 0 e + δ) < q := by
    unfold δ r
    linarith
  have hq0 := he.trans hlt
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg he.le hq0.le) ((div_lt_one hq0).mpr hlt)
  apply (measureReal_eq_zero_iff).mp
  refine le_antisymm (ge_of_tendsto ht ?_) measureReal_nonneg
  filter_upwards [hc δ hd] with k hk
  rw [div_pow, le_div_iff₀ (pow_pos hq0 k), mul_comm]
  have hi : Integrable (fun x => (r * x) ^ k) s.μ :=
    integrable_of_continuous_of_ae_mem_Icc (by fun_prop) s.support
  have hm := mul_meas_ge_le_integral_of_nonneg
    (s.support.mono fun x hx => pow_nonneg (mul_nonneg hr.le hx.1) k) hi (q ^ k)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (pow_nonneg hq0.le k))
    (hm.trans ?_)
  · exact fun x hx => pow_le_pow_left₀ hq0.le hx k
  · simp only [mul_pow, integral_const_mul]
    exact (s.moment k).symm.le.trans hk

theorem upper_of_comparison {e : ℝ} (hc : SignComparison b l g a e) : s.Upper e := by
  let r := signRadius b l g a
  let E := r + max 0 e
  have hq : ∀ᵐ x ∂s.μ, ∀ q : ℚ, E < q → r * x < q := by
    rw [ae_all_iff]
    intro q
    by_cases h : E < q
    · have hlt : ∀ᵐ x ∂s.μ, r * x < q := by
        rw [ae_iff]
        simp only [not_lt]
        exact s.tail_null hc h
      exact hlt.mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ h' => (h h').elim
  have hp : PosOp (multiplication s.μ (E • 1 - coord r)) := by
    apply multiplication_pos
    filter_upwards [s.in_interval, hq] with x hx h
    rw [clip_eq hx]
    change 0 ≤ E * 1 - r * x
    rw [mul_one, sub_nonneg]
    by_contra! hlt
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hlt
    exact (h q h₁).not_ge h₂.le
  intro v
  have hv := hp v
  rw [map_sub, map_smul, map_one, sub_apply,
    smul_apply, one_apply_eq_self, inner_sub_right,
    real_inner_smul_right, sub_nonneg] at hv
  exact hv

theorem comparison_iff (ho : Rows6To23.OpenWordCancellationStmt) (e : ℝ) :
    SignComparison b l g a e ↔ s.Upper e :=
  ⟨s.upper_of_comparison, s.comparison ho⟩

end SpectralLaw

/-- Fix one spectral law. The comparison criterion holds for every such choice. -/
def physical (ho : Rows6To23.OpenWordCancellationStmt) (b l g a : ℝ) : SpectralLaw b l g a :=
  Classical.choice (exists_law ho b l g a)

variable (ho : Rows6To23.OpenWordCancellationStmt)

abbrev seventh :=
  physical ho row7Params.1 row7Params.2.1 row7Params.2.2.1 row7Params.2.2.2

abbrev eighth := physical ho row8B row8Lam row8Gam row8Eta

abbrev tenth := physical ho row10B row10Lam row10Gam row10Eta

theorem row7Comparison_iff :
    Row7Comparison ↔ (seventh ho).Upper (Realization.edge Degree8.dilationLaw) :=
  (seventh ho).comparison_iff ho _

theorem row8Comparison_iff :
    Row8Comparison ↔ (eighth ho).Upper VertexFiber.z :=
  (eighth ho).comparison_iff ho _

theorem row10Comparison_iff :
    Row10Comparison ↔ (tenth ho).Upper (Realization.edge Realization.semicircle) :=
  (tenth ho).comparison_iff ho _

/-- For the clique bound one may compare directly with the printed threshold,
even if the auxiliary free product has a smaller edge. -/
private theorem transfer {e : ℝ} (he : 0 ≤ e) (hu : (physical ho b l g a).Upper e)
    (δ : ℝ) (hd : 0 < δ) :
    OpenComboShiftMoments b l g a (signRadius b l g a) (e + δ) := by
  apply openComboShiftMoments_of_openWord ho
  have h := (physical ho b l g a).comparison ho hu δ hd
  rwa [max_eq_right he] at h

theorem row7_of_openWord_and_upper (hu : (seventh ho).Upper Degree8.z) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) := by
  refine paleyCliqueConst_lt_of_openCombo_moments (z := (Degree8.z : ℝ))
    (b := row7Params.1) (lam := row7Params.2.1) (gam := row7Params.2.2.1)
    (eta := row7Params.2.2.2) ?_ ?_ ?_ ?_ ?_ ?_ (transfer ho ?_ hu)
  all_goals norm_num [row7Params, Degree8.z]

theorem row8_of_openWord_and_upper (hu : (eighth ho).Upper VertexFiber.z) :
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) :=
  row8 ho ((row8Comparison_iff ho).mpr hu)

theorem row10_of_openWord_and_upper (hu : (tenth ho).Upper row10Edge) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_64180_of_openCombo_moments (transfer ho (by norm_num [row10Edge]) hu)

end Paley.FreeProb.Rows7And8And10SignModelPush

end
