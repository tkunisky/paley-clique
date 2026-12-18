/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows9And11DominanceAndFiniteField
public import Paley.FreeProb.Rows9And11FaithfulSpectrumObstruction
import all Paley.FreeProb.Rows9And11FaithfulSpectrumObstruction
import all Paley.FreeProb.SignChartAndCliqueFaces
import all Paley.Tree.CliqueStateFaces
import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Rows9And11FiniteFieldSpectralMomentBridge

open Paley.Tree Paley.Tree.Realization Paley.Quartet Paley.Spectral
open Filter Topology MeasureTheory Matrix WeightedInverse FiveFaceCliqueBridge
open Rows9And11DominanceDiagnosticAndFiniteFieldPush Row9BocaFreeProductRepair
open Row12SpectralTailAndAnchorBridge Row12FromOpenWordBridge Row12SecondMomentPush
open ChartToOpenPathComparison Rows9And11FaithfulSpectrumObstruction
open Paley.Arithmetic.AppendixAAdmissible
open scoped Matrix

open CliqueFrameArithmeticBridge

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem finiteSandwichOp_isSymm (hq : Fintype.card K % 4 = 1) (p : Test) (b : ℝ) :
    (finiteSandwichOp K p b).IsSymm := by
  simp only [IsSymm, finiteSandwichOp, diagF, transpose_add, transpose_mul, transpose_smul,
    transpose_sub, transpose_one, transpose_pow, diagonal_transpose, (localX_isSymm hq).eq,
    (opBb_isSymm hq b).eq, mul_assoc]
  ac_rfl

/-- Supremum norm on the Hasse interval. -/
def capOn (a : ℝ → ℝ) (ha : ContinuousOn a (Set.Icc (-2 : ℝ) 2)) : ℝ :=
  ‖(⟨_, continuousOn_iff_continuous_domRestrict.mp ha⟩ : C(Set.Icc (-2 : ℝ) 2, ℝ))‖

private theorem diagBound (hq : Fintype.card K % 4 = 1) (a : ℝ → ℝ)
    (ha : ContinuousOn a (Set.Icc (-2 : ℝ) 2)) :
    matOpNormLe (diagF K a) (capOn a ha) := by
  refine matOpNormLe_diagonal (norm_nonneg _) fun x => ?_
  exact ContinuousMap.norm_coe_le_norm
    (⟨_, continuousOn_iff_continuous_domRestrict.mp ha⟩ : C(Set.Icc (-2 : ℝ) 2, ℝ))
    ⟨vertexV K x, abs_le.mp (abs_torusVertexV_le_two hq (localToUnit x))⟩

def sandwichRadius (p : Test) (b : ℝ) : ℝ :=
  let a := capOn _ p.face.ha
  let l := capOn _ p.face.hℓ
  let f := capOn _ p.face.hf
  a + l * 1 * f + f * 1 * l + |p.g| * (f * (1 * 1 + |(1 : ℝ) / 4| * 1) * f) +
    f * markedNorm b * f + 1

theorem sandwichRadius_pos (p : Test) (b : ℝ) : 0 < sandwichRadius p b := by
  unfold sandwichRadius capOn markedNorm
  positivity

theorem matOpNormLe_finiteSandwichOp (hq : Fintype.card K % 4 = 1) (p : Test) (b : ℝ) :
    matOpNormLe (finiteSandwichOp K p b) (sandwichRadius p b) := by
  have hf := diagBound hq _ p.face.hf
  have hl := diagBound hq _ p.face.hℓ
  have hx := matOpNormLe_localX hq
  have hc := matOpNormLe_sub (matOpNormLe_mul hx hx)
    (matOpNormLe_smul matOpNormLe_one (1 / 4 : ℝ))
  unfold finiteSandwichOp
  simp only [sq]
  refine matOpNormLe_mono (matOpNormLe_add (matOpNormLe_add (matOpNormLe_add
    (matOpNormLe_add (diagBound hq _ p.face.ha) (matOpNormLe_mul (matOpNormLe_mul hl hx) hf))
    (matOpNormLe_mul (matOpNormLe_mul hf hx) hl))
    (matOpNormLe_smul (matOpNormLe_mul (matOpNormLe_mul hf hc) hf) p.g))
    (matOpNormLe_mul (matOpNormLe_mul hf (matOpNormLe_opBb hq b)) hf)) ?_
  exact le_add_of_nonneg_right zero_le_one

def shiftedOp (K : Type) [Field K] [Fintype K] [DecidableEq K] (p : Test) (b s : ℝ) :
    ChartMat K := s • 1 + finiteSandwichOp K p b

theorem shiftedOp_isSymm (hq : Fintype.card K % 4 = 1) (p : Test) (b s : ℝ) :
    (shiftedOp K p b s).IsSymm := by
  rw [shiftedOp, IsSymm, transpose_add, transpose_smul, transpose_one,
    (finiteSandwichOp_isSymm hq p b).eq]

theorem shiftedOp_posSemidef (hq : Fintype.card K % 4 = 1) {p : Test} {b s : ℝ}
    (hs : sandwichRadius p b ≤ s) : (shiftedOp K p b s).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_iff_isSymm.mpr (shiftedOp_isSymm hq p b s), fun v => ?_⟩
  have h := (matOpNormLe_mono (matOpNormLe_finiteSandwichOp hq p b) hs).abs_dotProduct_mulVec_le v v
  rw [mul_assoc, Real.mul_self_sqrt (Quartet.dotProduct_self_nonneg v)] at h
  simp only [star_trivial, shiftedOp, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  linarith [(abs_le.mp h).1]

section SpectralBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {k : ℕ}

omit [DecidableEq ι] in
private theorem trace_factor (A : Matrix ι ι ℝ) :
    (Fintype.card ι : ℝ) * normTrace A = A.trace := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [Matrix.trace]
  | inr h => rw [normTrace, mul_div_cancel₀ _ (by positivity)]

private theorem quad_root (h : A.PosSemidef) (hk : k ≠ 0) (v : ι → ℝ) :
    v ⬝ᵥ A *ᵥ v ≤ (A ^ k).trace ^ (k : ℝ)⁻¹ * (v ⬝ᵥ v) := by
  let H := h.isHermitian
  let r := (A ^ k).trace ^ (k : ℝ)⁻¹
  have ht := (h.pow k).trace_nonneg
  have hb : (r • (1 : Matrix ι ι ℝ) - A).PosSemidef := by
    rw [sub_eq_add_neg, ← specFun_id H, ← specFun_const H r, ← specFun_neg, ← specFun_add]
    apply specFun_posSemidef
    intro i
    change 0 ≤ r + -H.eigenvalues i
    rw [← sub_eq_add_neg, sub_nonneg]
    apply (pow_le_pow_iff_left₀ (h.eigenvalues_nonneg i) (Real.rpow_nonneg ht _) hk).mp
    rw [Real.rpow_inv_natCast_pow ht hk]
    have he : (A ^ k).trace = ∑ j, H.eigenvalues j ^ k := by
      conv_lhs => rw [← specFun_id H, ← specFun_pow, trace_specFun]
      rfl
    rw [he]
    exact Finset.single_le_sum (f := fun j => H.eigenvalues j ^ k)
      (fun j _ => pow_nonneg (h.eigenvalues_nonneg j) k) (Finset.mem_univ i)
  simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] using hb.dotProduct_mulVec_nonneg v

theorem quad_pow_le_normTrace (h : A.PosSemidef) (hk : k ≠ 0) (v : ι → ℝ) :
    (v ⬝ᵥ A *ᵥ v) ^ k ≤ (Fintype.card ι : ℝ) * normTrace (A ^ k) * (v ⬝ᵥ v) ^ k := by
  have hv : 0 ≤ v ⬝ᵥ A *ᵥ v := by simpa using h.dotProduct_mulVec_nonneg v
  have he := pow_le_pow_left₀ hv (quad_root h hk v) k
  rwa [mul_pow, Real.rpow_inv_natCast_pow (h.pow k).trace_nonneg hk,
    ← trace_factor (A ^ k)] at he

/-- The dimension factor is retained before taking the growing-order limit. -/
theorem quad_le_of_shifted_normTrace {s : ℝ} (h : (s • 1 + A).PosSemidef)
    (hk : k ≠ 0) (v : ι → ℝ) :
    v ⬝ᵥ A *ᵥ v ≤ ((Fintype.card ι : ℝ) ^ (k : ℝ)⁻¹ *
      normTrace ((s • 1 + A) ^ k) ^ (k : ℝ)⁻¹ - s) * (v ⬝ᵥ v) := by
  have hn : 0 ≤ normTrace ((s • 1 + A) ^ k) :=
    div_nonneg (h.pow k).trace_nonneg (Nat.cast_nonneg _)
  have he := quad_root h hk v
  rw [← trace_factor, Real.mul_rpow (Nat.cast_nonneg _) hn, add_mulVec, smul_mulVec,
    one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at he
  rw [sub_mul, le_sub_iff_add_le, add_comm]
  exact he

end SpectralBound

/-- Binomial expansion into unshifted chart moments, valid at every field size. -/
theorem normTrace_shiftedOp_pow (p : Test) (b s : ℝ) (k : ℕ) :
    normTrace (shiftedOp K p b s ^ k) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * s ^ (k - j) *
        normTrace (finiteSandwichOp K p b ^ j) := by
  have hc : Commute (finiteSandwichOp K p b) (s • (1 : ChartMat K)) := by
    simp [Commute, SemiconjBy]
  rw [shiftedOp, add_comm, hc.add_pow, normTrace, Matrix.trace_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_pow, one_pow, mul_smul_comm, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul,
    Matrix.trace_smul, Matrix.trace_smul, nsmul_eq_mul, smul_eq_mul,
    normTrace]
  ring


def momentRoot (p : Test) (b s : ℝ) (k q : ℕ) [Fact q.Prime] : ℝ :=
  normTrace (shiftedOp (ZMod q) p b s ^ k) ^ (k : ℝ)⁻¹

def edgeRoot (p : Test) (b s : ℝ) (k q : ℕ) [Fact q.Prime] : ℝ :=
  (Fintype.card (localSet (ZMod q)) : ℝ) ^ (k : ℝ)⁻¹ * momentRoot p b s k q

/-- Joint eventual upper bound, allowing any positive orders. -/
def GrowingShiftedMoments (p : Test) (b : ℝ) : Prop :=
  ∃ (s : ℝ) (k : ℕ → ℕ), sandwichRadius p b ≤ s ∧ (∀ q, k q ≠ 0) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ q in atTop, ∀ [Fact q.Prime], q % 4 = 1 →
      edgeRoot p b s (k q) q ≤ s + δ

theorem growingShiftedMoments_of_root_bound {p : Test} {b s : ℝ} {k : ℕ → ℕ}
    (hs : sandwichRadius p b ≤ s) (hk : ∀ q, k q ≠ 0)
    (hg : Tendsto (fun q : ℕ => (q : ℝ) ^ (k q : ℝ)⁻¹) atTop (𝓝 1))
    (hm : ∀ δ : ℝ, 0 < δ → ∀ᶠ q in atTop, ∀ [Fact q.Prime], q % 4 = 1 →
      momentRoot p b s (k q) q ≤ s + δ) : GrowingShiftedMoments p b := by
  refine ⟨s, k, hs, hk, fun δ hd => ?_⟩
  have ht := hg.mul_const (s + δ / 2)
  filter_upwards [hm _ (half_pos hd), ht.eventually (gt_mem_nhds
    (show 1 * (s + δ / 2) < s + δ by linarith))] with q hq he
  intro inst h4
  have hc : Fintype.card (localSet (ZMod q)) ≤ q := by
    rw [Fintype.card_coe]
    simpa using (Finset.card_le_univ (localSet (ZMod q)))
  have hz : 0 ≤ momentRoot p b s (k q) q := by
    have hp := shiftedOp_posSemidef (K := ZMod q) (by simpa using h4) hs
    exact Real.rpow_nonneg (div_nonneg (hp.pow _).trace_nonneg (Nat.cast_nonneg _)) _
  exact (mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hc)
    (by positivity)) (hq h4) hz (by positivity)).trans he.le

theorem finiteFieldSandwichBound_of_growing_shifted_moments {p : Test} {b : ℝ}
    (h : GrowingShiftedMoments p b) : FiniteFieldSpectralBound p b := by
  obtain ⟨s, k, hs, hk, hm⟩ := h
  let err (q : ℕ) := if hp : q.Prime ∧ q % 4 = 1 then
    have : Fact q.Prime := ⟨hp.1⟩
    max 0 (edgeRoot p b s (k q) q - s)
    else 0
  refine ⟨err, Metric.tendsto_nhds.mpr fun δ hd => ?_, ?_⟩
  · filter_upwards [hm _ (half_pos hd)] with q hq
    rw [Real.dist_eq, sub_zero]
    unfold err
    split_ifs with hp
    · have : Fact q.Prime := ⟨hp.1⟩
      rw [abs_of_nonneg (le_max_left _ _), max_lt_iff]
      exact ⟨hd, by linarith [hq hp.2]⟩
    · simpa using hd
  · intro q inst hq v
    have hp := shiftedOp_posSemidef (K := ZMod q) (by simpa using hq) hs
    unfold err
    rw [dite_eq_left (show q.Prime ∧ q % 4 = 1 from ⟨inst.out, hq⟩)]
    exact (quad_le_of_shifted_normTrace hp (hk q) v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Quartet.dotProduct_self_nonneg v))

theorem finiteFieldRow9SandwichBound_of_growing_shifted_moments
    (h : GrowingShiftedMoments WeightedInverse.weighted WeightedTree.b') :
    FiniteFieldRow9SandwichBound :=
  finiteFieldSandwichBound_of_growing_shifted_moments h

theorem finiteFieldRow11SandwichBound_of_growing_shifted_moments
    (h : GrowingShiftedMoments semiweight Degree8.b') : FiniteFieldRow11SandwichBound :=
  finiteFieldSandwichBound_of_growing_shifted_moments h

theorem cliqueBound_c65785_of_growing_shifted_moments
    (h : GrowingShiftedMoments WeightedInverse.weighted WeightedTree.b') :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  cliqueBound_c65785_of_finiteField_row9_spectral
    (finiteFieldRow9SandwichBound_of_growing_shifted_moments h)

theorem cliqueBound_c63299_of_growing_shifted_moments
    (h : GrowingShiftedMoments semiweight Degree8.b') :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  cliqueBound_c63299_of_finiteField_row11_spectral
    (finiteFieldRow11SandwichBound_of_growing_shifted_moments h)

theorem normTrace_opBb_zero (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : ℝ) :
    normTrace (opBb K b) = 0 := by
  simp [normTrace, Matrix.trace, Matrix.diag_apply, opBb, opB0, opB1]

theorem normTrace_localX_zero (hq : Fintype.card K % 4 = 1) :
    normTrace (localX K) = 0 := by
  simp [normTrace, Matrix.trace, Matrix.diag_apply, localX, projU, projConfR_diag hq]

theorem normTrace_localX_sq (hq : Fintype.card K % 4 = 1) (hn : 13 ≤ Fintype.card K) :
    normTrace (localX K ^ 2) = 1 / 4 - 9 / (4 * Fintype.card K : ℝ) := by
  have hc := four_mul_card_localSet hq
  have hp : (Fintype.card (localSet K) : ℝ) ≠ 0 := by
    rw [Fintype.card_coe]
    exact_mod_cast (show (localSet K).card ≠ 0 by omega)
  simp only [normTrace, Matrix.trace, Matrix.diag_apply, sq, localX_sq_diag hq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hp

/-- The diagonal of the centered square is constant, so the two weights contribute
their pointwise square even before passing to the limit. -/
theorem normTrace_finiteSandwichOp (hq : Fintype.card K % 4 = 1) (p : Test) (b : ℝ) :
    normTrace (finiteSandwichOp K p b) = normTrace (diagF K p.face.a) -
      p.g * (9 / (4 * Fintype.card K : ℝ)) * normTrace (diagF K (p.face.f * p.face.f)) := by
  simp only [normTrace, ← mul_div_assoc, ← sub_div, Matrix.trace, Matrix.diag_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : localX K x x = 0 := by simp [localX, projU, projConfR_diag hq]
  simp [finiteSandwichOp, diagF, Matrix.mul_diagonal, Matrix.diagonal_mul, sq,
    localX_sq_diag hq, hx, opBb, opB0, opB1]
  ring

def rowLimitTrace (p : Test) : ℝ := ∫ t, p.face.a t ∂semicircle

section Limit

variable (q : ℕ → ℕ) [∀ n, Fact (q n).Prime] (hq : ∀ n, q n % 4 = 1)
  (ht : Tendsto q atTop atTop)

include hq ht in
private theorem diag_limit {a : ℝ → ℝ} (ha : ContinuousOn a (Set.Icc (-2 : ℝ) 2)) :
    Tendsto (fun n => normTrace (diagF (ZMod (q n)) a)) atTop
      (𝓝 (∫ t, a t ∂semicircle)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-2) 2 a ha _ hd
  have ia : Integrable a semicircle := by
    rw [← Measure.restrict_eq_self_of_ae_mem semicircle_interval]
    exact ha.integrableOn_compact isCompact_Icc
  have hi : |mean p - ∫ t, a t ∂semicircle| ≤ ε / 4 := by
    rw [mean_eq_integral, ← integral_sub (scInt p.continuous) ia, ← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := semicircle)
      (f := fun t => p.eval t - a t) (C := ε / 4)
      (semicircle_interval.mono fun t hx => by rw [Real.norm_eq_abs]; exact (hp t hx).le)
  have hs : Tendsto (fun n => Real.sqrt (q n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [ht.eventually_ge_atTop 13,
    (hs.const_div_atTop (err p)).eventually (gt_mem_nhds hd)] with n hn he'
  have h4 : Fintype.card (ZMod (q n)) % 4 = 1 := by simpa using hq n
  have hh := abs_trace_D h4 (by simpa using hn) p
  rw [ZMod.card] at hh
  change |normTrace (diagF (ZMod (q n)) p.eval) - mean p| ≤ _ at hh
  have ha' := diag_close h4 hd hp
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [abs_le.mp hh, abs_le.mp ha', abs_le.mp hi]

include hq ht in
theorem tendsto_normTrace_finiteSandwichOp (p : Test) (b : ℝ) :
    Tendsto (fun n => normTrace (finiteSandwichOp (ZMod (q n)) p b)) atTop
      (𝓝 (rowLimitTrace p)) := by
  have hz : Tendsto (fun n => 9 / (4 * (q n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp ht).const_mul_atTop (by norm_num))
  have he := (diag_limit q hq ht p.face.ha).sub ((hz.const_mul p.g).mul
    (diag_limit q hq ht (p.face.hf.mul p.face.hf)))
  simp only [mul_zero, zero_mul, sub_zero] at he
  refine he.congr fun n => ?_
  have h4 : Fintype.card (ZMod (q n)) % 4 = 1 := by simpa using hq n
  rw [normTrace_finiteSandwichOp h4, ZMod.card]

end Limit

private theorem integral_neg {m : ℕ} (w : FaceData (m + 2)) (ht : FaceGrid w.knots)
    (hd : 0 < w.D) (ha : ∀ i, 10 * w.a i ≤ -w.D) :
    (∫ t, w.adjAInterp t ∂semicircle) < 0 := by
  have hk (i) : w.adjustedA i ≤ -(1 / 10 : ℝ) := by
    unfold FaceData.adjustedA
    apply (sub_le_self _ (by positivity)).trans
    rw [div_le_iff₀ (show (0 : ℝ) < w.D by exact_mod_cast hd)]
    have hx : 10 * (w.a i : ℝ) ≤ -w.D := by exact_mod_cast ha i
    linarith
  have hi : Integrable w.adjAInterp semicircle := by
    rw [← Measure.restrict_eq_self_of_ae_mem semicircle_interval]
    exact (ht.continuousOn _).integrableOn_compact isCompact_Icc
  refine lt_of_le_of_lt (integral_mono_ae hi (integrable_const (-(1 / 10 : ℝ))) ?_) ?_
  · filter_upwards [semicircle_interval] with x hx
    obtain ⟨i, s, hs, hu, rfl⟩ := ht.cell hx
    rw [FaceData.adjAInterp, piecewiseLinear_affine _ ht.mono i hs hu]
    linarith [mul_le_mul_of_nonneg_left (hk i.castSucc) (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left (hk i.succ) hs]
  · norm_num

set_option maxRecDepth 4096 in
theorem rowLimitTrace_weighted_neg : rowLimitTrace WeightedInverse.weighted < 0 :=
  integral_neg weightedData weighted_grid (by decide) (by decide)

set_option maxRecDepth 4096 in
theorem rowLimitTrace_semiweight_neg : rowLimitTrace semiweight < 0 :=
  integral_neg semiweightData semiweight_grid (by decide) (by decide)

end Paley.FreeProb.Rows9And11FiniteFieldSpectralMomentBridge
