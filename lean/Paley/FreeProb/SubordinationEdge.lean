/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.NoncrossingCumulants
public import Paley.FreeProb.QuadraticResolvent
public import Paley.FreeProb.OperatorSpectralEdge
public import Paley.Tree.PhysicalResolventComparison
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Subordination and the upper spectral edge

The same power series acts on the reals and on continuous functions on the base. We extend
the corner precision by the identity on the orthogonal complement before inversion.

`SubordinationModel.Test.analytic_solution` constructs the branch on the closed ray.
`lem_edge_spectral_support` takes the large-parameter identity as its link to the measure.
For the quartet, `QuartetCorner` specifies the deterministic tree representation and
its line expectation. `QuartetCorner.test` proves all the resolvent test inequalities.
`quartet_model_edge` assumes this representation, compact support and the large-`w`
Cauchy-transform identity for the normalized corner.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb

open Paley.Tree Quartet Filter Set MeasureTheory FormalMultilinearSeries
open scoped RealInnerProductSpace Topology ENNReal

local notation "B" => ContinuousMap Base ℝ

/-! ## The scalar and Banach algebra series -/

variable {β r x y : ℝ}

/-- Coefficient of degree `n` in the R-transform. -/
def rCoeff (β : ℝ) (n : ℕ) := cumulant (n + 1) * β ^ (n + 1)

/-- The differentiated odd series. -/
def rTransformDeriv (β x : ℝ) :=
  ∑' j : ℕ, (2 * (j : ℝ) + 1) * rCoeff β (2 * j + 1) * x ^ (2 * j)

private lemma coeff_nn (hb : 0 < β) (n : ℕ) : 0 ≤ rCoeff β n :=
  mul_nonneg (cumulant_nonneg _) (by positivity)

theorem rTransformDeriv_nonneg (hb : 0 < β) (x : ℝ) : 0 ≤ rTransformDeriv β x :=
  tsum_nonneg fun j => mul_nonneg (mul_nonneg (by positivity) (coeff_nn hb _))
    ((even_two_mul j).pow_nonneg x)

private lemma radius_bound (E : Type*) [NormedRing E] [NormedAlgebra ℝ E] [NormOneClass E]
    (hs : Summable (rTerm β r)) {u : E} (hu : ‖u‖ < r) :
    ‖u‖ₑ < (ofScalars E (rCoeff β)).radius := by
  let t : NNReal := ⟨r, (norm_nonneg u).trans hu.le⟩
  have ht : ‖u‖ₑ < (t : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr hu
  refine ht.trans_le (le_radius_of_summable_norm _ ?_)
  apply hs.norm.congr
  intro n
  rw [ofScalars_norm, rTerm, norm_mul, norm_pow, Real.norm_of_nonneg t.property]
  rfl

private lemma scalar_eq (β : ℝ) :
    semicircleAvgRTransform β = (ofScalars ℝ (rCoeff β)).sum := by
  funext x
  exact (ofScalars_sum_eq (rCoeff β) x).symm

theorem analyticOnNhd_semicircleAvgRTransform (hs : Summable (rTerm β r)) :
    AnalyticOnNhd ℝ (semicircleAvgRTransform β) (Ioo (-r) r) := by
  rw [scalar_eq]
  intro x hx
  have h := radius_bound ℝ hs (u := x) (abs_lt.mpr hx)
  exact (FormalMultilinearSeries.hasFPowerSeriesOnBall _ (zero_le.trans_lt h)).analyticAt_of_mem
    (by simpa using h)

theorem hasDerivAt_semicircleAvgRTransform (hs : Summable (rTerm β r))
    (hx : |x| < r) :
    HasDerivAt (semicircleAvgRTransform β) (rTransformDeriv β x) x := by
  rw [scalar_eq]
  have hd := (ofScalars ℝ (rCoeff β)).hasDerivAt_sum (radius_bound ℝ hs (u := x) hx)
  convert hd using 1
  let f := fun n : ℕ => x ^ n • (n + 1) • (ofScalars ℝ (rCoeff β)).coeff (n + 1)
  have hi : Function.Injective (fun j : ℕ => 2 * j) := by
    intro a b h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have he : Function.support f ⊆ range (fun j : ℕ => 2 * j) := by
    intro n hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, by dsimp; omega⟩
    exfalso
    apply hn
    simp [f, rCoeff, show n + 1 + 1 = 2 * (k + 1) + 1 by omega, cumulant_odd]
  refine Eq.trans ?_ (hi.tsum_eq he)
  apply tsum_congr
  intro j
  simp only [coeff_ofScalars, nsmul_eq_mul, smul_eq_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma rterm_le (hb : 0 < β) (hx : 0 ≤ x) (h : x ≤ y) (n : ℕ) :
    rTerm β x n ≤ rTerm β y n :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h n) (coeff_nn hb n)

private lemma rsum (hb : 0 < β) (hs : Summable (rTerm β r)) (hx : x ∈ Icc 0 r) :
    Summable (rTerm β x) :=
  Summable.of_nonneg_of_le (rTerm_nonneg hb.le hx.1) (rterm_le hb hx.1 hx.2) hs

private lemma rmono (hb : 0 < β) (hs : Summable (rTerm β r)) :
    MonotoneOn (semicircleAvgRTransform β) (Icc 0 r) :=
  fun _ ha _ hb' h => (rsum hb hs ha).tsum_le_tsum (rterm_le hb ha.1 h) (rsum hb hs hb')

private lemma rconvex (hb : 0 < β) (hs : Summable (rTerm β r)) :
    ConvexOn ℝ (Icc 0 r) (semicircleAvgRTransform β) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro a ha b hb' u v hu hv huv
  have h := convex_Icc (0 : ℝ) r ha hb' hu hv huv
  have h₁ := (rsum hb hs ha).mul_left u
  have h₂ := (rsum hb hs hb').mul_left v
  simp only [semicircleAvgRTransform, smul_eq_mul, ← tsum_mul_left, ← h₁.tsum_add h₂]
  apply Summable.tsum_le_tsum _ (rsum hb hs h) (h₁.add h₂)
  intro j
  have e := (convexOn_pow (𝕜 := ℝ) j).2 (mem_Ici.mpr ha.1) (mem_Ici.mpr hb'.1) hu hv huv
  simp only [smul_eq_mul] at e
  change rCoeff β j * _ ≤ u * (rCoeff β j * _) + v * (rCoeff β j * _)
  convert mul_le_mul_of_nonneg_left e (coeff_nn hb j) using 1
  ring

theorem semicircleAvgRTransform_tangent (hb : 0 < β) (hs : Summable (rTerm β r))
    (hx : 0 ≤ x) (h : x ≤ y) (hy : y < r) :
    semicircleAvgRTransform β x + rTransformDeriv β x * (y - x) ≤
      semicircleAvgRTransform β y := by
  rcases h.eq_or_lt with rfl | hxy
  · simp
  have hd := hasDerivAt_semicircleAvgRTransform hs (x := x)
    (by rw [abs_of_nonneg hx]; exact hxy.trans hy)
  have he := (rconvex hb hs).le_slope_of_hasDerivAt ⟨hx, h.trans hy.le⟩
    ⟨hx.trans h, hy.le⟩ hxy hd
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at he
  linarith

/-- Pointwise functional calculus inside the ball of convergence. -/
def baseR (β : ℝ) : B → B := (ofScalars B (rCoeff β)).sum

variable {g : B}

theorem analyticAt_baseR (hs : Summable (rTerm β r)) (hg : ‖g‖ < r) :
    AnalyticAt ℝ (baseR β) g := by
  have h := radius_bound B hs hg
  exact (FormalMultilinearSeries.hasFPowerSeriesOnBall _ (zero_le.trans_lt h)).analyticAt_of_mem
    (by simpa using h)

private def ev (i : Base) : B →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ i

private lemma coord (u : B) (i : Base) : |u i| ≤ ‖u‖ :=
  u.norm_coe_le_norm i

theorem baseR_apply (hs : Summable (rTerm β r)) (hg : ‖g‖ < r) (i : Base) :
    baseR β g i = semicircleAvgRTransform β (g i) := by
  have h := radius_bound B hs hg
  have ht := (ofScalars B (rCoeff β)).summable (x := g) (by simpa using h)
  change ev i (∑' n, ofScalars B (rCoeff β) n (fun _ => g)) = _
  rw [(ev i).map_tsum ht]
  apply tsum_congr
  intro n
  rw [ofScalars_apply_eq]
  rfl

theorem baseR_fderiv (hs : Summable (rTerm β r)) (hg : ‖g‖ < r) (v : B) (i : Base) :
    fderiv ℝ (baseR β) g v i = rTransformDeriv β (g i) * v i := by
  have hd := (ev i).hasFDerivAt.comp g (analyticAt_baseR hs hg).differentiableAt.hasFDerivAt
  have ht := (hasDerivAt_semicircleAvgRTransform hs ((coord g i).trans_lt hg)).hasFDerivAt
  have he := (ht.comp g (ev i).hasFDerivAt).congr_of_eventuallyEq
    (f₁ := ev i ∘ baseR β) (by
      filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hg)] with u hu
      exact baseR_apply hs hu i)
  rw [mul_comm]
  exact DFunLike.congr_fun (hd.unique he) v

/-! ## Uniform iteration on the continuous base -/

private lemma slack_le {a b ε : ℝ} (he : 0 < ε) (hb : 0 < b) (ha : a ≤ b) :
    a - ε ≤ (1 - ε / b) * a := by
  rw [sub_mul, one_mul, sub_le_sub_iff_left]
  exact (mul_le_mul_of_nonneg_left ha (div_pos he hb).le).trans_eq (div_mul_cancel₀ _ hb.ne')

/-- Convexity shrinks the distance between iterates relative to the remaining gap.
This gives a uniform limit even though a pointwise supremum need not be continuous. -/
private theorem uniform_picard {F : B → B} {b : B} {ε : ℝ}
    (hb : 0 ≤ ⇑b) (he : 0 < ε)
    (hm : ∀ {u : B}, ⇑u ∈ Icc 0 ⇑b → ⇑(F u) ∈ Icc 0 ⇑b)
    (hmono : ∀ {u v : B}, ⇑u ∈ Icc 0 ⇑b → ⇑v ∈ Icc 0 ⇑b → ⇑u ≤ ⇑v → ⇑(F u) ≤ ⇑(F v))
    (hs : ∀ i, F b i + ε ≤ b i)
    (hconv : ∀ {u : B}, ⇑u ∈ Icc 0 ⇑b → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      ⇑(F ((1 - t) • u + t • b)) ≤ ⇑((1 - t) • F u + t • F b))
    (hc : ∀ {u : B}, ⇑u ∈ Icc 0 ⇑b → ContinuousAt F u) :
    ∃ g : B, ⇑g ∈ Icc 0 ⇑b ∧ F g = g ∧
      ∀ v : B, ⇑v ∈ Icc 0 ⇑b → F v = v → v = g := by
  let q := 1 - ε / ‖b‖
  have top : ⇑b ∈ Icc 0 ⇑b := ⟨hb, le_rfl⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty Base)
  have hε : ε ≤ ‖b‖ :=
    (le_add_of_nonneg_left ((hm top).1 i)).trans ((hs i).trans (b.apply_le_norm i))
  have hpos := he.trans_le hε
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hpos).mpr hε)
  have hq' : q < 1 := sub_lt_self _ (div_pos he hpos)
  have mem (n : ℕ) {u : B} (hu : ⇑u ∈ Icc 0 ⇑b) : ⇑(F^[n] u) ∈ Icc 0 ⇑b := by
    induction n with
    | zero => exact hu
    | succ n ih => rw [Function.iterate_succ_apply']; exact hm ih
  have hz (n : ℕ) : ⇑(F^[n] 0) ∈ Icc 0 ⇑b := mem n ⟨le_rfl, hb⟩
  have shrink (n : ℕ) (x : B) (hx : ⇑x ∈ Icc 0 ⇑b) :
      ⇑(F^[n] 0) ≤ ⇑(F^[n] x) ∧
      ⇑(F^[n] x) ≤ ⇑((1 - q ^ n) • F^[n] 0 + q ^ n • b) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have ht := pow_le_one₀ hq hq'.le (n := n)
      have ht₀ := pow_nonneg hq n
      have hmix : ⇑((1 - q ^ n) • F^[n] 0 + q ^ n • b) ∈ Icc 0 ⇑b :=
        convex_Icc _ _ (hz n) top (sub_nonneg.mpr ht) ht₀ (sub_add_cancel _ _)
      refine ⟨hmono (hz n) (mem n hx) ih.1, (hmono (mem n hx) hmix ih.2).trans
        ((hconv (hz n) ht₀ ht).trans ?_)⟩
      intro j
      let a := F (F^[n] 0) j
      have ha : 0 ≤ a := (hm (hz n)).1 j
      have hsl : F b j - a ≤ q * (b j - a) := by
        refine le_trans ?_ (slack_le he hpos ((sub_le_self _ ha).trans (b.apply_le_norm j)))
        linarith only [hs j]
      change (1 - q ^ n) * a + q ^ n * F b j ≤ (1 - q ^ (n + 1)) * a + q ^ (n + 1) * b j
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_left hsl ht₀]
  have bound (n : ℕ) (x : B) (hx : ⇑x ∈ Icc 0 ⇑b) :
      dist (F^[n] x) (F^[n] 0) ≤ q ^ n * ‖b‖ := by
    rw [dist_eq_norm, ContinuousMap.norm_le_of_nonempty]
    intro j
    obtain ⟨hl, hu⟩ := shrink n x hx
    rw [_root_.sub_apply, Real.norm_of_nonneg (sub_nonneg.mpr (hl j))]
    have ht : F^[n] x j ≤ (1 - q ^ n) * F^[n] 0 j + q ^ n * b j := hu j
    change F^[n] x j - F^[n] 0 j ≤ _
    have hj : 0 ≤ F^[n] 0 j := (hz n).1 j
    linarith only [ht, mul_le_mul_of_nonneg_left
      ((sub_le_self (b j) hj).trans (b.apply_le_norm j)) (pow_nonneg hq n)]
  have ht : Tendsto (fun n : ℕ => q ^ n * ‖b‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const ‖b‖
  have hca : CauchySeq (fun n => F^[n] 0) := by
    apply Metric.cauchySeq_iff'.mpr
    intro e he'
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds he')).exists
    refine ⟨N, ?_⟩
    intro m hmN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmN
    rw [Function.iterate_add_apply]
    exact (bound N _ (hz k)).trans_lt hN
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hca
  have hg' : ⇑g ∈ Icc 0 ⇑b := by
    have hlim (j : Base) := (ev j).continuous.continuousAt.tendsto.comp hg
    exact ⟨fun j => ge_of_tendsto' (hlim j) fun n => (hz n).1 j,
      fun j => le_of_tendsto' (hlim j) fun n => (hz n).2 j⟩
  refine ⟨g, hg', tendsto_nhds_unique ((hc hg').tendsto.comp hg) ?_, ?_⟩
  · simpa only [Function.comp_def, Function.iterate_succ_apply'] using
      (hg.comp (tendsto_add_atTop_nat 1))
  · intro v hv heq
    have hd : Tendsto (fun n : ℕ => dist v (F^[n] 0)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
      simpa only [Function.iterate_fixed heq] using bound n v hv
    exact dist_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.dist hg) hd)

/-- The ball of radius `t` in the sup norm weighted by `h`. -/
def gapBall (h : B) (t : ℝ) (v : B) : Prop := ∀ i, |v i| ≤ t * h i

private theorem neumann_bijective {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E →L[ℝ] E} (hs : Summable (fun n : ℕ => D ^ n)) :
    Function.Bijective (1 - D : E →L[ℝ] E) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨⇑(∑' n : ℕ, D ^ n), ?_, ?_⟩
  · exact fun v => DFunLike.congr_fun hs.tsum_pow_mul_one_sub v
  · exact fun v => DFunLike.congr_fun hs.one_sub_mul_tsum_pow v

private theorem linear_gap {D : B →L[ℝ] B} {h : B} {ε : ℝ}
    (he : 0 < ε) (hh : ∀ i, ε ≤ h i)
    (hp : ∀ v : B, 0 ≤ ⇑v → 0 ≤ ⇑(D v)) (hd : ∀ i, D h i ≤ h i - ε) :
    let q := 1 - ε / ‖h‖
    0 ≤ q ∧ q < 1 ∧ (∀ t ≥ 0, ∀ v, gapBall h t v → gapBall h (q * t) (D v)) ∧
      Function.Bijective (1 - D : B →L[ℝ] B) := by
  let q := 1 - ε / ‖h‖
  obtain ⟨i⟩ := (inferInstance : Nonempty Base)
  have hε := (hh i).trans (h.apply_le_norm i)
  have hpos := he.trans_le hε
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hpos).mpr hε)
  have hq' : q < 1 := sub_lt_self _ (div_pos he hpos)
  have step (t : ℝ) (ht : 0 ≤ t) (v : B) (hv : gapBall h t v) :
      gapBall h (q * t) (D v) := by
    intro j
    have hl := hp (t • h + v) (fun k => by
      change 0 ≤ t * h k + v k
      linarith only [(abs_le.mp (hv k)).1]) j
    have hu := hp (t • h - v) (fun k => sub_nonneg.mpr (abs_le.mp (hv k)).2) j
    rw [map_add, map_smul] at hl
    rw [map_sub, map_smul] at hu
    change 0 ≤ t * D h j + D v j at hl
    change 0 ≤ t * D h j - D v j at hu
    rw [mul_comm q, mul_assoc]
    exact (abs_le.mpr ⟨by linarith only [hl], sub_nonneg.mp hu⟩).trans
      (mul_le_mul_of_nonneg_left ((hd j).trans (slack_le he hpos (h.apply_le_norm j))) ht)
  refine ⟨hq, hq', step, ?_⟩
  have bound (v : B) (n : ℕ) : gapBall h (q ^ n * (‖v‖ / ε)) ((D ^ n) v) := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, one_mul]
      intro j
      exact (coord v j).trans ((div_mul_cancel₀ ‖v‖ he.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (hh j) (by positivity)))
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_assoc]
      exact step _ (by positivity) _ ih
  have hs : Summable (fun n : ℕ => D ^ n) := by
    refine Summable.of_norm_bounded (f := fun n : ℕ => D ^ n)
      ((summable_geometric_of_lt_one hq hq').mul_left (‖h‖ / ε)) ?_
    intro n
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [ContinuousMap.norm_le_of_nonempty]
    intro j
    refine ((bound v n j).trans (mul_le_mul_of_nonneg_left (h.apply_le_norm j)
      (by positivity))).trans_eq ?_
    ring
  exact neumann_bijective hs

section OperatorAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A small positive multiple of a coercive operator lies within one of the identity.
The Neumann series thus gives its inverse inside the operator algebra. -/
private theorem coercive_unit {D : Subalgebra ℝ (H →L[ℝ] H)} [CompleteSpace D]
    {T : D} {c : ℝ} (hc : 0 < c) (h : OpCoercive T.val c) : IsUnit T := by
  let t := c / (‖T.val‖ ^ 2 + c ^ 2 + 1)
  have ht : 0 < t := by unfold t; positivity
  have he : t * (‖T.val‖ ^ 2 + c ^ 2 + 1) = c := div_mul_cancel₀ _ (by positivity)
  have htc : t * c ≤ 1 := by
    unfold t
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖T.val‖]
  have hn : ‖1 - t • T‖ < 1 := by
    have hq : Real.sqrt (1 - t * c) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      nlinarith
    refine lt_of_le_of_lt ?_ hq
    change ‖(1 : H →L[ℝ] H) - t • T.val‖ ≤ _
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    rw [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr htc), norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
    have hx := h x
    rw [real_inner_self_eq_norm_sq] at hx
    have hl : t * ‖T.val‖ ^ 2 ≤ c := by
      rw [← he]
      exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
    have hle := pow_le_pow_left₀ (norm_nonneg _) (T.val.le_opNorm x) 2
    rw [mul_pow] at hle
    linarith only [mul_le_mul_of_nonneg_left hx ht.le,
      mul_le_mul_of_nonneg_left hle (sq_nonneg t),
      mul_le_mul_of_nonneg_left hl (show 0 ≤ t * ‖x‖ ^ 2 by positivity)]
  have hu := isUnit_one_sub_of_norm_lt_one hn
  rw [sub_sub_cancel] at hu
  simpa only [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using
    ((isUnit_iff_ne_zero.mpr (inv_ne_zero ht.ne')).map (algebraMap ℝ D)).mul hu

end OperatorAlgebra

/-! ## Corner operators -/

/-- A representation of the continuous base and a positive conditional expectation on
a closed operator algebra containing the deterministic data. The expectation uses the
ambient normalization before restriction to the corner. -/
structure SubordinationModel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  P : H →L[ℝ] H
  A : H →L[ℝ] H
  proj : P * P = P
  symP : SymOp P
  symA : SymOp A
  leftA : P * A = A
  rightA : A * P = A
  mulBase : B →ₐ[ℝ] (H →L[ℝ] H)
  contractive : ∀ u, ‖mulBase u‖ ≤ ‖u‖
  symBase : ∀ u, SymOp (mulBase u)
  posBase : ∀ u : B, 0 ≤ ⇑u → PosOp (mulBase u)
  dom : Subalgebra ℝ (H →L[ℝ] H)
  closed : IsClosed (dom : Set (H →L[ℝ] H))
  memP : P ∈ dom
  memA : A ∈ dom
  memBase : ∀ u, mulBase u ∈ dom
  E : dom →L[ℝ] B
  positive : ∀ T : dom, PosOp T.val → 0 ≤ ⇑(E T)
  bimodule : ∀ u T v, E (⟨mulBase u, memBase u⟩ * T * ⟨mulBase v, memBase v⟩) =
    u * E T * v
  unital : E 1 = 1
  mass : ∀ i, E ⟨P, memP⟩ i = 1 / 6
  τ : B →L[ℝ] ℝ
  state_pos : ∀ u : B, 0 ≤ ⇑u → 0 ≤ τ u
  state_one : τ 1 = 1

namespace SubordinationModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (M : SubordinationModel H)

local notation "Op" => H →L[ℝ] H

/-- The expectation recovers each continuous multiplier. -/
theorem E_mulBase (u : B) : M.E ⟨M.mulBase u, M.memBase u⟩ = u := by
  have he : (⟨M.mulBase 1, M.memBase 1⟩ : M.dom) = 1 := Subtype.ext (map_one M.mulBase)
  simpa only [he, mul_one, M.unital] using M.bimodule u 1 1

/-- Compression of base multiplication. -/
def C : B →L[ℝ] (Op) :=
  (ContinuousLinearMap.mulLeftRight ℝ _ M.P M.P).comp
    (M.mulBase.toLinearMap.mkContinuous 1 (by simpa using M.contractive))

/-- Compression with codomain restricted to the expectation algebra. -/
def compression : B →L[ℝ] M.dom :=
  M.C.codRestrict M.dom.toSubmodule fun u =>
    M.dom.mul_mem (M.dom.mul_mem M.memP (M.memBase u)) M.memP

/-- The projection in the expectation algebra. -/
def projection : M.dom := ⟨M.P, M.memP⟩

/-- Expectation after cutting down to the corner. -/
def Q : M.dom →L[ℝ] B :=
  M.E.comp (ContinuousLinearMap.mulLeftRight ℝ _ M.projection M.projection)

theorem C_apply (u : B) : M.C u = M.P * M.mulBase u * M.P := rfl

theorem Q_apply (T : M.dom) : M.Q T = M.E (M.projection * T * M.projection) := rfl

theorem Q_one (i : Base) : M.Q 1 i = 1 / 6 := by
  have hp : M.projection * M.projection = M.projection := Subtype.ext M.proj
  rw [Q_apply, mul_one, hp]
  exact M.mass i

theorem C_one : M.C 1 = M.P := by rw [C_apply, map_one, mul_one, M.proj]

theorem form_P (a b : H) : ⟪M.P a, M.P b⟫ = ⟪a, M.P b⟫ := by
  rw [M.symP]
  change ⟪a, (M.P * M.P) b⟫ = _
  rw [M.proj]

theorem form_C (u : B) (a b : H) : ⟪a, M.C u b⟫ = ⟪M.P a, M.mulBase u (M.P b)⟫ :=
  (M.symP _ _).symm

theorem mono_C {u v : B} (h : ⇑u ≤ ⇑v) : OpLe (M.C u) (M.C v) := by
  intro a
  rw [form_C, form_C]
  have ht := M.posBase (v - u) (sub_nonneg.mpr h) (M.P a)
  rwa [map_sub, _root_.sub_apply, inner_sub_right, sub_nonneg] at ht

theorem mono_Q {S T : M.dom} (h : OpLe S.val T.val) : ⇑(M.Q S) ≤ ⇑(M.Q T) := by
  have hp : PosOp (M.P * (T.val - S.val) * M.P) := by
    intro a
    change 0 ≤ ⟪a, M.P ((T.val - S.val) (M.P a))⟫
    rw [← M.symP, _root_.sub_apply, inner_sub_right]
    exact sub_nonneg.mpr (h _)
  have ht := M.positive (M.projection * (T - S) * M.projection) hp
  change 0 ≤ ⇑(M.Q (T - S)) at ht
  rw [map_sub] at ht
  exact sub_nonneg.mp ht

/-- Extended precision, equal to the identity on the complementary subspace. -/
def prec (w : ℝ) (u : B) : Op := w • M.P - M.A - M.C u + (1 - M.P)

/-- The same precision in the closed algebra, where inversion is analytic. -/
def pencil (w : ℝ) (u : B) : M.dom :=
  w • M.projection - ⟨M.A, M.memA⟩ - M.compression u + (1 - M.projection)

theorem pencil_val (w : ℝ) (u : B) : (M.pencil w u).val = M.prec w u := rfl

/-- The inverse in the corner, extended by zero. -/
def cornerInverse (w : ℝ) (u : B) : M.dom :=
  M.projection * Ring.inverse (M.pencil w u) * M.projection

private lemma inv_apply {w : ℝ} {u : B} (hu : IsUnit (M.pencil w u)) (a : H) :
    M.prec w u ((Ring.inverse (M.pencil w u)).val a) = a := by
  change (M.pencil w u * Ring.inverse (M.pencil w u)).val a = a
  rw [Ring.mul_inverse_cancel _ hu]
  rfl

private lemma inv_val {w : ℝ} {u : B} (hu : IsUnit (M.pencil w u)) :
    (Ring.inverse (M.pencil w u)).val = Ring.inverse (M.prec w u) := by
  have ht : IsUnit (M.prec w u) := hu.map M.dom.valA
  apply ht.mul_left_cancel
  rw [Ring.mul_inverse_cancel _ ht]
  exact congrArg Subtype.val (Ring.mul_inverse_cancel _ hu)

/-- The supersolution associated to the deterministic majorant. -/
def starValue (z : ℝ) (d : B) := M.E (M.cornerInverse z d)

/-- The base subordination map. -/
def F (β w : ℝ) (u : B) := M.Q (Ring.inverse (M.pencil w (baseR β u)))

theorem form_prec (w : ℝ) (u : B) (a b : H) :
    ⟪a, M.prec w u b⟫ = w * ⟪a, M.P b⟫ - ⟪a, M.A b⟫ -
      ⟪a, M.C u b⟫ + (⟪a, b⟫ - ⟪a, M.P b⟫) := by
  simp only [prec, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, inner_add_right,
    inner_sub_right, real_inner_smul_right, one_apply_eq_self]

theorem sym_prec (w : ℝ) (u : B) : SymOp (M.prec w u) := by
  intro a b
  rw [real_inner_comm, form_prec, form_prec, form_C, form_C, real_inner_comm b a,
    real_inner_comm (M.P a) b, M.symP, real_inner_comm (M.A a) b, M.symA,
    real_inner_comm (M.mulBase u (M.P a)) (M.P b), M.symBase]

theorem commute_prec (w : ℝ) (u : B) : M.P * M.prec w u = M.prec w u * M.P := by
  simp only [prec, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    M.proj, M.leftA, M.rightA, C_apply, ← mul_assoc, mul_one, one_mul]
  rw [mul_assoc (M.P * M.mulBase u), M.proj]

theorem order_prec {w z : ℝ} {u v : B} (hw : z ≤ w) (hu : ⇑u ≤ ⇑v) :
    OpLe (M.prec z v) (M.prec w u) := by
  intro a
  rw [form_prec, form_prec]
  have hp : 0 ≤ ⟪a, M.P a⟫ := by rw [← M.form_P]; exact real_inner_self_nonneg
  linarith only [M.mono_C hu a, mul_le_mul_of_nonneg_right hw hp]

/-- The original coercivity condition only tests vectors fixed by the projection. -/
def CornerBound (z : ℝ) (d : B) (c : ℝ) : Prop :=
  ∀ a, M.P a = a → c * ⟪a, a⟫ ≤ ⟪a, (z • M.P - M.A - M.C d) a⟫

theorem coercive {z c : ℝ} {d : B} (h : M.CornerBound z d c) :
    OpCoercive (M.prec z d) (min c 1) := by
  intro a
  have he : M.P (M.P a) = M.P a := DFunLike.congr_fun M.proj a
  have ha : M.A (M.P a) = M.A a := DFunLike.congr_fun M.rightA a
  have hb : M.P (M.A a) = M.A a := DFunLike.congr_fun M.leftA a
  have ht := h (M.P a) he
  rw [_root_.sub_apply, _root_.sub_apply, _root_.smul_apply, inner_sub_right,
    inner_sub_right, real_inner_smul_right, form_C, he, ha, M.symP a (M.A a), hb] at ht
  have hs : 0 ≤ ⟪a - M.P a, a - M.P a⟫ := real_inner_self_nonneg
  rw [inner_sub_right, inner_sub_left, inner_sub_left, real_inner_comm a (M.P a),
    M.form_P] at hs
  rw [form_prec, form_C]
  rw [M.form_P] at ht
  linarith only [ht, mul_le_mul_of_nonneg_right (min_le_left c 1)
    (show 0 ≤ ⟪a, M.P a⟫ by rw [← M.form_P]; exact real_inner_self_nonneg),
    mul_le_mul_of_nonneg_right (min_le_right c 1) hs, hs]

private lemma norm_inverse_lower {S R : Op} (hr : ∀ a, S (R a) = a) (a : H) :
    (1 / (‖S‖ + 1) ^ 2) * ⟪a, a⟫ ≤ ⟪R a, R a⟫ := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, div_mul_eq_mul_div, one_mul,
    div_le_iff₀ (by positivity), ← mul_pow]
  have h := S.le_opNorm (R a)
  rw [hr] at h
  exact pow_le_pow_left₀ (norm_nonneg _) (by nlinarith [norm_nonneg (R a)]) 2

private theorem pencil_unit [CompleteSpace H] {w c : ℝ} {u : B}
    (hc : 0 < c) (h : OpCoercive (M.prec w u) c) : IsUnit (M.pencil w u) := by
  let : CompleteSpace M.dom := M.closed.completeSpace_coe
  exact coercive_unit hc h

private lemma inverse_range {w : ℝ} {u : B} (hu : IsUnit (M.prec w u)) (a : H) :
    M.P (Ring.inverse (M.prec w u) (M.P a)) = Ring.inverse (M.prec w u) (M.P a) := by
  have hi : Function.Injective (M.prec w u) := by
    have hl : Function.LeftInverse (Ring.inverse (M.prec w u) : Op) (M.prec w u) :=
      fun x => DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) x
    exact hl.injective
  apply hi
  rw [op_inverse_apply hu]
  change (M.prec w u * M.P) _ = _
  rw [← commute_prec, mul_apply_eq_comp, op_inverse_apply hu]
  exact DFunLike.congr_fun M.proj a

/-- Strict inverse comparison in the corner. Only the smaller precision needs
a lower bound, and the error term uses the norm of the larger precision. -/
theorem inverse_gap [CompleteSpace H] {w c δ : ℝ} {d u : B} (hc : 0 < c)
    (hd : OpCoercive (M.prec w d) c)
    (hu : IsUnit (M.pencil w u)) (hδ : 0 < δ) (h : ∀ i, u i + δ ≤ d i) (i : Base) :
    M.Q (Ring.inverse (M.pencil w u)) i + δ * (1 / (‖M.prec w u‖ + 1) ^ 2) / 6 ≤
      M.starValue w d i := by
  let S := M.prec w u
  let R := Ring.inverse (M.pencil w u)
  let T := Ring.inverse (M.pencil w d)
  let k := δ * (1 / (‖S‖ + 1) ^ 2)
  have hs : ∀ a, S (R.val a) = a := M.inv_apply hu
  have hform : OpLe (M.P * (R.val + k • 1) * M.P) (M.P * T.val * M.P) := by
    intro a
    let b := R.val (M.P a)
    have hb : M.P b = b := by
      unfold b R
      rw [M.inv_val hu]
      exact M.inverse_range (hu.map M.dom.valA) a
    have hl := M.mono_C (u := u + δ • 1) (v := d) (by
      intro j
      change u j + δ * 1 ≤ d j
      simpa using h j) b
    rw [map_add, map_smul, M.C_one, _root_.add_apply, _root_.smul_apply, inner_add_right,
      real_inner_smul_right, hb] at hl
    have hq := op_inverse_square (M.sym_prec w d) (hd.posOp hc.le)
      (M.inv_apply (M.pencil_unit hc hd)) (M.P a) b
    have he := M.form_prec w u b b
    change ⟪b, S (R.val (M.P a))⟫ = _ at he
    rw [hs, real_inner_comm (M.P a) b] at he
    rw [form_prec] at hq
    have hk : k * ⟪M.P a, M.P a⟫ ≤ δ * ⟪b, b⟫ := by
      unfold k
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_inverse_lower hs _) hδ.le
    change ⟪a, M.P (b + k • M.P a)⟫ ≤ ⟪a, M.P (T.val (M.P a))⟫
    rw [← M.symP, ← M.symP, inner_add_right, real_inner_smul_right]
    unfold T
    linarith only [hq, hk, he, hl]
  have hh := M.positive
    (M.projection * T * M.projection - M.projection * (R + k • 1) * M.projection) (by
    intro a
    change 0 ≤ ⟪a, (M.P * T.val * M.P - M.P * (R.val + k • 1) * M.P) a⟫
    rw [_root_.sub_apply, inner_sub_right]
    exact sub_nonneg.mpr (hform a)) i
  rw [map_sub] at hh
  change 0 ≤ M.starValue w d i - M.Q (R + k • 1) i at hh
  rw [map_add, map_smul] at hh
  change 0 ≤ M.starValue w d i - (M.Q R i + k * M.Q 1 i) at hh
  rw [M.Q_one] at hh
  change M.Q R i + k / 6 ≤ _
  linarith only [hh]

/-- Scalar and deterministic input to the resolvent test. -/
structure Test (β z : ℝ) (d : B) (c δ m r : ℝ) : Prop where
  beta : 0 < β
  pos : 0 < c
  bound : M.CornerBound z d c
  gap : 0 < δ
  interior : m < r
  summable : Summable (rTerm β r)
  upper : ∀ i, M.starValue z d i ≤ m
  strict : ∀ i, semicircleAvgRTransform β (M.starValue z d i) + δ ≤ d i

variable {M} {z w c δ m : ℝ} {d u v : B}

namespace Test

variable (h : M.Test β z d c δ m r)
include h

theorem init : OpCoercive (M.prec z d) (min c 1) := M.coercive h.bound

theorem init_pos : 0 < min c 1 := lt_min h.pos one_pos

variable [CompleteSpace H]

theorem endpoint : 0 ≤ ⇑(M.starValue z d) := by
  have hp := op_inverse_pos (h.init.posOp h.init_pos.le)
    (M.inv_apply (M.pencil_unit h.init_pos h.init))
  apply M.positive
  intro a
  change 0 ≤ ⟪a, M.P ((Ring.inverse (M.pencil z d)).val (M.P a))⟫
  rw [← M.symP]
  exact hp _

theorem top_mem : ⇑(M.starValue z d) ∈ Icc 0 ⇑(M.starValue z d) := ⟨h.endpoint, le_rfl⟩

omit [CompleteSpace H] in
theorem small (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d)) : ‖u‖ < r := by
  refine lt_of_le_of_lt ((ContinuousMap.norm_le_of_nonempty u).mpr ?_) h.interior
  intro i
  rw [Real.norm_of_nonneg (hu.1 i)]
  exact (hu.2 i).trans (h.upper i)

omit [CompleteSpace H] in
theorem inside (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d)) (i : Base) : u i ∈ Icc 0 r :=
  ⟨hu.1 i, ((le_abs_self _).trans (coord u i)).trans (h.small hu).le⟩

omit [CompleteSpace H] in
theorem mono_R (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d))
    (hv : ⇑v ∈ Icc 0 ⇑(M.starValue z d)) (huv : ⇑u ≤ ⇑v) : ⇑(baseR β u) ≤ ⇑(baseR β v) := by
  intro i
  rw [baseR_apply h.summable (h.small hu), baseR_apply h.summable (h.small hv)]
  exact rmono h.beta h.summable (h.inside hu i) (h.inside hv i) (huv i)

theorem margin (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d)) (i : Base) :
    baseR β u i + δ ≤ d i := by
  have ht := h.mono_R hu h.top_mem hu.2 i
  rw [baseR_apply h.summable (h.small h.top_mem)] at ht
  exact (add_le_add_left ht δ).trans (h.strict i)

theorem coercive (hw : z ≤ w) (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d)) :
    OpCoercive (M.prec w (baseR β u)) (min c 1) :=
  h.init.mono (M.order_prec hw (fun i => (le_add_of_nonneg_right h.gap.le).trans (h.margin hu i)))

theorem unit (hw : z ≤ w) (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d)) :
    IsUnit (M.pencil w (baseR β u)) :=
  M.pencil_unit h.init_pos (h.coercive hw hu)

/-- The inverse on the range solves both corner identities. -/
theorem inverse_spec (hw : z ≤ w) (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d)) :
    let T := w • M.P - M.A - M.C (baseR β u)
    let R := (M.cornerInverse w (baseR β u)).val
    T * R = M.P ∧ R * T = M.P := by
  let S := M.prec w (baseR β u)
  have hs : IsUnit S := (h.unit hw hu).map M.dom.valA
  have hc : M.P * S = S * M.P := M.commute_prec _ _
  have he : w • M.P - M.A - M.C (baseR β u) = S - (1 - M.P) :=
    (add_sub_cancel_right _ _).symm
  rw [cornerInverse, Subalgebra.coe_mul, Subalgebra.coe_mul, M.inv_val (h.unit hw hu)]
  rw [he]
  constructor
  · change (S - (1 - M.P)) * (M.P * Ring.inverse S * M.P) = M.P
    rw [sub_mul, sub_mul, one_mul, ← mul_assoc M.P (M.P * Ring.inverse S),
      ← mul_assoc M.P M.P, M.proj, sub_self, sub_zero, ← mul_assoc, ← mul_assoc, ← hc,
      mul_assoc M.P S, Ring.mul_inverse_cancel _ hs, mul_one, M.proj]
  · change M.P * Ring.inverse S * M.P * (S - (1 - M.P)) = M.P
    rw [mul_sub, mul_sub, mul_one, mul_assoc (M.P * Ring.inverse S) M.P M.P, M.proj,
      sub_self, sub_zero, mul_assoc, hc, ← mul_assoc, mul_assoc M.P (Ring.inverse S),
      Ring.inverse_mul_cancel _ hs, mul_one, M.proj]

theorem mono (hw : z ≤ w) (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d))
    (hv : ⇑v ∈ Icc 0 ⇑(M.starValue z d)) (huv : ⇑u ≤ ⇑v) :
    ⇑(M.F β w u) ≤ ⇑(M.F β w v) :=
  M.mono_Q (op_inverse_antitone (M.sym_prec _ _) ((h.coercive hw hv).posOp h.init_pos.le)
    (M.inv_apply (h.unit hw hv)) (M.inv_apply (h.unit hw hu))
    (M.order_prec le_rfl (h.mono_R hu hv huv)))

theorem lower (hw : z ≤ w) (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d)) :
    ∃ l : ℝ, 0 < l ∧ ∀ i, l ≤ M.F β w u i := by
  let S := M.prec w (baseR β u)
  let k := min c 1 * (1 / (‖S‖ + 1) ^ 2)
  have hk : 0 < k := mul_pos h.init_pos (by positivity)
  let R := Ring.inverse (M.pencil w (baseR β u))
  have hr : ∀ a, S (R.val a) = a := M.inv_apply (h.unit hw hu)
  have hl : OpLe (k • 1) R.val := by
    intro a
    have he := h.coercive hw hu (R.val a)
    change _ ≤ ⟪_, S _⟫ at he
    rw [hr, real_inner_comm a] at he
    change ⟪a, k • a⟫ ≤ _
    rw [real_inner_smul_right]
    unfold k
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (norm_inverse_lower hr a) h.init_pos.le).trans he
  refine ⟨k * (1 / 6), by positivity, fun i => ?_⟩
  have ht := M.mono_Q (S := k • 1) (T := R) hl i
  rw [map_smul] at ht
  rw [← M.Q_one i]
  exact ht

theorem strict_bound :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ≥ z, ∀ u : B, ⇑u ∈ Icc 0 ⇑(M.starValue z d) →
      ∀ i, M.F β w u i + ε ≤ M.starValue z d i := by
  let b := M.starValue z d
  refine ⟨δ * (1 / (‖M.prec z (baseR β b)‖ + 1) ^ 2) / 6, ?_, ?_⟩
  · have := h.gap
    positivity
  intro w hw u hu i
  have ht := M.inverse_gap h.init_pos h.init (h.unit le_rfl h.top_mem) h.gap
    (h.margin h.top_mem) i
  refine (add_le_add_left ?_ _).trans ht
  exact M.mono_Q (op_inverse_antitone (M.sym_prec _ _) (h.coercive le_rfl h.top_mem |>.posOp
    h.init_pos.le) (M.inv_apply (h.unit le_rfl h.top_mem)) (M.inv_apply (h.unit hw hu))
    (M.order_prec hw (h.mono_R hu h.top_mem hu.2))) i

theorem convex (hw : z ≤ w) (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d))
    (hv : ⇑v ∈ Icc 0 ⇑(M.starValue z d)) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ⇑(M.F β w ((1 - t) • u + t • v)) ≤ ⇑((1 - t) • M.F β w u + t • M.F β w v) := by
  let a := (1 - t) • u + t • v
  let b := (1 - t) • baseR β u + t • baseR β v
  have hp := sub_nonneg.mpr ht'
  have he := sub_add_cancel (1 : ℝ) t
  have ha : ⇑a ∈ Icc 0 ⇑(M.starValue z d) := convex_Icc _ _ hu hv hp ht he
  have hab : ⇑(baseR β a) ≤ ⇑b := by
    intro i
    change baseR β a i ≤ (1 - t) * baseR β u i + t * baseR β v i
    rw [baseR_apply h.summable (h.small ha), baseR_apply h.summable (h.small hu),
      baseR_apply h.summable (h.small hv)]
    exact (rconvex h.beta h.summable).2 (h.inside hu i) (h.inside hv i) hp ht he
  have hb : ⇑b ≤ ⇑d := by
    intro i
    change (1 - t) * baseR β u i + t * baseR β v i ≤ d i
    have h₁ : baseR β u i ≤ d i := (le_add_of_nonneg_right h.gap.le).trans (h.margin hu i)
    have h₂ : baseR β v i ≤ d i := (le_add_of_nonneg_right h.gap.le).trans (h.margin hv i)
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hp, mul_le_mul_of_nonneg_left h₂ ht]
  have hc := h.init.mono (M.order_prec hw hb)
  have hr := M.inv_apply (M.pencil_unit h.init_pos hc)
  have hm := op_inverse_antitone (M.sym_prec _ _) (hc.posOp h.init_pos.le) hr
    (M.inv_apply (h.unit hw ha)) (M.order_prec le_rfl hab)
  have heq : (1 - t) • M.prec w (baseR β u) + t • M.prec w (baseR β v) = M.prec w b := by
    simp only [prec, b, map_add, map_smul]
    simp only [smul_sub, smul_add, sub_smul, one_smul]
    abel
  unfold F
  rw [← map_smul, ← map_smul, ← map_add]
  apply M.mono_Q
  intro x
  refine (hm x).trans ?_
  refine op_inverse_convex ht ht' (M.sym_prec _ _) ((h.coercive hw hu).posOp h.init_pos.le)
    (M.inv_apply (h.unit hw hu)) (M.sym_prec _ _) ((h.coercive hw hv).posOp h.init_pos.le)
    (M.inv_apply (h.unit hw hv)) ?_ x
  rw [heq]
  exact hr

end Test

/-- The two resolvent factors sandwich the compressed multiplier by `R'(u) v`. -/
def DF (M : SubordinationModel H) (β w : ℝ) (u : B) : B →L[ℝ] B :=
  let R := Ring.inverse (M.pencil w (baseR β u))
  M.Q.comp ((ContinuousLinearMap.mulLeftRight ℝ _ R R).comp
    (M.compression.comp (fderiv ℝ (baseR β) u)))

namespace Test

variable [CompleteSpace H] (h : M.Test β z d c δ m r)
include h

theorem derivative (hw : z ≤ w) (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d)) :
    HasFDerivAt (M.F β w) (M.DF β w u) u := by
  let : CompleteSpace M.dom := M.closed.completeSpace_coe
  let S := M.pencil w (baseR β u)
  let R := Ring.inverse S
  let L := M.compression.comp (fderiv ℝ (baseR β) u)
  have hi : HasFDerivAt Ring.inverse (-ContinuousLinearMap.mulLeftRight ℝ _ R R) S := by
    have ht : IsUnit S := h.unit hw hu
    unfold R
    simpa only [← Ring.inverse_unit, ht.unit_spec] using hasFDerivAt_ringInverse (𝕜 := ℝ) ht.unit
  have hd := M.compression.hasFDerivAt.comp u
    (analyticAt_baseR h.summable (h.small hu)).differentiableAt.hasFDerivAt
  have hp : HasFDerivAt (fun v => M.pencil w (baseR β v)) (-L) u :=
    (hd.const_sub (w • M.projection - ⟨M.A, M.memA⟩)).add_const (1 - M.projection)
  have he : M.DF β w u = M.Q.comp
      ((-ContinuousLinearMap.mulLeftRight ℝ _ R R).comp (-L)) := by
    apply ContinuousLinearMap.ext
    intro v
    let K := ContinuousLinearMap.mulLeftRight ℝ _ R R
    change M.Q (K (L v)) = M.Q (-(K (-(L v))))
    rw [map_neg K, neg_neg]
  rw [he]
  have hh := hi.comp u hp
  exact M.Q.hasFDerivAt.comp u hh

omit [CompleteSpace H] in
theorem derivative_apply (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d)) (v : B) (i : Base) :
    let R := Ring.inverse (M.pencil w (baseR β u))
    let a := fderiv ℝ (baseR β) u v
    a i = rTransformDeriv β (u i) * v i ∧ M.DF β w u v = M.Q (R * M.compression a * R) :=
  ⟨baseR_fderiv h.summable (h.small hu) v i, rfl⟩

theorem positive (hw : z ≤ w) (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d))
    (hv : 0 ≤ ⇑v) : 0 ≤ ⇑(M.DF β w u v) := by
  let R := Ring.inverse (M.pencil w (baseR β u))
  let a := fderiv ℝ (baseR β) u v
  have ha : 0 ≤ ⇑a := by
    intro i
    rw [show a i = _ from baseR_fderiv h.summable (h.small hu) v i]
    exact mul_nonneg (rTransformDeriv_nonneg h.beta _) (hv i)
  have ht := op_inverse_symm (M.sym_prec _ _) (M.inv_apply (h.unit hw hu))
  have hp : OpLe 0 (R.val * M.C a * R.val) := by
    intro x
    change ⟪x, (0 : H)⟫ ≤ ⟪x, R.val (M.C a (R.val x))⟫
    rw [inner_zero_right, ← ht, M.form_C]
    exact M.posBase a ha _
  have he := M.mono_Q (S := 0) (T := R * M.compression a * R) hp
  rw [map_zero] at he
  exact he

theorem tangent (hw : z ≤ w) (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d))
    (hv : 0 ≤ ⇑v) (hb : ⇑u + ⇑v ≤ ⇑(M.starValue z d)) :
    ⇑(M.DF β w u v) ≤ ⇑(M.F β w (u + v)) - ⇑(M.F β w u) := by
  let R := Ring.inverse (M.pencil w (baseR β u))
  let a := fderiv ℝ (baseR β) u v
  have hv' : ⇑(u + v) ∈ Icc 0 ⇑(M.starValue z d) := ⟨add_nonneg hu.1 hv, hb⟩
  have hm : ⇑a ≤ ⇑(baseR β (u + v) - baseR β u) := by
    intro i
    have he := semicircleAvgRTransform_tangent h.beta h.summable (hu.1 i)
      (show u i ≤ (u + v) i from le_add_of_nonneg_right (hv i))
      ((le_abs_self _).trans_lt ((coord _ i).trans_lt (h.small hv')))
    change fderiv ℝ (baseR β) u v i ≤ baseR β (u + v) i - baseR β u i
    rw [baseR_fderiv h.summable (h.small hu), baseR_apply h.summable (h.small hv'),
      baseR_apply h.summable (h.small hu)]
    rw [FunLike.coe_add, Pi.add_apply, add_sub_cancel_left] at he
    rw [FunLike.coe_add, Pi.add_apply]
    linarith only [he]
  have ht := op_inverse_symm (M.sym_prec _ _) (M.inv_apply (h.unit hw hu))
  have hh := op_inverse_minorant (M.sym_prec _ _) (M.inv_apply (h.unit hw hu))
    (M.sym_prec _ _) ((h.coercive hw hv').posOp h.init_pos.le) (M.inv_apply (h.unit hw hv'))
  have he : M.prec w (baseR β u) - M.prec w (baseR β (u + v)) =
      M.C (baseR β (u + v) - baseR β u) := by rw [map_sub]; unfold prec; abel
  rw [he] at hh
  have hl : OpLe (R.val + R.val * M.C a * R.val)
      (Ring.inverse (M.pencil w (baseR β (u + v)))).val := by
    intro x
    refine le_trans ?_ (hh x)
    simp only [_root_.add_apply, mul_apply_eq_comp, inner_add_right, ← ht _ _, R]
    exact add_le_add le_rfl (M.mono_C hm _)
  have hq := M.mono_Q (S := R + R * M.compression a * R) hl
  rw [map_add, FunLike.coe_add] at hq
  exact le_sub_iff_add_le'.mpr hq


/-- The unique continuous solution has a uniform gap. In its gap-weighted sup norm
the derivative contracts, so the linearization is invertible on the whole base. -/
theorem fixed_point (hw : z ≤ w) :
    ∃ g : B, ⇑g ∈ Icc 0 ⇑(M.starValue z d) ∧ M.F β w g = g ∧
      (∀ v : B, ⇑v ∈ Icc 0 ⇑(M.starValue z d) → M.F β w v = v → v = g) ∧
      (∃ ε > 0, (∀ i, ε ≤ (M.starValue z d - g) i) ∧
        let a := M.starValue z d - g
        let q := 1 - ε / ‖a‖
        0 ≤ q ∧ q < 1 ∧ ∀ t ≥ 0, ∀ v, gapBall a t v → gapBall a (q * t) (M.DF β w g v)) ∧
      Function.Bijective (1 - M.DF β w g : B →L[ℝ] B) := by
  obtain ⟨ε, he, hs⟩ := h.strict_bound
  have maps {u : B} (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d)) :
      ⇑(M.F β w u) ∈ Icc 0 ⇑(M.starValue z d) := by
    obtain ⟨_, hl, hlo⟩ := h.lower hw hu
    exact ⟨fun i => hl.le.trans (hlo i),
      fun i => (le_add_of_nonneg_right he.le).trans (hs w hw u hu i)⟩
  obtain ⟨g, hg, hf, hu⟩ := uniform_picard h.endpoint he maps (h.mono hw)
    (hs w hw _ h.top_mem) (fun hv => h.convex hw hv h.top_mem)
    (fun hv => (h.derivative hw hv).continuousAt)
  let a := M.starValue z d - g
  have ha (i : Base) : ε ≤ a i := by
    have ht := hs w hw g hg i
    rw [hf] at ht
    exact le_sub_iff_add_le'.mpr ht
  have hd (i : Base) : M.DF β w g a i ≤ a i - ε := by
    have ht := h.tangent hw hg (v := a) (fun j => he.le.trans (ha j))
      (by change ⇑g + (⇑(M.starValue z d) - ⇑g) ≤ _; rw [add_sub_cancel])
    unfold a at ht
    rw [add_sub_cancel, hf] at ht
    change _ ≤ M.starValue z d i - g i - ε
    refine (ht i).trans ?_
    change M.F β w (M.starValue z d) i - g i ≤ _
    linarith only [hs w hw _ h.top_mem i]
  obtain ⟨h₀, h₁, hc, hb⟩ := linear_gap he ha (fun _ => h.positive hw hg) hd
  exact ⟨g, hg, hf, hu, ⟨ε, he, ha, h₀, h₁, hc⟩, hb⟩

omit h [CompleteSpace H] in
private lemma analytic_resolvent {D : Type*} [NormedRing D] [NormedAlgebra ℝ D]
    [CompleteSpace D] (P A : D) (L : B →L[ℝ] D) (Q : D →L[ℝ] B)
    (hr : AnalyticAt ℝ (baseR β) u)
    (hi : IsUnit (w • P - A - L (baseR β u) + (1 - P))) :
    AnalyticAt ℝ (fun p : ℝ × B =>
      Q (Ring.inverse (p.1 • P - A - L (baseR β p.2) + (1 - P)))) (w, u) := by
  let S := fun p : ℝ × B => p.1 • P - A - L (baseR β p.2) + (1 - P)
  have hp : AnalyticAt ℝ S (w, u) :=
    (((analyticAt_fst.smul analyticAt_const).sub analyticAt_const).sub
      ((L.analyticAt _).comp (hr.comp analyticAt_snd))).add analyticAt_const
  have hinv : AnalyticAt ℝ Ring.inverse (S (w, u)) := analyticAt_inverse hi.unit
  exact (Q.analyticAt _).comp (hinv.comp hp)

theorem analytic_F (hw : z ≤ w) (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d)) :
    AnalyticAt ℝ (fun p : ℝ × B => M.F β p.1 p.2) (w, u) := by
  let : CompleteSpace M.dom := M.closed.completeSpace_coe
  exact analytic_resolvent M.projection ⟨M.A, M.memA⟩ M.compression M.Q
    (analyticAt_baseR h.summable (h.small hu)) (h.unit hw hu)

end Test

/-! ## Analytic continuation -/

private lemma inverse_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {a : E} (hf : AnalyticAt ℝ f a)
    (hb : Function.Bijective (fderiv ℝ f a)) :
    ∃ g : E → E, AnalyticAt ℝ g (f a) ∧ g (f a) = a ∧ ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
  let L := fderiv ℝ f a
  let i := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hd : HasStrictFDerivAt f i.toContinuousLinearMap a := hf.hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph f
  have hx : a ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  have hy : f a ∈ R.target := R.map_source hx
  obtain ⟨p, hp⟩ := hf
  have he : p 1 = (continuousMultilinearCurryFin1 ℝ E E).symm i := by
    apply (continuousMultilinearCurryFin1 ℝ E E).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hp.hasFDerivAt.unique hd.hasFDerivAt
  exact ⟨R.symm, (R.hasFPowerSeriesAt_symm hx hp he).analyticAt, R.left_inv hx,
    (eventually_mem_set.mpr (R.open_target.mem_nhds hy)).mono fun _ h => R.right_inv h⟩

private lemma triangular {L : (ℝ × B) →L[ℝ] (ℝ × B)} {D : B →L[ℝ] B}
    (hf : ∀ p, (L p).1 = p.1) (hv : ∀ v, (L (0, v)).2 = D v)
    (hd : Function.Bijective D) : Function.Bijective L := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x, u⟩ hx
    have hz : x = 0 := (hf _).symm.trans (congrArg Prod.fst hx)
    subst x
    have he : D u = 0 := (hv _).symm.trans (congrArg Prod.snd hx)
    exact Prod.ext rfl (hd.1 (he.trans (map_zero D).symm))
  · rintro ⟨x, u⟩
    obtain ⟨v, he⟩ := hd.2 (u - (L (x, 0)).2)
    refine ⟨(x, 0) + (0, v), Prod.ext ?_ ?_⟩
    · rw [hf, Prod.fst_add]
      exact add_zero _
    · rw [map_add, Prod.snd_add, hv, he]
      exact add_sub_cancel _ _

private def residual (M : SubordinationModel H) (β : ℝ) (p : ℝ × B) : ℝ × B :=
  (p.1, p.2 - M.F β p.1 p.2)

namespace Test

variable [CompleteSpace H] (h : M.Test β z d c δ m r)
include h

private theorem germ (hw : z ≤ w) (hu : ⇑u ∈ Icc 0 ⇑(M.starValue z d))
    (he : M.F β w u = u) (hb : Function.Bijective (1 - M.DF β w u : B →L[ℝ] B)) :
    ∃ f : ℝ → B, AnalyticAt ℝ f w ∧ f w = u ∧ ∀ᶠ t in 𝓝 w, M.F β t (f t) = f t := by
  have ha := h.analytic_F hw hu
  have hr : AnalyticAt ℝ (M.residual β) (w, u) :=
    analyticAt_fst.prod (analyticAt_snd.sub ha)
  have hd := ha.differentiableAt.hasFDerivAt
  have hf := (hasFDerivAt_fst (𝕜 := ℝ) (p := (w, u))).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (w, u))).sub hd)
  have hl : fderiv ℝ (M.residual β) (w, u) = _ := hf.fderiv
  have hv := (hd.comp u (hasFDerivAt_prodMk_right w u)).unique (h.derivative hw hu)
  have hi : Function.Bijective (fderiv ℝ (M.residual β) (w, u)) := by
    rw [hl]
    refine triangular (fun _ => rfl) (fun v => ?_) hb
    rw [← hv]
    rfl
  obtain ⟨g, hg, hgu, hgr⟩ := inverse_germ hr hi
  have heq : M.residual β (w, u) = (w, 0) := Prod.ext rfl (sub_eq_zero.mpr he.symm)
  rw [heq] at hg hgu hgr
  refine ⟨fun t => (g (t, 0)).2, analyticAt_snd.comp (hg.comp (f := fun t => (t, 0))
    (analyticAt_id.prod analyticAt_const)), congrArg Prod.snd hgu, ?_⟩
  have ht : Tendsto (fun t : ℝ => (t, (0 : B))) (𝓝 w) (𝓝 (w, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually hgr] with t ht'
  have hx : (g (t, 0)).1 = t := congrArg Prod.fst ht'
  have hy : (g (t, 0)).2 - M.F β (g (t, 0)).1 (g (t, 0)).2 = 0 := congrArg Prod.snd ht'
  rw [hx] at hy
  exact (sub_eq_zero.mp hy).symm

private theorem local_solution (hw : z ≤ w) :
    ∃ f : ℝ → B, AnalyticAt ℝ f w ∧
      ∀ᶠ t in 𝓝 w, ⇑(f t) ∈ Icc 0 ⇑(M.starValue z d) ∧ M.F β t (f t) = f t := by
  obtain ⟨u, hu, he, _, ⟨ε, hε, hgap, _⟩, hb⟩ := h.fixed_point hw
  obtain ⟨f, hf, hfu, hfe⟩ := h.germ hw hu he hb
  obtain ⟨l, hl, hlo⟩ := h.lower hw hu
  rw [he] at hlo
  refine ⟨f, hf, ?_⟩
  have ht := hf.continuousAt.tendsto
  rw [hfu] at ht
  filter_upwards [hfe, ht.eventually (Metric.ball_mem_nhds u (lt_min hl hε))] with t hft hdist
  rw [dist_eq_norm] at hdist
  have hs (i : Base) : -min l ε < f t i - u i ∧ f t i - u i < min l ε :=
    abs_lt.mp ((coord (f t - u) i).trans_lt hdist)
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, hft⟩
  · change 0 ≤ f t i
    linarith only [(hs i).1, min_le_left l ε, hlo i]
  · have hh : ε ≤ M.starValue z d i - u i := hgap i
    linarith only [(hs i).2, min_le_right l ε, hh]

/-- A single analytic branch on a neighborhood of the closed ray. The germ at
the endpoint supplies the values to its left. -/
theorem analytic_solution :
    ∃ f : ℝ → B, AnalyticOnNhd ℝ f (Ici z) ∧
      AnalyticOnNhd ℝ (fun w => 6 * M.τ (f w)) (Ici z) ∧
      ∀ w ≥ z, ⇑(f w) ∈ Icc 0 ⇑(M.starValue z d) ∧ M.F β w (f w) = f w := by
  choose! g hg he using fun w (hw : z ≤ w) => h.local_solution hw
  let f := fun t => if z ≤ t then g t t else g z t
  have hf (t) (ht : z ≤ t) : ⇑(f t) ∈ Icc 0 ⇑(M.starValue z d) ∧ M.F β t (f t) = f t := by
    unfold f
    rw [ite_eq_left ht]
    exact (he t ht).self_of_nhds
  have ha : AnalyticOnNhd ℝ f (Ici z) := by
    intro w hw
    apply (hg w hw).congr
    have hm : ∀ᶠ t in 𝓝 w, z ≤ t ∨ w = z := by
      rcases eq_or_lt_of_le hw with e | e
      · exact Eventually.of_forall fun _ => Or.inr e.symm
      · exact (lt_mem_nhds e).mono fun _ ht => Or.inl ht.le
    filter_upwards [he w hw, hm] with t ht hzt
    by_cases hz : z ≤ t
    · obtain ⟨_, _, _, hu, _⟩ := h.fixed_point hz
      exact (hu _ ht.1 ht.2).trans (hu _ (hf t hz).1 (hf t hz).2).symm
    · unfold f
      rw [ite_eq_right hz, hzt.resolve_left hz]
  exact ⟨f, ha, fun w hw => analyticAt_const.mul ((M.τ.analyticAt _).comp (ha w hw)), hf⟩

end Test
end SubordinationModel

/-! ## A concrete separable model -/

namespace Diagonal

open TopologicalSpace

local notation "I" => Bool × ℕ
local notation "L" => lp (fun _ : I => ℝ) 2
local notation "D" => Bool → B

private theorem separable : SeparableSpace L := by
  let b : HilbertBasis I ℝ L := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ L)
  have hs := (Set.countable_range b).isSeparable.span (R := ℝ) |>.closure
  change IsSeparable (↑(Submodule.span ℝ (Set.range b)).topologicalClosure : Set L) at hs
  rw [b.dense_span, Submodule.top_coe] at hs
  exact isSeparable_univ_iff.mp hs

private def entry (u : D) (i : I) := u i.1 (denseSeq Base i.2)

private theorem entry_bound (u : D) (x : L) (i : I) :
    ‖entry u i * x i‖ ≤ ‖(‖u‖ • x : L) i‖ := by
  change _ ≤ ‖‖u‖ * x i‖
  rw [norm_mul, norm_mul, norm_norm]
  exact mul_le_mul_of_nonneg_right
    (((u i.1).norm_coe_le_norm _).trans (norm_le_pi_norm u _)) (norm_nonneg _)

private def diag (u : D) : L →L[ℝ] L :=
  LinearMap.mkContinuous (𝕜 := ℝ)
    { toFun := fun x : L =>
        (⟨fun i => entry u i * x i,
          (lp.memℓp (‖u‖ • x)).mono' (entry_bound u x)⟩ : L)
      map_add' := fun _ _ => lp.ext (funext fun _ => mul_add _ _ _)
      map_smul' := fun c _ => lp.ext (funext fun _ => mul_left_comm _ c _) }
    ‖u‖ fun x => (lp.norm_mono (by norm_num) (y := ‖u‖ • x) (entry_bound u x)).trans_eq
      (by rw [norm_smul, norm_norm])

private def rep : (D) →ₐ[ℝ] (L →L[ℝ] L) where
  toFun := diag
  map_one' := ContinuousLinearMap.ext fun x => lp.ext (funext fun i => one_mul (x i))
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => mul_assoc _ _ _)
  map_zero' := ContinuousLinearMap.ext fun x => lp.ext (funext fun i => zero_mul (x i))
  map_add' _ _ := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => add_mul _ _ _)
  commutes' _ := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)

private theorem rep_apply (u : D) (x : L) (i : I) : rep u x i = entry u i * x i := rfl

private theorem isometry : Isometry rep := by
  apply AddMonoidHomClass.isometry_of_norm
  intro u
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    exact fun x => (lp.norm_mono (by norm_num) (y := ‖u‖ • x) (entry_bound u x)).trans_eq
      (by rw [norm_smul, norm_norm])
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro k
  rw [ContinuousMap.norm_le_of_nonempty]
  intro s
  refine (denseRange_denseSeq Base).induction_on s
    (isClosed_le (u k).continuous.norm continuous_const) fun n => ?_
  let e : L := lp.single 2 (k, n) (1 : ℝ)
  have he : ‖e‖ = 1 := by rw [show ‖e‖ = _ from lp.norm_single (by norm_num) _ _, norm_one]
  have ht := (lp.norm_apply_le_norm (by norm_num) (rep u e) (k, n)).trans
    ((rep u).le_opNorm e)
  rw [he, mul_one, rep_apply, show e (k, n) = 1 from lp.single_apply_self _ _ _, mul_one] at ht
  exact ht

private theorem rep_nonneg (u : D) (h : PosOp (rep u)) (k : Bool) (s : Base) :
    0 ≤ u k s := by
  refine (denseRange_denseSeq Base).induction_on s
    (isClosed_le continuous_const (u k).continuous) fun n => ?_
  have ht := h (lp.single 2 (k, n) (1 : ℝ))
  rw [lp.inner_single_left, rep_apply, lp.single_apply_self, real_inner_comm,
    Real.inner_apply, mul_one, mul_one] at ht
  exact ht

private theorem rep_symm (u : D) : SymOp (rep u) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [rep_apply, rep_apply, Real.inner_apply, Real.inner_apply]
  ring

private def base : B →ₐ[ℝ] (L →L[ℝ] L) :=
  rep.comp (AlgHom.pi fun _ => AlgHom.id ℝ B)

private def proj : D := fun k => if k then 1 else 0

private def equiv := AlgEquiv.ofInjective rep isometry.injective

private def inverseOnRange {A R : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedRing R] [NormedAlgebra ℝ R] (f : A →ₐ[ℝ] R) (hf : Isometry f) :
    f.range →L[ℝ] A := by
  let e := AlgEquiv.ofInjective f hf.injective
  refine e.symm.toLinearMap.mkContinuous 1 ?_
  intro T
  rw [one_mul]
  obtain ⟨u, rfl⟩ := e.surjective T
  change ‖e.symm (e u)‖ ≤ ‖f u‖
  rw [e.symm_apply_apply, hf.norm_map_of_map_zero (map_zero f)]

private def symbols : rep.range →L[ℝ] (D) := inverseOnRange rep isometry

private theorem symbols_rep (u : D) : symbols (equiv u) = u := equiv.symm_apply_apply u

private def average : (D) →L[ℝ] B :=
  (1 / 6 : ℝ) • ContinuousLinearMap.proj true +
    (5 / 6 : ℝ) • ContinuousLinearMap.proj false

private theorem average_apply (u : D) (s : Base) :
    average u s = 1 / 6 * u true s + 5 / 6 * u false s := rfl

private def model : SubordinationModel L where
  P := rep proj
  A := 0
  proj := by rw [← map_mul]; congr 1; funext k; cases k <;> simp [proj]
  symP := rep_symm proj
  symA := by intro x y; simp
  leftA := mul_zero _
  rightA := zero_mul _
  mulBase := base
  contractive := by
    intro u
    change ‖rep (fun _ => u)‖ ≤ ‖u‖
    rw [isometry.norm_map_of_map_zero (map_zero rep)]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl
  symBase := fun u => rep_symm (fun _ => u)
  posBase := by
    intro u hu x
    rw [lp.inner_eq_tsum]
    apply tsum_nonneg
    intro i
    change 0 ≤ ⟪x i, u (denseSeq Base i.2) * x i⟫
    rw [Real.inner_apply, mul_left_comm]
    exact mul_nonneg (hu _) (mul_self_nonneg _)
  dom := rep.range
  closed := isometry.isClosedEmbedding.isClosed_range
  memP := ⟨proj, rfl⟩
  memA := rep.range.zero_mem
  memBase := fun u => ⟨fun _ => u, rfl⟩
  E := average.comp symbols
  positive := by
    intro T h s
    obtain ⟨u, rfl⟩ := equiv.surjective T
    change 0 ≤ average (symbols (equiv u)) s
    rw [symbols_rep, average_apply]
    exact add_nonneg (mul_nonneg (by norm_num) (rep_nonneg u h _ _))
      (mul_nonneg (by norm_num) (rep_nonneg u h _ _))
  bimodule := by
    intro u T v
    obtain ⟨f, rfl⟩ := equiv.surjective T
    change average (symbols (equiv (fun _ => u) * equiv f * equiv (fun _ => v))) =
      u * average (symbols (equiv f)) * v
    rw [← map_mul, ← map_mul, symbols_rep, symbols_rep]
    ext s
    simp only [average_apply, _root_.mul_apply, Pi.mul_apply]
    ring
  unital := by
    change average (symbols 1) = 1
    rw [← map_one equiv, symbols_rep]
    ext s
    norm_num [average_apply]
  mass := by
    intro s
    change average (symbols (equiv proj)) s = _
    rw [symbols_rep, average_apply]
    norm_num [proj]
  τ := ev ⟨0, by constructor <;> norm_num⟩
  state_pos := fun _ hu => hu _
  state_one := rfl

end Diagonal

/-- Two copies of a dense sequence act diagonally on a separable Hilbert space.
The first summand has mass one sixth. This witnesses the general model alone. -/
theorem exists_separable_subordinationModel :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : TopologicalSpace.SeparableSpace H),
      Nonempty (SubordinationModel H) :=
  ⟨lp (fun _ : Bool × ℕ => ℝ) 2, inferInstance, inferInstance, inferInstance,
    Diagonal.separable, ⟨Diagonal.model⟩⟩

open SubordinationModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : SubordinationModel H} {z c δ m K : ℝ} {d : B} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Resolvent test. Identification at infinity can use any interval solution,
without a choice of branch or regularity assumption on that solution. -/
theorem lem_edge_spectral_support (h : M.Test β z d c δ m r)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K)
    (he : ∀ᶠ w in atTop, ∃ g : B, ⇑g ∈ Icc 0 ⇑(M.starValue z d) ∧
      M.F β w g = g ∧ 6 * M.τ g = cauchyTransform μ w) :
    ∀ᵐ x ∂μ, x ≤ z := by
  obtain ⟨f, _, ha, hf⟩ := h.analytic_solution
  apply support_le_of_analyticOn_cauchy hm ha
  filter_upwards [he, eventually_ge_atTop z] with w hw hwz
  obtain ⟨g, hg, hge, hμ⟩ := hw
  obtain ⟨u, _, _, hu, _⟩ := h.fixed_point hwz
  rw [hu _ (hf w hwz).1 (hf w hwz).2, ← hu _ hg hge, hμ]

open Paley.Tree.Realization

/-! ## The quartet -/

/-- The second Chebyshev polynomial on the base. -/
def baseT₂ : B := ⟨fun i => 2 * (i : ℝ) ^ 2 - 1, by
  fun_prop⟩

/-- The deterministic comparison multiplier. -/
def quartetD : B := (qParamU : ℝ) • (1 : B) + (qParamV : ℝ) • baseT₂

private theorem tree_square :
    OpLe (X ^ 2) ((3 / 4 : ℝ) • (1 : TreeH →L[ℝ] TreeH)) := by
  have hs : SymOp X := by
    intro a b
    simp only [X, _root_.smul_apply, _root_.sum_apply, real_inner_smul_left,
      real_inner_smul_right, sum_inner, inner_sum, S_symm _ _ _]
  intro a
  let t := Real.sqrt 3 / 2
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ^ 2 = 3 / 4 := by
    unfold t
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hp := adjacency_bound 1 (by norm_num) (t • a + X a)
  have hn := adjacency_bound (-1) (by norm_num) (t • a - X a)
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, ← hs a (X a)] at hp hn
  rw [sq, mul_apply_eq_comp, ← hs, _root_.smul_apply, one_apply_eq_self, real_inner_smul_right,
    ← ht']
  apply le_of_mul_le_mul_left _ ht
  change 1 * _ ≤ t * _ at hp
  change -1 * _ ≤ t * _ at hn
  linarith only [hp, hn]

/-- The bicommutant of the tree adjacency operator. -/
def treeAlgebra : Subalgebra ℝ (TreeH →L[ℝ] TreeH) :=
  Subalgebra.centralizer ℝ (Subalgebra.centralizer ℝ {X} : Set (TreeH →L[ℝ] TreeH))

/-- The tree coordinate as an element of its operator algebra. -/
def treeCoordinate : treeAlgebra := ⟨X, by
  intro T hT
  exact (hT X (mem_singleton _)).symm⟩

private theorem inverse_mem_tree {T : TreeH →L[ℝ] TreeH} (ht : T ∈ treeAlgebra)
    (hu : IsUnit T) : Ring.inverse T ∈ treeAlgebra := by
  intro S hs
  have he : S * T = T * S := ht S hs
  apply hu.mul_left_cancel
  rw [← mul_assoc, ← he, mul_assoc S, Ring.mul_inverse_cancel _ hu, mul_one,
    ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]

/-- Deterministic data of the quartet model. The representation has unit `P`.
The line expectation is specified on represented operators in the domain of `E`
whose Fourier series converges absolutely. No resolvent identity or bound is assumed. -/
structure QuartetCorner (M : SubordinationModel H) where
  ρ : treeAlgebra →ₙₐ[ℝ] (H →L[ℝ] H)
  unit : ρ 1 = M.P
  order : ∀ S T : treeAlgebra, OpLe S.val T.val → OpLe (ρ S) (ρ T)
  deterministic : M.A = (1 - (qParamB : ℝ)) • (ρ (treeCoordinate ^ 2) - (1 / 4 : ℝ) • M.P)
  chebyshev : M.C baseT₂ = (4 / 3 : ℝ) • (ρ (treeCoordinate ^ 2) - (1 / 4 : ℝ) • M.P)
  expectation : ∀ T : treeAlgebra, (∀ φ, Summable (fourierTerm (T.val Ω) φ)) →
    ∀ S : M.dom, S.val = ρ T →
      ∀ i : Base, M.E S i = (1 / 6) * symbol (T.val Ω) (Real.arccos i)

namespace QuartetCorner

local notation "a₀" => (qParamA : ℝ)
local notation "w₀" => (qParamW : ℝ)
local notation "z₀" => (35330 / 100000 : ℝ)
local notation "r₀" => (radius a₀ w₀)

private theorem a_pos : 0 < a₀ := by norm_num [qParamA, qParamB, qParamV]

private theorem half_lt : a₀ / 2 < w₀ := by norm_num [qParamA, qParamB, qParamV, qParamW]

/-- The quartet precision as an element of the tree algebra. -/
def quartetPencil : treeAlgebra := a₀ • (r₀ ^ 2 • 1 - treeCoordinate ^ 2)

private lemma pencil_val : quartetPencil.val = quadratic a₀ r₀ := rfl

variable (q : QuartetCorner M)
include q

omit [CompleteSpace H] in
private lemma scale (t : ℝ) (T : treeAlgebra) : q.ρ (t • T) = t • q.ρ T :=
  q.ρ.map_smul t T

omit [CompleteSpace H] in
private lemma difference (S T : treeAlgebra) : q.ρ (S - T) = q.ρ S - q.ρ T := by
  have he := q.ρ.map_add' (S - T) T
  have hh : S - T + T = S := Subtype.ext (sub_add_cancel S.val T.val)
  exact eq_sub_iff_add_eq.mpr (he.symm.trans (congrArg q.ρ hh))

omit [CompleteSpace H] in
theorem precision :
    z₀ • M.P - M.A - M.C quartetD = q.ρ quartetPencil := by
  rw [q.deterministic, quartetD, map_add, map_smul, map_smul, M.C_one, q.chebyshev,
    quartetPencil, q.scale, q.difference, q.scale, q.unit, radius_sq a_pos half_lt]
  have he : a₀ * (1 / 4 + w₀ / a₀) = a₀ / 4 + w₀ := by
    rw [mul_add, mul_div_cancel₀ _ a_pos.ne']
    ring
  rw [smul_sub a₀, smul_smul a₀, he]
  norm_num [qParamA, qParamB, qParamW, qParamU, qParamV]
  module

omit [CompleteSpace H] in
theorem coercive : M.CornerBound z₀ quartetD (w₀ - a₀ / 2) := by
  intro x hx
  have ht : OpLe (q.ρ (treeCoordinate ^ 2)) (q.ρ ((3 / 4 : ℝ) • 1)) :=
    q.order _ _ tree_square
  have hu := ht x
  rw [q.scale, q.unit, _root_.smul_apply, hx, real_inner_smul_right] at hu
  rw [q.precision, quartetPencil, q.scale, q.difference, q.scale, q.unit,
    _root_.smul_apply, _root_.sub_apply, _root_.smul_apply, hx, real_inner_smul_right,
    inner_sub_right, real_inner_smul_right, radius_sq a_pos half_lt]
  have he : a₀ * (w₀ / a₀) = w₀ := mul_div_cancel₀ _ a_pos.ne'
  linarith only [congrArg (fun t => t * ⟪x, x⟫) he, mul_le_mul_of_nonneg_left hu a_pos.le]

theorem star_eq (i : Base) :
    M.starValue z₀ quartetD i = baseResolvent a₀ w₀ i := by
  have hr := radius_gt a_pos half_lt
  have hq := quadratic_unit a_pos hr
  let T : treeAlgebra := ⟨Ring.inverse (quadratic a₀ r₀), inverse_mem_tree
    (pencil_val ▸ quartetPencil.property) hq⟩
  have ht : quartetPencil * T = 1 := Subtype.ext (Ring.mul_inverse_cancel _ hq)
  have hp : M.P * q.ρ T = q.ρ T := by rw [← q.unit, ← map_mul, one_mul]
  have hs : M.prec z₀ quartetD * q.ρ T = M.P := by
    rw [prec, q.precision, add_mul, sub_mul, one_mul, hp, sub_self, add_zero,
      ← map_mul, ht, q.unit]
  have hu := (M.coercive q.coercive).isUnit (lt_min (sub_pos.mpr half_lt) one_pos)
  have hinv : Ring.inverse (M.prec z₀ quartetD) * M.P = q.ρ T := by
    calc
      _ = Ring.inverse (M.prec z₀ quartetD) * (M.prec z₀ quartetD * q.ρ T) :=
        congrArg _ hs.symm
      _ = q.ρ T := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  have he : (M.cornerInverse z₀ quartetD).val = q.ρ T := by
    have ht' := M.pencil_unit (lt_min (sub_pos.mpr half_lt) one_pos) (M.coercive q.coercive)
    rw [cornerInverse, Subalgebra.coe_mul, Subalgebra.coe_mul, M.inv_val ht']
    change M.P * Ring.inverse (M.prec z₀ quartetD) * M.P = _
    rw [mul_assoc, hinv, hp]
  exact q.expectation T (quadratic_summable a_pos hr) _ he i

/-- The continuous supersolution is the explicit quadratic resolvent on the entire base. -/
theorem star_formula (i : Base) :
    M.starValue z₀ quartetD i =
      line r₀ / (3 * a₀ * r₀ * (line r₀ ^ 2 - (i : ℝ) ^ 2)) := by
  rw [q.star_eq]
  exact quartet_resolvent i.property

theorem test :
    ∃ δ r, M.Test (qParamBeta : ℝ) z₀ quartetD (w₀ - a₀ / 2) δ (qG1Hi : ℝ) r := by
  obtain ⟨r, hr, hs⟩ := quartet_rTransform_summable
  obtain ⟨δ, hd, hg⟩ := quartet_rTransform_lt_d
  refine ⟨δ, r, ⟨by norm_num [qParamBeta, qParamB], sub_pos.mpr half_lt, q.coercive,
    hd, hr, hs _ ⟨le_trans (by norm_num [qG1Hi] : 0 ≤ (qG1Hi : ℝ)) hr.le, le_rfl⟩,
    ?_, ?_⟩⟩
  · intro i
    rw [q.star_formula]
    have hy := line_gt (radius_gt a_pos half_lt)
    have hx : 0 < r₀ := lt_trans (by positivity) (radius_gt a_pos half_lt)
    have ht : (i : ℝ) ^ 2 ≤ 1 := by nlinarith [i.property.1, i.property.2]
    have hm : 0 < line r₀ ^ 2 - 1 := by nlinarith
    refine le_trans ?_ quartet_gStar_le_one
    change _ ≤ line r₀ / (3 * a₀ * r₀ * (line r₀ ^ 2 - 1))
    have := a_pos
    exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left ht _) (by positivity))
  · intro i
    rw [q.star_formula,
      show (qParamBeta : ℝ) = 3 * (3541 / 6250 : ℝ) / 4 by norm_num [qParamBeta, qParamB]]
    have he : quartetD i = (qParamU : ℝ) + (qParamV : ℝ) * (2 * (i : ℝ) ^ 2 - 1) := by
      change (qParamU : ℝ) * 1 + _ = _
      rw [mul_one]
      rfl
    rw [he]
    exact hg _ i.property.1 i.property.2

/-- The unique interval solution with an analytic extension through the endpoint. -/
theorem branch_exists :
    ∃ f : ℝ → B, AnalyticOnNhd ℝ f (Ici z₀) ∧
      AnalyticOnNhd ℝ (fun w => 6 * M.τ (f w)) (Ici z₀) ∧
      ∀ w ≥ z₀, ⇑(f w) ∈ Icc 0 ⇑(M.starValue z₀ quartetD) ∧
        M.F (qParamBeta : ℝ) w (f w) = f w := by
  obtain ⟨_, _, ht⟩ := q.test
  exact ht.analytic_solution

/-- The analytic quartet branch, uniquely determined on the ray. -/
def solution : ℝ → B := q.branch_exists.choose

theorem analytic_solution : AnalyticOnNhd ℝ q.solution (Ici z₀) :=
  q.branch_exists.choose_spec.1

theorem analytic_trace : AnalyticOnNhd ℝ (fun w => 6 * M.τ (q.solution w)) (Ici z₀) :=
  q.branch_exists.choose_spec.2.1

theorem solution_spec {w : ℝ} (hw : z₀ ≤ w) :
    ⇑(q.solution w) ∈ Icc 0 ⇑(M.starValue z₀ quartetD) ∧
      M.F (qParamBeta : ℝ) w (q.solution w) = q.solution w :=
  q.branch_exists.choose_spec.2.2 w hw

end QuartetCorner

/-- The quartet edge at the exact rational threshold. The only measure inputs are
compact support and the large-parameter subordination identity. -/
theorem quartet_model_edge_of_fixed_point (q : QuartetCorner M) (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K)
    (he : ∀ᶠ w in atTop, ∃ g : B, ⇑g ∈ Icc 0 ⇑(M.starValue (35330 / 100000) quartetD) ∧
      M.F (qParamBeta : ℝ) w g = g ∧ 6 * M.τ g = cauchyTransform μ w) :
    ∀ᵐ x ∂μ, x ≤ 35330 / 100000 := by
  obtain ⟨_, _, ht⟩ := q.test
  exact lem_edge_spectral_support ht hm he

/-- Spectral conclusion of Theorem 9.3 conditional on the quartet model.
The numerical and analytic resolvent tests follow from `quartet_rTransform_lt_d`
in `NoncrossingCumulants`, `quartet_resolvent` in `QuadraticResolvent`, and the
continuation argument of `lem_edge_spectral_support` (lem:edge). The inputs are
`QuartetCorner`, compact support, and the large-`w` Cauchy-transform identification.
The latter includes the passage from the ambient free product to the normalized corner. -/
theorem quartet_model_edge (q : QuartetCorner M) (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K)
    (he : ∀ᶠ w in atTop, 6 * M.τ (q.solution w) = cauchyTransform μ w) :
    ∀ᵐ x ∂μ, x ≤ 35330 / 100000 := by
  apply quartet_model_edge_of_fixed_point q hm
  filter_upwards [he, eventually_ge_atTop (35330 / 100000 : ℝ)] with w hw hz
  exact ⟨_, (q.solution_spec hz).1, (q.solution_spec hz).2, hw⟩

end Paley.FreeProb

end

end
