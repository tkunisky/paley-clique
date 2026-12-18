/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.QuartetConcreteModel
public import Paley.FreeProb.FreeAmalgamatedProduct
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic

/-!
# The noncrossing resolvent and the quartet trace

The uncompressed multiplier acts between zero-extended corner resolvents.
Near infinity the series solves the corner equation in the interval of uniqueness.
The six diagonal root states give a trace on the ambient algebra whose restriction
to the permutation-invariant algebra agrees with the distinguished pair expectation.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb

open Paley.Tree Paley.Tree.Realization Quartet Filter Set MeasureTheory
open scoped RealInnerProductSpace Topology

local notation "B" => ContinuousMap Base ℝ

section Model

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (M : SubordinationModel H)

/-- The ambient base action, before cutting down by the projection. -/
def baseEmbed : B →L[ℝ] M.dom :=
  (M.mulBase.toLinearMap.mkContinuous 1 (by simpa using M.contractive)).codRestrict
    M.dom.toSubmodule M.memBase

theorem baseEmbed_val (u : B) : (baseEmbed M u).val = M.mulBase u := rfl

theorem baseEmbed_retract (u : B) : M.E (baseEmbed M u) = u := M.E_mulBase u

namespace SubordinationModel

theorem projection_norm_le_one : ‖M.projection‖ ≤ 1 := by
  change ‖M.P‖ ≤ 1
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have h := real_inner_self_nonneg (x := x - M.P x)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm x (M.P x),
    ← M.form_P x x, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

theorem projection_cornerInverse (w : ℝ) (u : B) :
    M.projection * M.cornerInverse w u = M.cornerInverse w u := by
  have hp : M.projection * M.projection = M.projection := Subtype.ext M.proj
  rw [cornerInverse, ← mul_assoc, ← mul_assoc, hp]

theorem cornerInverse_projection (w : ℝ) (u : B) :
    M.cornerInverse w u * M.projection = M.cornerInverse w u := by
  have hp : M.projection * M.projection = M.projection := Subtype.ext M.proj
  rw [cornerInverse, mul_assoc, hp]

-- The Neumann argument must give a unit in the closed subalgebra itself.
private theorem unit_of_coercive {D : Subalgebra ℝ (H →L[ℝ] H)} [CompleteSpace D]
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

variable [CompleteSpace H]

theorem pencil_unit_of_coercive {w c : ℝ} {u : B}
    (hc : 0 < c) (h : OpCoercive (M.prec w u) c) : IsUnit (M.pencil w u) := by
  let : CompleteSpace M.dom := M.closed.completeSpace_coe
  exact unit_of_coercive hc h

variable {w : ℝ}

theorem pencil_zero_unit (hw : ‖M.A‖ + 1 < w) : IsUnit (M.pencil w 0) := by
  apply M.pencil_unit_of_coercive (lt_min (sub_pos.mpr (by linarith : ‖M.A‖ < w)) one_pos)
  apply M.coercive
  intro x hx
  rw [map_zero, sub_zero, _root_.sub_apply, _root_.smul_apply, hx, inner_sub_right,
    real_inner_smul_right, sub_mul, real_inner_self_eq_norm_sq]
  apply sub_le_sub_left
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (M.A.le_opNorm x) (norm_nonneg x)).trans_eq (by ring))

theorem mul_cornerInverse_zero (hw : ‖M.A‖ + 1 < w) :
    (w • M.projection - ⟨M.A, M.memA⟩) * M.cornerInverse w 0 = M.projection := by
  have hp : M.projection * M.projection = M.projection := Subtype.ext M.proj
  have ha : M.projection * ⟨M.A, M.memA⟩ = ⟨M.A, M.memA⟩ := Subtype.ext M.leftA
  have hb : (⟨M.A, M.memA⟩ : M.dom) * M.projection = ⟨M.A, M.memA⟩ := Subtype.ext M.rightA
  have h : M.projection * M.pencil w 0 = w • M.projection - ⟨M.A, M.memA⟩ := by
    rw [pencil, map_zero, sub_zero, mul_add, mul_sub, mul_smul_comm, hp, ha,
      mul_sub, mul_one, hp, sub_self, add_zero]
  rw [cornerInverse, ← mul_assoc, ← mul_assoc, sub_mul, smul_mul_assoc, hp, hb,
    ← h, mul_assoc M.projection (M.pencil w 0), Ring.mul_inverse_cancel _ (M.pencil_zero_unit hw),
    mul_one, hp]

theorem norm_cornerInverse_zero (hw : ‖M.A‖ + 1 < w) :
    ‖M.cornerInverse w 0‖ ≤ (w - ‖M.A‖)⁻¹ := by
  let D := M.cornerInverse w 0
  let A : M.dom := ⟨M.A, M.memA⟩
  have hd : w • D = M.projection + A * D := by
    have h := M.mul_cornerInverse_zero hw
    rw [sub_mul, smul_mul_assoc, M.projection_cornerInverse] at h
    exact sub_eq_iff_eq_add.mp h
  have hb := (norm_add_le M.projection (A * D)).trans
    (add_le_add M.projection_norm_le_one (norm_mul_le _ _))
  rw [← hd] at hb
  change ‖w • D.val‖ ≤ 1 + ‖M.A‖ * ‖D‖ at hb
  rw [norm_smul, Real.norm_of_nonneg (by linarith [norm_nonneg M.A])] at hb
  change w * ‖D‖ ≤ 1 + ‖M.A‖ * ‖D‖ at hb
  rw [← one_div, le_div_iff₀ (by linarith : 0 < w - ‖M.A‖)]
  change ‖D‖ * _ ≤ _
  linarith

theorem tendsto_cornerInverse_zero :
    Tendsto (fun w => M.cornerInverse w 0) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop (‖M.A‖ + 1)).mono fun _ hw => M.norm_cornerInverse_zero hw) ?_
  have ht : Tendsto (fun w : ℝ => w - ‖M.A‖) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b + ‖M.A‖)] with w hw
    exact le_sub_iff_add_le.mpr hw
  exact tendsto_inv_atTop_zero.comp ht

end SubordinationModel

theorem avg_baseRTransform (β : ℝ) (u : B) :
    baseRTransform (avgCumulant β) u = baseR β u := by
  apply tsum_congr
  intro j
  rw [FormalMultilinearSeries.ofScalars_apply_eq]
  rfl

variable [CompleteSpace H] {β z c δ m r : ℝ} {d : B}

/-- A common word-norm bound works along a whole tail of the ray. -/
theorem eventually_smallResolvent {s : ℝ} (hs : 0 < s)
    (ha : Summable fun j => |avgCumulant β (j + 1)| * s ^ j) :
    ∃ b : ℝ, ∀ᶠ w : ℝ in atTop,
      SmallResolvent (avgCumulant β) (baseEmbed M) M.E (M.cornerInverse w 0) s b ∧
      Summable (fun n => ‖ncWordVal (avgCumulant β) (baseEmbed M).toLinearMap
        M.E.toLinearMap (M.cornerInverse w 0) n‖) := by
  obtain ⟨b, ε, he, h⟩ := exists_smallResolvent (avgCumulant β) (baseEmbed M) M.E hs
  refine ⟨b, ?_⟩
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp
    M.tendsto_cornerInverse_zero).eventually (gt_mem_nhds he)] with w hw
  exact ⟨h _ hw, (ncWordVal_summable hs ha (h _ hw)).1⟩

namespace SubordinationModel.Test

variable {M} (h : M.Test β z d c δ m r)
include h

omit [CompleteSpace H] in
theorem radius_summable {s : ℝ} (hs : 0 < s) (hle : s ≤ r) :
    Summable fun j => |avgCumulant β (j + 1)| * s ^ j := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) ?_ h.summable
  intro j
  have hn : 0 ≤ avgCumulant β (j + 1) :=
    mul_nonneg (cumulant_nonneg _) (pow_nonneg h.beta.le _)
  rw [abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hle _) hn

theorem tendsto_expect_ncResolvent :
    Tendsto (fun w => M.E (ncResolvent (avgCumulant β) (baseEmbed M) M.E
      (M.cornerInverse w 0))) atTop (𝓝 0) := by
  let : CompleteSpace M.dom := M.closed.completeSpace_coe
  have hr := (norm_nonneg _).trans_lt (h.small h.top_mem)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hs := lt_min hr he
  have ha := h.radius_summable hs (min_le_left _ _)
  obtain ⟨b, hb⟩ := eventually_smallResolvent M hs ha
  filter_upwards [hb] with w hw
  rw [dist_zero_right]
  exact (subordination_series_eq hs ha hw.1).1.trans_le (min_le_right _ _)

omit [CompleteSpace H] h in
private theorem apply_inverse {w : ℝ} {u : B} (hu : IsUnit (M.pencil w u)) (x : H) :
    M.prec w u ((Ring.inverse (M.pencil w u)).val x) = x := by
  change (M.pencil w u * Ring.inverse (M.pencil w u)).val x = x
  rw [Ring.mul_inverse_cancel _ hu]
  rfl

/-- A one-sided bound on the transform suffices even before positivity of its
argument is known. -/
theorem image_mem_of_transform_le {w : ℝ} {g : B} (hw : z ≤ w)
    (hg : ⇑(baseR β g) ≤ ⇑d) :
    IsUnit (M.pencil w (baseR β g)) ∧
      ⇑(M.F β w g) ∈ Icc 0 ⇑(M.starValue z d) := by
  have ho := M.order_prec hw hg
  have hc := h.init.mono ho
  have hu := M.pencil_unit_of_coercive h.init_pos hc
  have hz := M.pencil_unit_of_coercive h.init_pos h.init
  refine ⟨hu, ?_, M.mono_Q (op_inverse_antitone (M.sym_prec _ _)
    (h.init.posOp h.init_pos.le) (apply_inverse hz) (apply_inverse hu) ho)⟩
  have hp := op_inverse_pos (hc.posOp h.init_pos.le) (apply_inverse hu)
  change 0 ≤ ⇑(M.E (M.cornerInverse w (baseR β g)))
  apply M.positive
  intro a
  change 0 ≤ ⟪a, M.P ((Ring.inverse (M.pencil w (baseR β g))).val (M.P a))⟫
  rw [← M.symP]
  exact hp _

private theorem eventually_transform_le :
    ∀ᶠ w : ℝ in atTop, ⇑(baseR β (M.E (ncResolvent (avgCumulant β)
      (baseEmbed M) M.E (M.cornerInverse w 0)))) ≤ ⇑d := by
  have hz : ⇑(0 : B) ∈ Icc 0 ⇑(M.starValue z d) := ⟨le_rfl, h.endpoint⟩
  have ht := (analyticAt_baseR h.summable (h.small hz)).continuousAt.tendsto.comp
    h.tendsto_expect_ncResolvent
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ h.gap)] with w hw
  let g := M.E (ncResolvent (avgCumulant β) (baseEmbed M) M.E (M.cornerInverse w 0))
  change dist (baseR β g) (baseR β 0) < δ at hw
  rw [dist_eq_norm] at hw
  intro i
  have hi : baseR β g i - baseR β 0 i ≤ δ :=
    (le_abs_self _).trans (((baseR β g - baseR β 0).norm_coe_le_norm i).trans hw.le)
  exact (sub_le_iff_le_add'.mp hi).trans (h.margin hz i)

/-- Identification in the operator algebra, with the interval bounds and
fixed point equation for the ambient expectation. -/
theorem eventually_ncResolvent :
    ∀ᶠ w : ℝ in atTop,
      let K := ncResolvent (avgCumulant β) (baseEmbed M) M.E (M.cornerInverse w 0)
      let g := M.E K
      K = M.cornerInverse w (baseR β g) ∧
        ⇑g ∈ Icc 0 ⇑(M.starValue z d) ∧ M.F β w g = g := by
  let : CompleteSpace M.dom := M.closed.completeSpace_coe
  have hr := (norm_nonneg _).trans_lt (h.small h.top_mem)
  have ha := h.radius_summable hr le_rfl
  obtain ⟨b, hb⟩ := eventually_smallResolvent M hr ha
  filter_upwards [hb, h.eventually_transform_le, eventually_ge_atTop z,
    eventually_gt_atTop (‖M.A‖ + 1)] with w hs ht hw hw'
  let K := ncResolvent (avgCumulant β) (baseEmbed M) M.E (M.cornerInverse w 0)
  let g := M.E K
  obtain ⟨hu, hm⟩ := h.image_mem_of_transform_le hw ht
  change IsUnit (M.pencil w (baseR β g)) at hu
  rw [← avg_baseRTransform] at hu
  have hk : K = M.cornerInverse w (baseRTransform (avgCumulant β) g) :=
    (corner_subordination_of_series (baseEmbed M) M.E hr ha hs.1
      (Subtype.ext M.proj) (Subtype.ext M.leftA) (Subtype.ext M.rightA)
      (M.projection_cornerInverse w 0) (M.mul_cornerInverse_zero hw') hu).2.2.2.1
  rw [avg_baseRTransform] at hk
  have hf : M.F β w g = g := congrArg M.E hk.symm
  rw [hf] at hm
  exact ⟨hk, hm, hf⟩

/-- Uniqueness identifies the series with any interval solution on the ray. -/
theorem ncResolvent_eq_solution {f : ℝ → B}
    (hf : ∀ w ≥ z, ⇑(f w) ∈ Icc 0 ⇑(M.starValue z d) ∧ M.F β w (f w) = f w) :
    ∀ᶠ w : ℝ in atTop, M.E (ncResolvent (avgCumulant β) (baseEmbed M) M.E
      (M.cornerInverse w 0)) = f w := by
  filter_upwards [h.eventually_ncResolvent, eventually_ge_atTop z] with w hk hw
  obtain ⟨_, _, _, unique, _⟩ := h.fixed_point hw
  exact (unique _ hk.2.1 hk.2.2).trans (unique _ (hf w hw).1 (hf w hw).2).symm

theorem ncResolvent_eq_analytic_solution :
    ∃ f : ℝ → B, AnalyticOnNhd ℝ f (Ici z) ∧
      (∀ w ≥ z, ⇑(f w) ∈ Icc 0 ⇑(M.starValue z d) ∧ M.F β w (f w) = f w) ∧
      ∀ᶠ w : ℝ in atTop, M.E (ncResolvent (avgCumulant β) (baseEmbed M) M.E
        (M.cornerInverse w 0)) = f w := by
  obtain ⟨f, ha, _, hf⟩ := h.analytic_solution
  exact ⟨f, ha, hf, h.ncResolvent_eq_solution hf⟩

end SubordinationModel.Test

end Model

local notation "M₆" => quartetConcreteModel
local notation "q₆" => quartetConcreteCorner
local notation "β₆" => (qParamBeta : ℝ)

/-- The convergent uncompressed expansion selects the analytic quartet branch. -/
theorem quartetConcrete_ncResolvent_eq_solution :
    ∀ᶠ w : ℝ in atTop, (M₆).E (ncResolvent (avgCumulant β₆) (baseEmbed M₆) (M₆).E
      ((M₆).cornerInverse w 0)) = (q₆).solution w := by
  obtain ⟨_, _, h⟩ := (q₆).test
  exact h.ncResolvent_eq_solution fun _ hw => (q₆).solution_spec hw

theorem quartetConcrete_edge_of_ncResolvent {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : ℝ}
    (hm : ∀ᵐ x ∂μ, x ∈ Icc (-K) K)
    (he : ∀ᶠ w : ℝ in atTop, 6 * quartetTau ((M₆).E (ncResolvent (avgCumulant β₆)
      (baseEmbed M₆) (M₆).E ((M₆).cornerInverse w 0))) = cauchyTransform μ w) :
    ∀ᵐ x ∂μ, x ≤ 35330 / 100000 := by
  apply quartet_concrete_edge hm
  filter_upwards [he, quartetConcrete_ncResolvent_eq_solution] with w hw h
  rwa [← h]

/-! ## The symmetrized trace -/

local notation "Op" => TreeH →L[ℝ] TreeH
local notation "QOp" => QuartetH →L[ℝ] QuartetH

/-- The vector state at the empty word. -/
def treeRootState : (Op) →L[ℝ] ℝ where
  toFun T := ⟪Ω, T Ω⟫
  map_add' T U := inner_add_right _ _ _
  map_smul' r T := real_inner_smul_right _ _ _
  cont := by fun_prop

private theorem root_cycle_generator (c : Fin 4) {T : Op} (ht : T ∈ reducedTreeAlg) :
    treeRootState (S c * T) = treeRootState (T * S c) := by
  let L := permute (letter true c)
  have hl : L ∈ Subalgebra.centralizer ℝ (range S) := by
    rintro _ ⟨d, rfl⟩
    refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun w => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, S_apply, show L = permute _ from rfl,
      permute_apply]
    change permute _ x (rightMul w d) = S d x (leftMul c w)
    rw [permute_apply, S_apply]
    exact congrArg x (leftMul_rightMul_comm _ _ _)
  have hc : L * T = T * L :=
    Subalgebra.topologicalClosure_adjoin_le_centralizer_centralizer ℝ (range S) ht L hl
  have he (x : TreeH) : ⟪Ω, S c x⟫ = ⟪Ω, L x⟫ := by
    rw [Ω, treeBasis_inner, treeBasis_inner, S_apply, show L = permute _ from rfl, permute_apply]
    rfl
  have hΩ : S c Ω = L Ω := by
    apply ext_inner_right ℝ
    intro x
    rw [S_symm, he, show L = permute _ from rfl, letter_symm]
  change ⟪Ω, S c (T Ω)⟫ = ⟪Ω, T (S c Ω)⟫
  rw [he, ← mul_apply_eq_comp, hc, mul_apply_eq_comp, hΩ]

theorem treeRootState_tracial {T U : Op} (ht : T ∈ reducedTreeAlg)
    (hu : U ∈ reducedTreeAlg) : treeRootState (T * U) = treeRootState (U * T) := by
  have hd (V : Op) (hv : V ∈ Algebra.adjoin ℝ (range S)) :
      ∀ W ∈ reducedTreeAlg, treeRootState (V * W) = treeRootState (W * V) := by
    induction hv using Algebra.adjoin_induction with
    | mem V hv =>
      obtain ⟨c, rfl⟩ := hv
      exact fun _ h => root_cycle_generator c h
    | algebraMap r =>
      intro W _
      rw [Algebra.commutes]
    | add V Z _ _ h k =>
      intro W hw
      rw [add_mul, mul_add, map_add, map_add, h W hw, k W hw]
    | mul V Z hv hz h k =>
      intro W hw
      rw [mul_assoc, h _ (reducedTreeAlg.mul_mem (subset_closure hz) hw),
        mul_assoc, k _ (reducedTreeAlg.mul_mem hw (subset_closure hv)), mul_assoc]
  exact (closure_minimal (fun V hv => hd V hv U hu)
    (isClosed_eq (f := fun V => treeRootState (V * U)) (g := fun V => treeRootState (U * V))
      (by fun_prop) (by fun_prop))) ht

private theorem quartetBlock_product (i j : Fin 6) (U V : QOp) :
    quartetBlock i j (U * V) = ∑ k, quartetBlock i k U * quartetBlock k j V := by
  refine ContinuousLinearMap.ext fun x => ?_
  let y := V (quartetIn j x)
  have he : ∑ k, quartetIn k (y k) = y :=
    (hasSum_fintype _).unique (lp.hasSum_single (by simp) y)
  rw [_root_.sum_apply]
  change quartetOut i (U y) = ∑ k, quartetOut i (U (quartetIn k (y k)))
  rw [← map_sum, ← map_sum, he]

/-- Normalized matrix trace with the root state on each diagonal block. -/
def quartetSymTrace : quartetDom →L[ℝ] ℝ where
  toFun T := 1 / 6 * ∑ i, treeRootState (quartetBlock i i T.val)
  map_add' U V := by simp only [Subalgebra.coe_add, map_add, Finset.sum_add_distrib, mul_add]
  map_smul' r T := by
    simp only [Subalgebra.coe_smul, map_smul, smul_eq_mul, ← Finset.mul_sum]
    exact mul_left_comm _ _ _
  cont := by fun_prop

theorem quartetSymTrace_apply (T : quartetDom) :
    quartetSymTrace T = 1 / 6 * ∑ i, treeRootState (quartetBlock i i T.val) := rfl

theorem quartetSymTrace_tracial (U V : quartetDom) :
    quartetSymTrace (U * V) = quartetSymTrace (V * U) := by
  simp only [quartetSymTrace_apply, Subalgebra.coe_mul, quartetBlock_product, map_sum]
  rw [Finset.sum_comm]
  exact congrArg ((1 / 6 : ℝ) * ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => treeRootState_tracial (U.property j i) (V.property i j))

theorem quartetSymTrace_positive (T : quartetDom) (h : PosOp T.val) :
    0 ≤ quartetSymTrace T := by
  rw [quartetSymTrace_apply]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
  have hi := h (quartetIn i Ω)
  rw [quartetIn, lp.singleContinuousLinearMap_apply, lp.inner_single_left] at hi
  exact hi

theorem quartetSymTrace_one : quartetSymTrace 1 = 1 := by
  have he (i : Fin 6) : quartetBlock i i 1 = 1 :=
    ContinuousLinearMap.ext fun x => lp.single_apply_self (E := fun _ : Fin 6 => TreeH) 2 i x
  rw [quartetSymTrace_apply, Subalgebra.coe_one]
  simp only [he, show treeRootState 1 = 1 from omega_unit, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  norm_num

theorem quartetTau_expect_eq_root (T : quartetDom) :
    quartetTau (quartetE T) = treeRootState (quartetBlock 0 0 T.val) := by
  have h := spineExpect_form (block00 T) 1 1
  rw [map_one, one_apply_eq_self, one_mul, mul_one] at h
  exact h.symm

private theorem trace_of_equal_diagonal (T : quartetDom)
    (h : ∀ i, treeRootState (quartetBlock i i T.val) =
      treeRootState (quartetBlock 0 0 T.val)) :
    quartetSymTrace T = quartetTau (quartetE T) := by
  rw [quartetSymTrace_apply, quartetTau_expect_eq_root]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem quartetSymTrace_lift (T : treeAlgebra) (U : quartetDom)
    (he : U.val = quartetRho T) : quartetSymTrace U = quartetTau (quartetE U) := by
  apply trace_of_equal_diagonal
  intro i
  rw [he]
  change treeRootState (quartetBlock i i (quartetLift T.val)) =
    treeRootState (quartetBlock 0 0 (quartetLift T.val))
  rw [quartetBlock_lift, quartetBlock_lift]

theorem quartetSymTrace_projection :
    quartetSymTrace ⟨quartetP, quartetP_mem⟩ = 1 / 6 ∧
      quartetTau (quartetE ⟨quartetP, quartetP_mem⟩) = 1 / 6 := by
  rw [quartetSymTrace_lift 1 _ rfl, quartetTau_expect_eq_root]
  apply and_self_iff.mpr
  change treeRootState (quartetBlock 0 0 (quartetLift 1)) = _
  rw [quartetBlock_lift, map_smul, show treeRootState 1 = 1 from omega_unit]
  simp [smul_eq_mul]

/-! ## Simultaneous permutations of letters and unordered pairs -/

theorem reduced_relabel (π : Equiv.Perm (Fin 4)) (l : List (Fin 4)) :
    isReduced (l.map π) = isReduced l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b t =>
      rw [List.map_cons] at ih
      simp only [List.map_cons, isReduced, π.injective.ne_iff, ih]

/-- Relabel every letter in a reduced word. -/
def quartetRelabel (π : Equiv.Perm (Fin 4)) : Equiv.Perm FreeFourInv where
  toFun w := ⟨w.val.map π, (reduced_relabel π _).trans w.property⟩
  invFun w := ⟨w.val.map π.symm, (reduced_relabel π.symm _).trans w.property⟩
  left_inv w := Subtype.ext (by simp)
  right_inv w := Subtype.ext (by simp)

theorem quartetRelabel_rightMul (π : Equiv.Perm (Fin 4)) (w : FreeFourInv) (c : Fin 4) :
    quartetRelabel π (rightMul w c) = rightMul (quartetRelabel π w) (π c) := by
  have h : (quartetRelabel π w).val.getLast? = some (π c) ↔ w.val.getLast? = some c := by
    change (w.val.map π).getLast? = _ ↔ _
    rw [List.getLast?_map]
    cases w.val.getLast? <;> simp
  apply Subtype.ext
  change (rightMul w c).val.map π = _
  unfold rightMul
  by_cases ha : w.val.getLast? = some c
  · simp only [ha, h.mpr ha, ↓reduceDIte]
    exact List.map_dropLast
  · simp only [ha, mt h.mp ha, ↓reduceDIte]
    exact List.map_append

private theorem relabel_generator (π : Equiv.Perm (Fin 4)) (c : Fin 4) :
    S c * permute (quartetRelabel π) = permute (quartetRelabel π) * S (π c) := by
  refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun w => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, S_apply, genOp, permute_apply, permute_apply,
    S_apply, genOp, quartetRelabel_rightMul]

-- Entries on the diagonal are unused. Off the diagonal this inverts pairOf
-- up to exchange of the two endpoints.
def quartetEdgeIndex : Fin 4 → Fin 4 → Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]]

private theorem index_spec : ∀ a b : Fin 4, a ≠ b →
    pairOf (quartetEdgeIndex a b) = (a, b) ∨ pairOf (quartetEdgeIndex a b) = (b, a) := by decide

def quartetReindexEdge (π : Equiv.Perm (Fin 4)) (i : Fin 6) : Fin 6 :=
  quartetEdgeIndex (π (pairOf i).1) (π (pairOf i).2)

theorem quartetReindexEdge_inverse (π : Equiv.Perm (Fin 4)) :
    Function.LeftInverse (quartetReindexEdge π.symm) (quartetReindexEdge π) := by
  intro i
  have hid : ∀ j, quartetEdgeIndex (pairOf j).1 (pairOf j).2 = j := by decide
  have hsym : ∀ a b, quartetEdgeIndex a b = quartetEdgeIndex b a := by decide
  unfold quartetReindexEdge
  rcases index_spec _ _ (π.injective.ne (pairOf_ne i)) with h | h
  · simp only [h, Equiv.symm_apply_apply, hid]
  · simp only [h, Equiv.symm_apply_apply]
    rw [hsym, hid]

/-- The action on the six unordered pairs induced by a permutation of the letters. -/
def quartetEdgePerm (π : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) where
  toFun := quartetReindexEdge π
  invFun := quartetReindexEdge π.symm
  left_inv := quartetReindexEdge_inverse π
  right_inv := quartetReindexEdge_inverse π.symm

private theorem edge_transitive (i : Fin 6) :
    ∃ π : Equiv.Perm (Fin 4), quartetEdgePerm π 0 = i := by
  refine ⟨(Equiv.swap 0 (pairOf i).1).trans
    (Equiv.swap ((Equiv.swap 0 (pairOf i).1) 1) (pairOf i).2), ?_⟩
  fin_cases i <;> decide

/-- Pull back both the block index and the reduced word by the same permutation. -/
def quartetAction (π : Equiv.Perm (Fin 4)) : QOp :=
  ∑ i, (quartetIn i).comp ((permute (quartetRelabel π)).comp (quartetOut (quartetEdgePerm π i)))

theorem quartetAction_apply (π : Equiv.Perm (Fin 4)) (x : QuartetH) (i : Fin 6) :
    quartetAction π x i = permute (quartetRelabel π) (x (quartetEdgePerm π i)) := by
  rw [quartetAction, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp [quartetIn]
  rfl

/-- Fixed algebra for simultaneous permutations of the four tree generators
and the six copies of the tree. -/
def quartetSymmetric : Subalgebra ℝ quartetDom :=
  (Subalgebra.centralizer ℝ (range quartetAction)).comap quartetDom.valA

theorem quartetSymmetric_closed : IsClosed (quartetSymmetric : Set quartetDom) :=
  (Set.isClosed_centralizer (range quartetAction)).preimage
    quartetDom.toSubmodule.subtypeL.continuous

theorem mem_quartetSymmetric (T : quartetDom) :
    T ∈ quartetSymmetric ↔ ∀ π, quartetAction π * T.val = T.val * quartetAction π := by
  constructor
  · exact fun h π => h _ (mem_range_self π)
  · rintro h _ ⟨π, rfl⟩
    exact h π

private theorem relabel_root (π : Equiv.Perm (Fin 4)) :
    permute (quartetRelabel π) Ω = Ω := by
  refine lp.ext <| funext fun w => ?_
  rw [permute_apply, Ω, ← treeBasis_inner, ← treeBasis_inner w,
    orthonormal_iff_ite.mp treeBasis.orthonormal, orthonormal_iff_ite.mp treeBasis.orthonormal]
  have h : quartetRelabel π w = rootWord ↔ w = rootWord :=
    ⟨fun e => (quartetRelabel π).injective (show quartetRelabel π w =
      quartetRelabel π rootWord from e), by rintro rfl; rfl⟩
  simp only [h]

private theorem action_root (π : Equiv.Perm (Fin 4)) (i : Fin 6) :
    quartetAction π (quartetIn (quartetEdgePerm π i) Ω) = quartetIn i Ω := by
  refine lp.ext <| funext fun j => ?_
  rw [quartetAction_apply]
  by_cases h : j = i
  · subst j
    simp [quartetIn, relabel_root]
  · simp [quartetIn, h]

/-- Symmetry forces equality of all six diagonal root states. -/
theorem quartetSymTrace_eq_of_symmetric {T : quartetDom} (ht : T ∈ quartetSymmetric) :
    quartetSymTrace T = quartetTau (quartetE T) := by
  apply trace_of_equal_diagonal
  intro i
  obtain ⟨π, rfl⟩ := edge_transitive i
  have h := DFunLike.congr_fun ((mem_quartetSymmetric T).mp ht π)
    (quartetIn (quartetEdgePerm π 0) Ω)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, action_root] at h
  have he := congrArg (fun y : QuartetH => y 0) h
  change quartetAction π _ 0 = _ at he
  rw [quartetAction_apply] at he
  change ⟪Ω, T.val (quartetIn (quartetEdgePerm π 0) Ω) (quartetEdgePerm π 0)⟫ =
    ⟪Ω, T.val (quartetIn 0 Ω) 0⟫
  rw [Ω, treeBasis_inner, treeBasis_inner]
  exact (permute_apply (quartetRelabel π) _ rootWord).symm.trans
    (congrArg (fun x : TreeH => x rootWord) he)

private theorem tree_smul_mul (r : ℝ) (T U : Op) : (r • T) * U = r • (T * U) := rfl

private theorem tree_mul_smul (r : ℝ) (T U : Op) : T * (r • U) = r • (T * U) :=
  ContinuousLinearMap.ext fun x => T.map_smul r (U x)

private theorem pairAt_intertwine (π : Equiv.Perm (Fin 4)) (i : Fin 6) (u : B) :
    pairAt i u * permute (quartetRelabel π) =
      permute (quartetRelabel π) * pairAt (quartetEdgePerm π i) u := by
  let U := permute (quartetRelabel π)
  let j := quartetEdgePerm π i
  have hi : pairAt i baseCoord * U = U * pairAt j baseCoord := by
    have he : S (pairOf j).1 + S (pairOf j).2 =
        S (π (pairOf i).1) + S (π (pairOf i).2) := by
      have hs : pairOf j = (π (pairOf i).1, π (pairOf i).2) ∨
          pairOf j = (π (pairOf i).2, π (pairOf i).1) :=
        index_spec _ _ (π.injective.ne (pairOf_ne i))
      rcases hs with h | h
      · rw [h]
      · rw [h, add_comm]
    unfold pairAt U
    rw [pairFuncCalc_coord, pairFuncCalc_coord, he, tree_smul_mul, tree_mul_smul,
      add_mul, mul_add, relabel_generator, relabel_generator]
  refine ContinuousMap.induction_on_of_compact
    (p := fun v => pairAt i v * U = U * pairAt j v) ?_ hi ?_ ?_ ?_ ?_ u
  · intro r
    change pairAt i (algebraMap ℝ B r) * U = U * pairAt j (algebraMap ℝ B r)
    rw [(pairAt i).commutes, (pairAt j).commutes, Algebra.commutes]
  · rw [star_trivial]
    exact hi
  · intro v w hv hw
    rw [map_add, map_add, add_mul, mul_add, hv, hw]
  · intro v w hv hw
    rw [map_mul, map_mul, mul_assoc, hw, ← mul_assoc, hv, mul_assoc]
  · intro v h
    have hc (k) : Continuous (pairAt k) := pairFuncCalc_continuous _ _ _
    exact (isClosed_eq ((hc i).mul continuous_const)
      (continuous_const.mul (hc j))).mem_of_frequently_of_tendsto (f := id) h tendsto_id

theorem quartetMulBase_symmetric (u : B) :
    (⟨quartetMulBase u, quartetMulBase_mem u⟩ : quartetDom) ∈ quartetSymmetric := by
  rw [mem_quartetSymmetric]
  intro π
  refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => ?_
  change quartetAction π (quartetMulBase u x) i = quartetMulBase u (quartetAction π x) i
  rw [quartetAction_apply, quartetMulBase_apply, quartetMulBase_apply, quartetAction_apply]
  exact DFunLike.congr_fun (pairAt_intertwine π i u).symm _

private theorem relabel_X (π : Equiv.Perm (Fin 4)) :
    X * permute (quartetRelabel π) = permute (quartetRelabel π) * X := by
  rw [X, tree_smul_mul, tree_mul_smul, Finset.sum_mul]
  simp_rw [relabel_generator]
  rw [← Finset.mul_sum, Equiv.sum_comp π S]

private theorem mean_action (π : Equiv.Perm (Fin 4)) (x : QuartetH) :
    quartetMean (quartetAction π x) = permute (quartetRelabel π) (quartetMean x) := by
  rw [quartetMean_apply, quartetMean_apply, map_smul]
  simp_rw [quartetAction_apply]
  rw [← map_sum, Equiv.sum_comp (quartetEdgePerm π) (fun i => x i)]

theorem quartetRho_symmetric (T : treeAlgebra) (U : quartetDom)
    (he : U.val = quartetRho T) : U ∈ quartetSymmetric := by
  rw [mem_quartetSymmetric, he]
  intro π
  have hc : permute (quartetRelabel π) ∈ Subalgebra.centralizer ℝ {X} := by
    intro V hv
    rw [mem_singleton_iff.mp hv]
    exact relabel_X π
  have ht : permute (quartetRelabel π) * T.val = T.val * permute (quartetRelabel π) :=
    T.property _ hc
  refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => ?_
  change quartetAction π (quartetLift T.val x) i = quartetLift T.val (quartetAction π x) i
  rw [quartetAction_apply, quartetLift_apply, quartetLift_apply, mean_action]
  exact DFunLike.congr_fun ht _

theorem quartetP_symmetric : (⟨quartetP, quartetP_mem⟩ : quartetDom) ∈ quartetSymmetric :=
  quartetRho_symmetric 1 _ rfl

theorem quartetA_symmetric : (⟨quartetA, quartetA_mem⟩ : quartetDom) ∈ quartetSymmetric := by
  let T : quartetDom := ⟨quartetRho (treeCoordinate ^ 2),
    quartetLift_mem (reducedTreeAlg.pow_mem X_mem_reduced 2)⟩
  let C := Subalgebra.centralizer ℝ (range quartetAction)
  have ht : quartetRho (treeCoordinate ^ 2) ∈ C :=
    quartetRho_symmetric (treeCoordinate ^ 2) T rfl
  have hp : quartetP ∈ C := quartetP_symmetric
  change quartetA ∈ C
  unfold quartetA
  exact C.smul_mem (C.sub_mem ht (C.smul_mem hp _)) _

theorem quartetSymmetric_inverse {T : quartetDom} (ht : T ∈ quartetSymmetric) :
    Ring.inverse T ∈ quartetSymmetric := by
  by_cases hu : IsUnit T
  · rw [mem_quartetSymmetric] at ht ⊢
    intro π
    have hl : T.val * (Ring.inverse T).val = 1 :=
      congrArg Subtype.val (Ring.mul_inverse_cancel _ hu)
    have hv : IsUnit T.val := hu.map quartetDom.valA
    apply hv.mul_left_cancel
    rw [← mul_assoc, ← ht π, mul_assoc, hl, ← mul_assoc, hl, mul_one, one_mul]
  · rw [Ring.inverse_non_unit _ hu]
    exact quartetSymmetric.zero_mem

theorem quartetPencil_symmetric (w : ℝ) (u : B) :
    (M₆).pencil w u ∈ quartetSymmetric := by
  let C := Subalgebra.centralizer ℝ (range quartetAction)
  have hp : quartetP ∈ C := quartetP_symmetric
  have ha : quartetA ∈ C := quartetA_symmetric
  have hu : quartetMulBase u ∈ C := quartetMulBase_symmetric u
  change (M₆).prec w u ∈ C
  rw [SubordinationModel.prec, SubordinationModel.C_apply]
  exact C.add_mem (C.sub_mem (C.sub_mem (C.smul_mem hp w) ha)
    (C.mul_mem (C.mul_mem hp hu) hp)) (C.sub_mem C.one_mem hp)

theorem quartetCornerInverse_symmetric (w : ℝ) (u : B) :
    (M₆).cornerInverse w u ∈ quartetSymmetric :=
  quartetSymmetric.mul_mem (quartetSymmetric.mul_mem quartetP_symmetric
    (quartetSymmetric_inverse (quartetPencil_symmetric w u))) quartetP_symmetric

theorem quartetSymTrace_mulBase (u : B) :
    quartetSymTrace ⟨quartetMulBase u, quartetMulBase_mem u⟩ = quartetTau u ∧
      quartetTau u = quartetTau (quartetE ⟨quartetMulBase u, quartetMulBase_mem u⟩) := by
  have he : quartetE ⟨quartetMulBase u, quartetMulBase_mem u⟩ = u := (M₆).E_mulBase u
  rw [quartetSymTrace_eq_of_symmetric (quartetMulBase_symmetric u), he]
  exact ⟨rfl, rfl⟩

theorem quartetSymTrace_cornerInverse (w : ℝ) (u : B) :
    quartetSymTrace ((M₆).cornerInverse w u) = quartetTau (quartetE ((M₆).cornerInverse w u)) :=
  quartetSymTrace_eq_of_symmetric (quartetCornerInverse_symmetric w u)

/-- Throughout the certified ray the branch gives the normalized corner trace. -/
theorem quartetConcrete_solution_trace {w : ℝ} (hw : 35330 / 100000 ≤ w) :
    6 * quartetTau ((q₆).solution w) =
      6 * quartetSymTrace ((M₆).cornerInverse w (baseR β₆ ((q₆).solution w))) := by
  rw [quartetSymTrace_cornerInverse]
  exact congrArg (fun g => 6 * quartetTau g) ((q₆).solution_spec hw).2.symm

/-- At infinity the entire series is the zero-extended inverse evaluated on
the analytic branch. -/
theorem quartetConcrete_ncResolvent_eq_cornerInverse :
    ∀ᶠ w : ℝ in atTop, ncResolvent (avgCumulant β₆) (baseEmbed M₆) (M₆).E
      ((M₆).cornerInverse w 0) = (M₆).cornerInverse w (baseR β₆ ((q₆).solution w)) := by
  obtain ⟨_, _, h⟩ := (q₆).test
  filter_upwards [h.eventually_ncResolvent, quartetConcrete_ncResolvent_eq_solution]
    with w hk he
  rw [← he]
  exact hk.1

theorem quartetConcrete_ncResolvent_trace :
    ∀ᶠ w : ℝ in atTop, quartetSymTrace (ncResolvent (R := (M₆).dom)
      (avgCumulant β₆) (baseEmbed M₆) (M₆).E ((M₆).cornerInverse w 0)) =
        quartetTau ((q₆).solution w) := by
  filter_upwards [quartetConcrete_ncResolvent_eq_cornerInverse,
    eventually_ge_atTop (35330 / 100000 : ℝ)] with w hk hw
  exact (congrArg (fun T : (M₆).dom => quartetSymTrace T) hk).trans
    ((quartetSymTrace_cornerInverse w _).trans (congrArg quartetTau ((q₆).solution_spec hw).2))

end Paley.FreeProb
