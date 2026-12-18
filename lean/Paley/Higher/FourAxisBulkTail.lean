/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisSymbols
public import Paley.Higher.SignedLineFrameTransfer
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows9And11And12OutlierSectorBridge
import Mathlib.Tactic

/-!
A positive operator in the enlarged representation controls the lower spectral tail.
The growing moment argument follows SignedLineBulkTail.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open Row12SpectralTailAndAnchorBridge FiveFaceCliqueBridge Paley.Spectral
open SignedLines (RealSymmetric offset offset_symm OnCliques state state_eq testValue
  state_unit state_bound symm_poly state_symm_poly)
open Rows7To12FromOpenWordCascadePush (upper order_grows)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

variable {A C : Family} {L N : Combo}

theorem rep_add (ha : Realizes A L) (hc : Realizes C N) :
    Realizes (fun p => A p + C p) (L ++ N) := by
  obtain ⟨R,a,c,hr,hc₁,hac,h⟩ := ha
  obtain ⟨S,b,d,hs,hd,hbd,g⟩ := hc
  refine ⟨R+S,a+b,c+d,add_nonneg hr hs,by linarith, add_le_add hac hbd,?_⟩
  intro p _ hp
  exact ⟨(h p hp).1.add (g p hp).1, matOpNormLe_add (h p hp).2 (g p hp).2⟩

theorem rep_scale (r : ℝ) (ha : Realizes A L) :
    Realizes (fun p => r • A p) (scaleCombo r L) := by
  obtain ⟨R,a,c,hr,_,hac,h⟩ := ha
  refine ⟨|r| * R,|r| * a,max 1 (|r| * c),by positivity,le_max_left ..,
    le_max_of_le_right (mul_le_mul_of_nonneg_left hac (abs_nonneg _)),?_⟩
  intro p _ hp
  exact ⟨(h p hp).1.smul r, matOpNormLe_mono (matOpNormLe_smul (h p hp).2 r) (le_max_right ..)⟩

def offsetCombo (e : ℝ) (L : Combo) := scaleCombo e (promote dPlusCombo) ++ scaleCombo (-1) L

theorem rep_offset (e : ℝ) (ha : Realizes A L) :
    Realizes (offset e A) (offsetCombo e L) := by
  have hi : Realizes (fun _ => 1) (promote dPlusCombo) :=
    ⟨1/2,1,1,by norm_num,le_rfl,le_rfl,fun p _ hp =>
      ⟨promote_lift (localOpenLift_one (card_zmod_mod_four p hp)), matOpNormLe_one⟩⟩
  have h := rep_add (rep_scale e hi) (rep_scale (-1) ha)
  simp only [neg_one_smul, ← sub_eq_add_neg] at h
  exact h

theorem offset_op (e : ℝ) (L : Combo) :
    op ho (offsetCombo e L) = e • chart ho - op ho L := by
  rw [offsetCombo, op_append, op_scale, op_scale, neg_one_smul, ← sub_eq_add_neg]
  rfl

theorem shifted_moments (ha : Realizes A L) (hs : RealSymmetric A)
    (hp : PosOp (op ho L)) :
    ∃ M : ℝ, 0 < M ∧ ModelBound (offsetCombo M L) M := by
  have hrep := ha
  obtain ⟨_,_,M,_,hM,_,h⟩ := ha
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hr := rep_offset M hrep
  refine ⟨M,hm,modelBound_of_form hr ?_ hm (form_of_upper ho hr
    ((viewed hr).symm fun p _ h => isHermitian_iff_isSymm.mp (offset_symm M hs p h)) ?_)⟩
  · intro p _ hq
    exact upper (hs p hq) fun i =>
      (abs_le.mp (abs_eigenvalue_le_of_matOpNormLe (hs p hq) (h _ hq).2 i)).2
  · intro x
    rw [offset_op, _root_.sub_apply, _root_.smul_apply, inner_sub_right, real_inner_smul_right]
    exact (sub_le_self _ (hp x)).trans (mul_le_mul_of_nonneg_left (chart_le ho x) hm.le)

theorem bulk_of_moments (ha : Realizes A L) (hs : RealSymmetric A)
    {M : ℝ} (hm : 0 < M) (h : ModelBound (offsetCombo M L) M) :
    BulkTail A := by
  obtain ⟨D, _, hd⟩ := moment_comparison (rep_offset M ha)
  intro ε hε δ hδ
  have he : 0 < M + ε := by positivity
  have h₀ : 0 ≤ M / (M + ε) := by positivity
  have h₁ : M / (M + ε) < 1 := (div_lt_one he).mpr (by linarith)
  obtain ⟨K, hk, hdec⟩ := exists_llExp_decay h₀ h₁
  have hg : Tendsto (fun p : ℕ => 2 * llExp K p) atTop atTop :=
    tendsto_atTop_mono (fun _ => by omega) (order_grows hk)
  filter_upwards [eventually_ge_atTop 40, hg.eventually h,
    tendsto_natCast_atTop_atTop.eventually
      (hdec (D / (M + ε)) (δ / (M + ε)^2) (by positivity))] with p hp hb hdk
  intro inst hq
  obtain ⟨hm1, hdecay⟩ := hdk
  let n := llExp K p
  let k := 2 * n
  have hk0 : k ≠ 0 := by unfold k n; omega
  let t := tailPart (hs p hq) ε
  refine ⟨hs p hq, ?_⟩
  have htail : normTrace (t * t) * (M + ε)^k ≤
      (M + ε)^2 * normTrace ((offset M A p)^k) := by
    have heq : 2 * (n - 1) + 2 = k := by unfold k n; omega
    have hu := normTrace_tailPart_sq_mul_le (hs p hq) hm.le hε.le (2 * (n - 1))
      (pow_nonneg_of_even_shift (hs p hq) M ⟨n, by omega⟩)
    rw [heq] at hu
    exact hu
  have hpow : normTrace ((offset M A p)^k) ≤ M^k + D^k / Real.sqrt p :=
    (sub_le_iff_le_add'.mp (abs_le.mp (hd p hp hq k hk0)).2).trans (add_le_add hb le_rfl)
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have hfin : normTrace (t*t) ≤
      (M + ε)^2 * ((M/(M+ε))^k + (D/(M+ε))^k / Real.sqrt p) := by
    apply le_of_mul_le_mul_right _ (pow_pos he k)
    refine (htail.trans (mul_le_mul_of_nonneg_left hpow (sq_nonneg _))).trans_eq ?_
    rw [div_pow, div_pow, mul_assoc, add_mul, div_mul_cancel₀ _ (pow_ne_zero k he.ne'),
      div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero k he.ne')]
  refine (mul_le_mul_of_nonneg_left hfin hlog).trans ?_
  rw [mul_left_comm, mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hdecay

theorem bulk_pos (ha : Realizes A L) (hs : RealSymmetric A)
    (hp : PosOp (op ho L)) : BulkTail A := by
  obtain ⟨_,hm,h⟩ := shifted_moments ho ha hs hp
  exact bulk_of_moments ha hs hm h

end

end Paley.Higher.FourAxis
