/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisBulkTail
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows9And11And12OutlierSectorBridge
import Mathlib.Tactic

/-!
Transfer a joint inequality to clique frames using the enlarged representation.
The state, the continuous weights and the finite charts are those of SignedLineFrameTransfer.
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
open Rows7To12FromOpenWordCascadePush (compileWord poly Approx VWeight comboWord approx_combo
  symmetrize sym_eval pieceWord)
open Row12FromOpenWordBridge Row12AndRows911BulkMomentsPush
open Row12TwoCopyOperatorBridge WeightedInverse Row12IndependentMarkBridge

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

variable {A C : Family} {L N : Combo}

open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge
open Row12AndRows911BulkMomentsPush Row10AndRow7OpenWordBridge
open scoped BigOperators
theorem frame_upper (ha : Realizes A L) (hs : RealSymmetric A)
    {e : ℝ} (hu : ∀ x, ⟪x, op ho L x⟫ ≤ e * ‖x‖ ^ 2) : OnCliques A e := by
  have hp : PosOp (op ho (offsetCombo e L)) := by
    intro x
    rw [offset_op, _root_.sub_apply, inner_sub_right, _root_.smul_apply,
      real_inner_smul_right, sub_nonneg]
    have h := hu (chart ho x)
    rw [← mul_apply_eq_comp, chart_right ho ha, chart_symm, ← mul_apply_eq_comp,
      chart_left ho ha, ← real_inner_self_eq_norm_sq, chart_symm, (chart_projection ho).idem] at h
    exact h
  have htail := bulk_pos ho (rep_offset e ha) (offset_symm e hs) hp
  intro seq c hc hq hr ε hε
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  filter_upwards [frame_lower (frameCorrection_of_bulkTail hc htail) seq hq hr hε] with k hk
  have h1 := state_unit (card_zmod_mod_four _ (seq.mod_four k)) (seq.clique k)
    (seq.card_ge_five k)
  change -ε ≤ state (seq.S k) (e • 1 - A (seq.p k)) at hk
  rw [map_sub, map_smul, smul_eq_mul, h1, mul_one] at hk
  change state (seq.S k) (A (seq.p k)) ≤ _
  linarith only [hk]

theorem combo_upper {ι : Type} [Fintype ι] (b : ℝ) (w : ι → ℝ × Piece VWeight)
    (ha : Realizes A L) (hs : RealSymmetric A)
    (hu : ∀ x, ⟪x, limitOp ho b (comboWord w) x⟫ + ⟪x, op ho L x⟫ ≤ 0) :
    OnCliques (fun p => combo (ZMod p) b w + A p) 0 := by
  intro seq c hc hp hr ε hε
  let d := ε / 3
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨_,e,he,hw⟩ := approx_combo b w
  obtain ⟨j,hej,hj⟩ := ((he.eventually (ge_mem_nhds hd)).and
    (near_norm (E := Op ho) (u := fun j => symbolOp ho b (comboWord w j))
      (x := limitOp ho b (comboWord w)) (combo_limit ho b w) hd)).exists
  let u := comboWord w j
  have hbound : OnCliques (fun p => poly b (symmetrize u) p + A p) d := by
    refine frame_upper ho (rep_add (realizes_poly b (symmetrize u)) ha)
      (fun p _ h => (symm_poly b u p h).add (hs p h)) ?_
    intro x
    rw [op_append, _root_.add_apply, inner_add_right]
    change ⟪x, symbolOp ho b (symmetrize u) x⟫ + _ ≤ _
    rw [symmetrize_form]
    let T := symbolOp ho b u - limitOp ho b (comboWord w)
    have ht : ⟪x, T x⟫ ≤ d * ‖x‖ ^ 2 := by
      refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
        (T.le_opNorm _) (norm_nonneg _)).trans ?_)
      have hh : ‖T‖ ≤ d := hj.le
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖x‖)]
    rw [show T = symbolOp ho b u - limitOp ho b (comboWord w) from rfl,
      _root_.sub_apply, inner_sub_right] at ht
    linarith only [ht, hu x]
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  filter_upwards [hbound seq hc hp hr d hd] with k hk
  have hq := seq.mod_four k
  have h1 := state_unit (card_zmod_mod_four _ hq) (seq.clique k) (seq.card_ge_five k)
  have herr := state_bound (hw j _ hq).2 h1
  rw [map_sub] at herr
  simp only [testValue, map_add, state_symm_poly hq] at hk ⊢
  change -e j ≤ state (seq.S k) (poly b u (seq.p k)) - _ at herr
  unfold d at hej hk
  linarith only [herr, hej, hk]

end

end Paley.Higher.FourAxis
