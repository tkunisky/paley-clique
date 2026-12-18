/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedLineBulkTail
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.FreeProb.Rows9And11And12OutlierSectorBridge
import all Paley.FreeProb.Rows7To12ModelComparisons
import Mathlib.Tactic

/-!
Quadratic upper bounds on clique charts

The trace against the clique frame is a positive linear functional.
It is invariant under transposition, so symmetrizing the polynomial approximation
does not change its value.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open Paley.Arithmetic AppendixAAdmissible Row5PunctureAndRuleCombinatorics
open Row5DetAndAltOpenPaths Row5SineDiagonalization AmalgamatedCentering
open Rows7To12FromOpenWordCascadePush ChartToOpenPathComparison
open Rows9And11And12OutlierSectorBridge Row12SpectralTailAndAnchorBridge
open FiveFaceCliqueBridge Paley.Quartet Paley.Spectral QuartetFreeMoments
open Filter Topology Matrix

variable {A C : Family} {L N : OpenCombo}

open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge
open Row12AndRows911BulkMomentsPush Row10AndRow7OpenWordBridge
open scoped BigOperators

section Frame

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def state (S : Finset (Option K)) : ChartMat K →ₗ[ℝ] ℝ where
  toFun M := normTrace (cliqueFrame S * M)
  map_add' _ _ := by rw [Matrix.mul_add, normTrace_add]
  map_smul' r M := by
    simp only [Matrix.mul_smul, RingHom.id_apply, normTrace, trace_smul, smul_eq_mul,
      mul_div_assoc]

theorem state_eq (S : Finset (Option K)) (M : ChartMat K) :
    state S M = 𝔼 t ∈ orderedTriples S, cliqueChartVec S t ⬝ᵥ M *ᵥ cliqueChartVec S t :=
  normTrace_cliqueFrame_mul S M

theorem state_transpose (S : Finset (Option K)) (M : ChartMat K) :
    state S Mᵀ = state S M := by
  simp only [state_eq, dotProduct_transpose_mulVec]

variable {S : Finset (Option K)}

theorem state_unit (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hn : 5 ≤ S.card) :
    state S 1 = 1 := by
  change normTrace (cliqueFrame S * 1) = _
  rw [Matrix.mul_one, normTrace_cliqueFrame hq hc hn]

theorem state_bound {M : ChartMat K} {B : ℝ} (h : matOpNormLe M B)
    (hs : state S 1 = 1) : -B ≤ state S M := by
  rw [← mul_one (-B), ← hs, ← smul_eq_mul, ← map_smul, state_eq, state_eq]
  apply Finset.expect_le_expect
  intro t _
  let v := cliqueChartVec S t
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have he := (abs_le.mp (h.abs_dotProduct_mulVec_le v v)).1
  rw [mul_assoc, Real.mul_self_sqrt hv, ← neg_mul] at he
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  exact he

end Frame

def testValue (seq : PrimeCliqueSeq) (A : Family) (k : ℕ) : ℝ :=
  have : Fact (seq.p k).Prime := seq.prime k
  state (seq.S k) (A (seq.p k))

def OnCliques (A : Family) (e : ℝ) : Prop :=
  ∀ (seq : PrimeCliqueSeq) {c : ℝ}, 0 < c → Tendsto seq.p atTop atTop →
    Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, testValue seq A k ≤ e + ε

theorem frame_upper (ha : Represents A L) (hs : RealSymmetric A)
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

theorem symm_poly (b : ℝ) (w : PolyWord) : RealSymmetric (poly b (symmetrize w)) := by
  intro p _ hp
  rw [sym_eval hp, isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_add,
    transpose_transpose, add_comm]

theorem state_symm_poly {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (S : Finset (Option (ZMod p))) (b : ℝ) (w : PolyWord) :
    state S (poly b (symmetrize w) p) = state S (poly b w p) := by
  rw [sym_eval hp, map_smul, map_add, state_transpose, smul_eq_mul]
  ring

theorem combo_upper {ι : Type} [Fintype ι] (b : ℝ) (w : ι → ℝ × Piece VWeight)
    (ha : Represents A L) (hs : RealSymmetric A)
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
    refine frame_upper ho (rep_add (represents_poly b (symmetrize u)) ha)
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

end Paley.Higher.SignedLines
