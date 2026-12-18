/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairLocalFamily
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Products and adjoints of represented matrix families.

This lets a mixed quadratic form use an arbitrary ordered product, with
symmetrization only at the last step.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

open Row5DetAndAltOpenPaths Row5FiniteFieldChart

open Row5SineSpaceModel AmalgamatedCentering Row5PunctureAndRuleCombinatorics
open Rows7To12FromOpenWordCascadePush Rows9And11And12OutlierSectorBridge
open Rows7To12ModelComparisonsPush
open scoped RealInnerProductSpace

variable (ho : Rows6To23.OpenWordCancellationStmt)
variable {A B : Family} {L N : OpenCombo}

def adjCombo (L : OpenCombo) : OpenCombo :=
  L.map fun t => (t.1, t.2.adj)

theorem adj_eval (L : OpenCombo) : evalCombo K hq (adjCombo L) = (evalCombo K hq L)ᵀ := by
  induction L <;> simp_all only [adjCombo, List.map_cons, List.map_nil, evalCombo_cons,
    evalCombo_nil, transpose_zero, transpose_add, transpose_smul, evalOpenPath_transpose]

theorem adj_pair (L : OpenCombo) (x y : Space ho) :
    ⟪op ho L x, y⟫ = ⟪x, op ho (adjCombo L) y⟫ := by
  refine (dense ho).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  refine (dense ho).induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  rw [op_vec, op_vec]
  refine tendsto_nhds_unique (inner_limit ho _ _) ((inner_limit ho _ _).congr ?_)
  intro n
  simp only [Subalgebra.coe_mul, Pi.mul_apply, elt, ev, adj_eval, transpose_mul,
    Matrix.mul_assoc]

theorem adj_rem {ι : Type*} [Fintype ι] {R : Matrix ι ι ℝ} {r : ℝ} (h : RemBound R r) :
    RemBound Rᵀ r := by
  obtain ⟨l,rfl,hl⟩ := h
  refine ⟨l.map Prod.swap, ?_, le_trans (le_of_eq ?_) hl⟩
  · clear hl
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [rankOneSum_cons, transpose_add, ih, List.map_cons, rankOneSum_cons]
      congr 1
      ext
      simp [Matrix.vecMulVec, mul_comm]
  · clear hl
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.map_cons, rankOneWeight_cons, rankOneWeight_cons, ih]
      simp [rankOneSize, mul_comm]

theorem rep_adj (h : Represents A L) : Represents (fun p => (A p)ᵀ) (adjCombo L) := by
  obtain ⟨R, a, c, hr, hc', ha, he⟩ := h
  refine ⟨R,a,c,hr,hc',ha,?_⟩
  intro p _ hp
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := he p hp
  refine ⟨⟨?_,?_⟩, matOpNormLe_transpose h₃⟩
  · rw [adj_eval]
    have h := adj_rem h₁
    rw [transpose_sub, localTorusExt, transpose_mul, transpose_mul, transpose_transpose,
      ← Matrix.mul_assoc] at h
    exact h
  · rw [adj_eval]
    exact matOpNormLe_transpose h₂

theorem rep_mul (h : Represents A L) (g : Represents B N) :
    Represents (fun p => A p * B p) (comboMul L N) := by
  obtain ⟨R,a,c,hr,hc',ha,he⟩ := h
  obtain ⟨S,b,d,hs,hd,hb,hf⟩ := g
  have hc0 := zero_le_one.trans hc'
  have hd0 := zero_le_one.trans hd
  refine ⟨R*d+c*S,c*d,c*d,by positivity,one_le_mul_of_one_le_of_one_le hc' hd, le_rfl,?_⟩
  intro p _ hp
  obtain ⟨h₁,h₂⟩ := he p hp
  obtain ⟨g₁,g₂⟩ := hf p hp
  exact ⟨(h₁.mono le_rfl ha).mul (g₁.mono le_rfl hb) g₂, matOpNormLe_mul h₂ g₂⟩

def selfPart {ι : Type*} (M : Matrix ι ι ℝ) := (1 / 2 : ℝ) • (M + Mᵀ)

theorem selfPart_dot {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (selfPart M *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
  rw [selfPart, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_add, Matrix.dotProduct_mulVec v Mᵀ, ← Matrix.mulVec_transpose,
    transpose_transpose, dotProduct_comm _ v]
  ring

theorem rep_link (h : Represents A L) :
    Link ho (fun p => selfPart (A p)) (fun x => ⟪x,op ho L x⟫) := by
  refine ⟨?_,_,rep_scale (1/2) (rep_add h (rep_adj h)),?_⟩
  · intro p _ hp
    change (selfPart (A p)).IsHermitian
    rw [selfPart, isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_add,
      transpose_transpose, add_comm]
  · intro x
    rw [op_scale, op_append, _root_.smul_apply, _root_.add_apply, real_inner_smul_right,
      inner_add_right, ← adj_pair, real_inner_comm x (op ho L x)]
    ring

theorem rep_cross (h : Represents A L) (g : Represents B N) :
    Link ho (fun p => selfPart ((A p)ᵀ * B p)) (fun x => ⟪op ho L x, op ho N x⟫) := by
  have he := rep_link ho (rep_mul (rep_adj h) g)
  simp_rw [op_mul, mul_apply_eq_comp, ← adj_pair] at he
  exact he

theorem rep_id : Represents (fun _ => 1) dPlusCombo :=
  ⟨1/2,1,1,by norm_num,le_rfl,le_rfl,fun p _ hp =>
    ⟨localOpenLift_one (card_zmod_mod_four p hp), matOpNormLe_one⟩⟩

theorem rep_x : Represents (fun p => localX (ZMod p)) localXCombo :=
  ⟨1,1,1,zero_le_one,le_rfl,le_rfl,fun p _ hp =>
    ⟨localOpenLift_localX (card_zmod_mod_four p hp),
      matOpNormLe_localX (card_zmod_mod_four p hp)⟩⟩

theorem rep_v : Represents (fun p => opV (ZMod p)) (chartChebCombo 2) := by
  refine ⟨2,2,2,by norm_num,by norm_num,le_rfl,?_⟩
  intro p _ hp
  have hq := card_zmod_mod_four p hp
  have hv := AppendixAL2.abs_torusVertexV_le_two hq
  dsimp only
  rw [← Row10AndRow7OpenWordBridge.chartCheb_two]
  constructor
  · simpa using localOpenLift_chartCheb hq hv 2
  · simpa using matOpNormLe_chartCheb hv 2

def centerCombo (c : ℝ) := chartChebCombo 2 ++ scaleCombo (-c) dPlusCombo

def centerV (K : Type) [Field K] [Fintype K] [DecidableEq K] (c : ℝ) :=
  opV K + (-c) • (1 : ChartMat K)

theorem rep_center (c : ℝ) :
    Represents (fun p => centerV (ZMod p) c) (centerCombo c) :=
  rep_add rep_v (rep_scale (-c) rep_id)

theorem op_center (c : ℝ) (x : Space ho) :
    op ho (centerCombo c) x =
      chart ho (vertex ho (chart ho x)) - c • chart ho x := by
  rw [centerCombo, chartChebCombo, op_append, op_scale, op_mul, op_mul, _root_.add_apply,
    _root_.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, neg_smul, ← sub_eq_add_neg]
  rfl

end

end Paley.Higher.SignedLines
