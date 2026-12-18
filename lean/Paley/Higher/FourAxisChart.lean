/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisOperators
public import Paley.Higher.FourAxisShifts
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
The closure of the chart projection and the quadratic form test in the enlarged space.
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

noncomputable section

open Rows7To12FromOpenWordCascadePush (compileWord poly represents_poly)
attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

theorem realizes_promote {L : OpenCombo} {A : Family}
    (h : Rows7To12FromOpenWordCascadePush.Represents A L) : Realizes A (promote L) := by
  obtain ⟨R, a, c, hr, hc, hac, ht⟩ := h
  refine ⟨R, a, c, hr, hc, hac, ?_⟩
  intro p _ hp
  exact ⟨promote_lift (ht p hp).1, (ht p hp).2⟩

theorem realizes_poly (b : ℝ) (w : PolyWord) : Realizes (poly b w) (promote (compileWord b w)) :=
  realizes_promote (represents_poly b w)

def chart : Op ho := op ho (promote dPlusCombo)

def sign : Op ho := op ho (promote signProjCombo)

def chartVac : Space ho := (2 : ℝ) • chart ho (vacuum ho)

def symbolOp (b : ℝ) (w : PolyWord) := op ho (promote (compileWord b w))

theorem chart_view : Viewed ho (fun _ => 1) (chart ho) :=
  matrix_element ho (R := 1 / 2) fun n =>
    (promote_lift (localOpenLift_one (card_zmod_mod_four _ (good n)))).1

theorem sign_view : Viewed ho (fun p => signProj (ZMod p)) (sign ho) :=
  matrix_element ho (R := 1) fun n =>
    (promote_lift (localOpenLift_signProj (card_zmod_mod_four _ (good n)))).1

theorem chart_symm : SymOp (chart ho) :=
  (chart_view ho).symm fun _ _ _ => Matrix.transpose_one

theorem sign_symm : SymOp (sign ho) :=
  (sign_view ho).symm fun _ _ _ => Quartet.signProj_isSymm

theorem chart_norm : ‖chart ho‖ ≤ 1 :=
  (chart_view ho).bound fun _ _ _ => matOpNormLe_one

theorem sign_norm : ‖sign ho‖ ≤ 1 :=
  (sign_view ho).bound fun p _ hp => matOpNormLe_signProj (card_zmod_mod_four p hp)

theorem symbol_view (b : ℝ) (w : PolyWord) : Viewed ho (poly b w) (symbolOp ho b w) :=
  viewed (realizes_poly b w)

theorem chart_left {A : Family} {L : Combo} (h : Realizes A L) :
    chart ho * op ho L = op ho L := by
  obtain ⟨R, a, c, -, -, -, ht⟩ := h
  rw [chart, ← op_mul]
  apply op_eq ho (A := fun n => localTorusExt (A (prime n))) (R := 1 / 2 * c + 1 * R)
    (S := R) _ (fun n => (ht _ (good n)).1.1)
  intro n
  obtain ⟨hl, hn⟩ := ht _ (good n)
  have hh := (promote_lift (localOpenLift_one _)).mul hl hn
  rw [Matrix.one_mul] at hh
  exact hh.1

theorem chart_right {A : Family} {L : Combo} (h : Realizes A L) :
    op ho L * chart ho = op ho L := by
  obtain ⟨R, a, c, -, -, -, ht⟩ := h
  rw [chart, ← op_mul]
  apply op_eq ho (A := fun n => localTorusExt (A (prime n))) (R := R * 1 + a * (1 / 2))
    (S := R) _ (fun n => (ht _ (good n)).1.1)
  intro n
  have hh := (ht _ (good n)).1.mul (promote_lift (localOpenLift_one _)) matOpNormLe_one
  rw [Matrix.mul_one] at hh
  exact hh.1

theorem chart_idem : chart ho * chart ho = chart ho := by
  refine chart_left ho (A := fun _ => 1) ⟨1 / 2, 1, 1, by norm_num, le_rfl, le_rfl, ?_⟩
  exact fun p _ hp => ⟨promote_lift (localOpenLift_one (card_zmod_mod_four p hp)), matOpNormLe_one⟩

theorem chart_projection : OrthoProj (chart ho) :=
  ⟨chart_symm ho, fun x => DFunLike.congr_fun (chart_idem ho) x⟩

theorem op_pow (L : Combo) (k : ℕ) :
    op ho (power L k) = chart ho * op ho L ^ k := by
  induction k with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ k ih => rw [power, op_mul, ih, mul_assoc, pow_succ]

theorem model_power {A : Family} {L : Combo} (h : Realizes A L) (k : ℕ) :
    moment L k = ⟪chartVac ho, (op ho L ^ k) (chartVac ho)⟫ := by
  have hh : chart ho * op ho L ^ k * chart ho = chart ho * op ho L ^ k := by
    cases k with
    | zero => rw [pow_zero, mul_one, chart_idem]
    | succ k => rw [pow_succ, mul_assoc, mul_assoc, chart_right ho h]
  rw [moment, ← vacuum_trace ho, op_pow, chartVac, map_smul, real_inner_smul_left,
    real_inner_smul_right, chart_symm ho, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hh]
  ring

theorem chartVac_unit : ⟪chartVac ho, chartVac ho⟫ = 1 := by
  have h : Realizes (fun _ => 1) (promote dPlusCombo) :=
    ⟨1 / 2, 1, 1, by norm_num, le_rfl, le_rfl,
      fun p _ hp => ⟨promote_lift (localOpenLift_one (card_zmod_mod_four p hp)), matOpNormLe_one⟩⟩
  simpa only [pow_zero, one_apply_eq_self, moment_zero] using (model_power ho h 0).symm

theorem model_gram {A : Family} {L : Combo} (h : Realizes A L)
    (hs : SymOp (op ho L)) (i k : ℕ) :
    ⟪(op ho L ^ i) (chartVac ho), (op ho L ^ k) (chartVac ho)⟫ = moment L (i + k) := by
  induction i generalizing k with
  | zero => rw [pow_zero, one_apply_eq_self, zero_add, model_power ho h]
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, hs, ← mul_apply_eq_comp, ← pow_succ', ih,
      Nat.succ_add, Nat.add_succ]

theorem form_of_upper {A : Family} {L : Combo} (h : Realizes A L)
    (hs : SymOp (op ho L)) {e : ℝ}
    (hu : ∀ x, ⟪x, op ho L x⟫ ≤ e * ‖x‖ ^ 2) : FormBound L e := by
  intro n
  rw [two_mul, add_assoc, ← model_gram ho h hs, ← model_gram ho h hs, pow_succ',
    mul_apply_eq_comp, real_inner_self_eq_norm_sq]
  exact hu _

theorem contraction {T : Op ho} (h : ‖T‖ ≤ 1) (x : Space ho) : ‖T x‖ ≤ ‖x‖ :=
  (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) h)

theorem chart_le (x : Space ho) : ⟪x, chart ho x⟫ ≤ ‖x‖ ^ 2 := by
  rw [sq]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (contraction ho (chart_norm ho) x) (norm_nonneg x))

end

end Paley.Higher.FourAxis
