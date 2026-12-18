/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisCompletion
import all Paley.Higher.FourAxisCompletion
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
The limiting representation of the six-axis words.
We follow the trace norm argument in Rows7To12ModelComparisonsPush.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.SquareAxis (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

def preOp (x : words) : Pre ho →L[ℝ] Pre ho :=
  let T := (pre ho).toLinearMap ∘ₗ LinearMap.mul ℝ ↥words x ∘ₗ (pre ho).symm.toLinearMap
  T.mkContinuous (uniform x).choose fun y => by
    have h := mul_le ho x ((pre ho).symm y) (uniform x).choose_spec
    simp only [vec, Completion.norm_coe] at h
    exact h

def act (x : words) : Op ho := (preOp ho x).completion

theorem act_vec (x y : words) : act ho x (vec ho y) = vec ho (x * y) :=
  ContinuousLinearMap.completion_apply_coe (preOp ho x) (pre ho y)

theorem op_ext {A B : Op ho} (h : ∀ x, A (vec ho x) = B (vec ho x)) : A = B :=
  ContinuousLinearMap.ext fun z =>
    (dense ho).induction_on z (isClosed_eq A.continuous B.continuous) h

def rep : words →ₐ[ℝ] Op ho where
  toFun := act ho
  map_zero' := by
    apply op_ext
    intro x
    rw [act_vec, zero_mul]
    exact map_zero (Completion.toComplL : Pre ho →L[ℝ] Space ho)
  map_one' := by
    apply op_ext
    intro x
    rw [act_vec, one_mul]
    rfl
  map_mul' a b := by
    apply op_ext
    intro x
    rw [mul_apply_eq_comp, act_vec, act_vec, act_vec, mul_assoc]
  map_add' a b := by
    apply op_ext
    intro x
    rw [_root_.add_apply, act_vec, act_vec, act_vec, add_mul]
    exact map_add (Completion.toComplL : Pre ho →L[ℝ] Space ho) (pre ho (a * x)) (pre ho (b * x))
  commutes' r := by
    apply op_ext
    intro x
    rw [act_vec, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self]
    exact map_smul (Completion.toComplL : Pre ho →L[ℝ] Space ho) r (pre ho x)

def op (L : Combo) : Op ho := rep ho (elt L)

def vacuum := vec ho 1

theorem op_vec (L : Combo) (x : words) : op ho L (vec ho x) = vec ho (elt L * x) :=
  act_vec ho _ _

theorem op_mul (L M : Combo) :
    op ho (times L M) = op ho L * op ho M := by
  unfold op
  rw [← map_mul]
  exact congrArg (rep ho) (Subtype.ext (funext fun _ => runCombo_times ..))

theorem op_append (L M : Combo) : op ho (L ++ M) = op ho L + op ho M := by
  unfold op
  rw [← map_add]
  exact congrArg (rep ho) (Subtype.ext (funext fun _ => runCombo_append ..))

theorem op_scale (r : ℝ) (L : Combo) : op ho (scaleCombo r L) = r • op ho L := by
  unfold op
  rw [← map_smul]
  exact congrArg (rep ho) (Subtype.ext (funext fun _ => runCombo_scaleCombo ..))

theorem vacuum_trace (L : Combo) :
    ⟪vacuum ho, op ho L (vacuum ho)⟫ = evalLin modelTrace L := by
  rw [vacuum, op_vec, mul_one]
  refine tendsto_nhds_unique (inner_limit ho 1 (elt L)) ((trace_limit ho L).congr' ?_)
  exact Eventually.of_forall fun n => by
    change normTrace (ev L n) = normTrace ((1 : Mat n)ᵀ * ev L n)
    rw [transpose_one, Matrix.one_mul]

theorem vacuum_path (w : Script) :
    ⟪vacuum ho, op ho (single w) (vacuum ho)⟫ = modelTrace w := by
  rw [vacuum_trace]
  simp [single, evalLin]

/-- A bounded trace norm error vanishes even between two unrelated word vectors. -/
theorem matrix_element {L : Combo} {A : ∀ n, Mat n} {R : ℝ}
    (h : ∀ n, RemBound (A n - ev L n) R) (x y : words) :
    Tendsto (fun n => normTrace ((x.val n)ᵀ * A n * y.val n)) atTop
      (𝓝 ⟪vec ho x, op ho L (vec ho y)⟫) := by
  obtain ⟨a, ha⟩ := uniform x
  obtain ⟨b, hb⟩ := uniform y
  have ht : Tendsto (fun n => (Fintype.card (FieldAt n)ˣ : ℝ)) atTop atTop := by
    simp only [FieldAt, Fintype.card_units, ZMod.card]
    exact tendsto_natCast_atTop_atTop.comp
      ((tendsto_sub_atTop_nat 1).comp primeModFourSeq_tendsto_atTop)
  have he : Tendsto (fun n => normTrace ((x.val n)ᵀ * (A n - ev L n) * y.val n))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := a * R * b)).div_atTop ht)
    exact Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs]
      exact (h n).abs_normTrace_mul_mul_le (matOpNormLe_transpose (ha n)) (hb n)
  rw [op_vec]
  have h' := he.add (inner_limit ho x (elt L * y))
  rw [zero_add] at h'
  refine h'.congr' (Eventually.of_forall fun n => ?_)
  change _ + normTrace ((x.val n)ᵀ * (ev L n * y.val n)) = _
  simp only [normTrace, Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc,
    sub_div, sub_add_cancel]

theorem form_ext {A B : Op ho}
    (h : ∀ x y, ⟪vec ho x, A (vec ho y)⟫ = ⟪vec ho x, B (vec ho y)⟫) : A = B := by
  apply op_ext
  intro y
  apply ext_inner_left ℝ
  intro z
  exact (dense ho).induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun x => h x y

theorem op_eq {L M : Combo} {A : ∀ n, Mat n} {R S : ℝ}
    (h : ∀ n, RemBound (A n - ev L n) R)
    (g : ∀ n, RemBound (A n - ev M n) S) : op ho L = op ho M :=
  form_ext ho fun x y => tendsto_nhds_unique
    (matrix_element ho h x y) (matrix_element ho g x y)

def Viewed (A : Family) (T : Op ho) : Prop :=
  ∀ x y : words, Tendsto (fun n => normTrace
    ((x.val n)ᵀ * localTorusExt (A (prime n)) * y.val n)) atTop (𝓝 ⟪vec ho x, T (vec ho y)⟫)

variable {ho}

theorem viewed {A : Family} {L : Combo} (h : Realizes A L) : Viewed ho A (op ho L) := by
  obtain ⟨R, a, c, -, -, -, ht⟩ := h
  exact matrix_element ho (R := R) fun n => (ht _ (good n)).1.1

theorem Viewed.unique {A : Family} {T U : Op ho} (h : Viewed ho A T)
    (g : Viewed ho A U) : T = U :=
  form_ext ho fun x y => tendsto_nhds_unique (h x y) (g x y)

theorem Viewed.symm {A : Family} {T : Op ho} (h : Viewed ho A T)
    (ha : ∀ p [Fact p.Prime], p % 4 = 1 → (A p).IsSymm) : SymOp T := by
  have hs (x y : words) : ⟪T (vec ho x), vec ho y⟫ = ⟪vec ho x, T (vec ho y)⟫ := by
    rw [real_inner_comm]
    refine tendsto_nhds_unique (h y x) ((h x y).congr ?_)
    intro n
    simp only [normTrace]
    rw [← trace_transpose]
    simp only [localTorusExt, transpose_mul, transpose_transpose, (ha _ (good n)).eq,
      Matrix.mul_assoc]
  intro x y
  refine (dense ho).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  exact (dense ho).induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) (hs u)

private theorem sandwich_bound {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ}
    {c : ℝ} (h : matOpNormLe A c) (x y : Matrix ι ι ℝ) :
    2 * normTrace (xᵀ * A * y) ≤ c * (normTrace (xᵀ * x) + normTrace (yᵀ * y)) := by
  have he : normTrace (xᵀ * A * y) = (∑ j, x.col j ⬝ᵥ (A *ᵥ y.col j)) /
      (Fintype.card ι : ℝ) := by
    rw [Matrix.mul_assoc]
    simp only [normTrace, trace, diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
      col_apply, transpose_apply]
  rw [he, gram, gram, ← add_div, ← mul_div_assoc, ← mul_div_assoc, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  have hb := (le_abs_self _).trans (h.abs_dotProduct_mulVec_le (x.col i) (y.col i))
  have ht := mul_nonneg h.1 (sq_nonneg (Real.sqrt (x.col i ⬝ᵥ x.col i) -
    Real.sqrt (y.col i ⬝ᵥ y.col i)))
  rw [sub_sq, Real.sq_sqrt (dotProduct_self_nonneg _),
    Real.sq_sqrt (dotProduct_self_nonneg _)] at ht
  linarith only [hb, ht]

theorem Viewed.bound {A : Family} {T : Op ho} (h : Viewed ho A T)
    {c : ℝ} (ha : ∀ p [Fact p.Prime], p % 4 = 1 → matOpNormLe (A p) c) : ‖T‖ ≤ c := by
  have hc := (ha _ (good 0)).1
  have aux (x y : Space ho) : 2 * ⟪x, T y⟫ ≤ c * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    refine (dense ho).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro u
    refine (dense ho).induction_on y (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro v
    exact le_of_tendsto_of_tendsto' ((h u v).const_mul _)
      (((norm_limit ho u).add (norm_limit ho v)).const_mul _) fun n =>
        sandwich_bound (matOpNormLe_localTorusExt (ha _ (good n))) _ _
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
  intro y hy
  by_cases hz : ‖T y‖ = 0
  · exact hz.trans_le hc
  have ht := aux (‖T y‖⁻¹ • T y) y
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hz, hy,
    real_inner_smul_left, real_inner_self_eq_norm_sq, sq ‖T y‖, inv_mul_cancel_left₀ hz] at ht
  linarith

theorem Viewed.sub {A B : Family} {T U : Op ho} (h : Viewed ho A T)
    (g : Viewed ho B U) : Viewed ho (fun p => A p - B p) (T - U) := by
  intro x y
  simp only [sub_apply, inner_sub_right, localTorusExt_sub, Matrix.mul_sub, Matrix.sub_mul,
    normTrace, trace_sub, sub_div]
  exact (h x y).sub (g x y)

end

end Paley.Higher.FourAxis
