/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows7To12FromOpenWordCascade
public import Paley.Tree.PhysicalResolventComparison
public import Paley.FreeProb.OperatorSpectralEdge
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic

/-!
# The tracial representation of the open words

Take the completion for the limiting normalized Hilbert–Schmidt form.
In this representation a uniformly bounded trace norm error gives the zero operator.
The chart vector has norm one after multiplication by two.

All constructions use open word cancellation.
The representation records the full trace, including marked words.
The vertex compression has the semicircle law on the closed span of
admissible tails.

* `comparisons_iff` characterizes all six comparisons by the vanishing
 of one upper edge for some value of the last mark parameter.
 Proving that it vanishes is open.
* `sign_of_pair`, `face_of_pair` and `row12Comparison_of_pair` give
 sufficient inequalities involving the pair operators and a projection.
* `row11Comparison_of_pair` uses the certified semicircle integral.
 The cubic law used for the other face test is different.
* `chart_form` computes the quadratic form for two copies.
 `twoCopies` supplies the representation data given the inner estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Rows7To12ModelComparisonsPush

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows7To12FromOpenWordCascadePush Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix

abbrev prime (n : ℕ) := (primeModFourSeq n).val

local instance instPrime (n : ℕ) : Fact (prime n).Prime :=
  ⟨(primeModFourSeq n).property.1⟩

theorem good (n : ℕ) : prime n % 4 = 1 := (primeModFourSeq n).property.2

abbrev FieldAt (n : ℕ) := ZMod (prime n)

abbrev Mat (n : ℕ) := Matrix (FieldAt n)ˣ (FieldAt n)ˣ ℝ

def ev (L : OpenCombo) (n : ℕ) : Mat n :=
  evalCombo (FieldAt n) (card_zmod_mod_four _ (good n)) L

def single (w : OpenPath) : OpenCombo := [(1, w)]

private theorem ev_single (w : OpenPath) (n : ℕ) :
    ev (single w) n = evalOpenPath (FieldAt n) (card_zmod_mod_four _ (good n)) w := by
  simp [ev, single, evalCombo]

private theorem ev_bound (L : OpenCombo) : ∃ C, ∀ n, matOpNormLe (ev L n) C := by
  induction L with
  | nil => exact ⟨0, fun _ => matOpNormLe_zero⟩
  | cons t l ih =>
    obtain ⟨C, h⟩ := ih
    refine ⟨|t.1| * openPathNormBound t.2 + C, fun n => ?_⟩
    rw [ev, evalCombo_cons]
    exact matOpNormLe_add (matOpNormLe_smul (matOpNormLe_evalOpenPath_uncond _ _) _) (h n)

variable (ho : Rows6To23.OpenWordCancellationStmt)

include ho in
theorem trace_limit (L : OpenCombo) :
    Tendsto (fun n => normTrace (ev L n)) atTop (𝓝 (evalLin modelTrace L)) := by
  simp only [ev, normTrace, trace_evalCombo_div]
  induction L with
  | nil => exact tendsto_const_nhds
  | cons t l ih =>
    simp only [evalLin_cons, smul_eq_mul]
    refine Tendsto.add (Tendsto.const_mul _ ?_) ih
    obtain ⟨C, B, -, -, h⟩ := path_bound ho
    have ht := Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp primeModFourSeq_tendsto_atTop)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := C * B ^ wordComplexity t.2)).div_atTop ht)
    exact Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs]
      exact h _ (good n) (primeModFourSeq_ge_thirteen n) t.2

def words : Subalgebra ℝ (∀ n, Mat n) where
  carrier := Set.range ev
  add_mem' := by
    rintro _ _ ⟨L, rfl⟩ ⟨M, rfl⟩
    exact ⟨L ++ M, funext fun _ => evalCombo_append ..⟩
  mul_mem' := by
    rintro _ _ ⟨L, rfl⟩ ⟨M, rfl⟩
    exact ⟨comboMul L M, funext fun _ => evalCombo_comboMul ..⟩
  algebraMap_mem' r := by
    refine ⟨scaleCombo r (single []), ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    funext n
    rw [ev, evalCombo_scaleCombo]
    exact congrArg (r • ·) (ev_single [] n)

def elt (L : OpenCombo) : words := ⟨ev L, L, rfl⟩

theorem all_words (x : words) : ∃ L, x = elt L := by
  obtain ⟨L, h⟩ := x.property
  exact ⟨L, Subtype.ext h.symm⟩

theorem transpose_mem (x : words) : (fun n => (x.val n)ᵀ) ∈ words := by
  obtain ⟨L, rfl⟩ := all_words x
  refine ⟨L.map fun t => (t.1, t.2.adj), ?_⟩
  funext n
  change ev _ n = (ev L n)ᵀ
  induction L <;> simp_all only [ev, List.map_cons, List.map_nil, evalCombo_cons,
    evalCombo_nil, transpose_zero, transpose_add, transpose_smul, evalOpenPath_transpose]

def tr (x : words) := limUnder atTop fun n => normTrace (x.val n)

include ho in
private theorem tr_limit (x : words) :
    Tendsto (fun n => normTrace (x.val n)) atTop (𝓝 (tr x)) := by
  obtain ⟨L, rfl⟩ := all_words x
  change Tendsto (fun n => normTrace (ev L n)) atTop
    (𝓝 (limUnder atTop fun n => normTrace (ev L n)))
  rw [(trace_limit ho L).limUnder_eq]
  exact trace_limit ho L

def pair (x y : words) := limUnder atTop fun n => normTrace ((x.val n)ᵀ * y.val n)

include ho in
theorem pair_limit (x y : words) :
    Tendsto (fun n => normTrace ((x.val n)ᵀ * y.val n)) atTop (𝓝 (pair x y)) := by
  have h := tr_limit ho ((⟨_, transpose_mem x⟩ : words) * y)
  simp only [tr, Subalgebra.coe_mul, Pi.mul_apply] at h
  exact h

private theorem gram {ι : Type} [Fintype ι] (X : Matrix ι ι ℝ) :
    normTrace (Xᵀ * X) = (∑ j, X.col j ⬝ᵥ X.col j) / (Fintype.card ι : ℝ) := by
  simp [normTrace, trace, Matrix.mul_apply, dotProduct]

private theorem gram_bound {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} {c : ℝ}
    (h : matOpNormLe A c) (X : Matrix ι ι ℝ) :
    normTrace ((A * X)ᵀ * (A * X)) ≤ c ^ 2 * normTrace (Xᵀ * X) := by
  rw [gram, gram, ← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h.2 (X.col i))
    (Nat.cast_nonneg _)

/-- The open words carry the limiting trace form. -/
@[nolint unusedArguments]
def Pre (_ : Rows6To23.OpenWordCancellationStmt) := ↥words

instance : AddCommGroup (Pre ho) := inferInstanceAs (AddCommGroup ↥words)
instance : Module ℝ (Pre ho) := inferInstanceAs (Module ℝ ↥words)

abbrev wordCore (h : Rows6To23.OpenWordCancellationStmt) :
    PreInnerProductSpace.Core ℝ ↥words where
  inner x y := pair x y
  conj_inner_symm x y := by
    change pair y x = pair x y
    refine tendsto_nhds_unique (pair_limit h y x) ((pair_limit h x y).congr' ?_)
    exact Eventually.of_forall fun n => by
      simp only [normTrace]
      rw [← trace_transpose, transpose_mul, transpose_transpose]
  re_inner_nonneg x := by
    apply ge_of_tendsto' (pair_limit h x x)
    intro n
    rw [gram]
    exact div_nonneg (Finset.sum_nonneg fun i _ => dotProduct_self_nonneg _) (Nat.cast_nonneg _)
  add_left x y z := by
    refine tendsto_nhds_unique (pair_limit h (x + y) z)
      (((pair_limit h x z).add (pair_limit h y z)).congr' ?_)
    exact Eventually.of_forall fun n => by
      simp only [normTrace, Subalgebra.coe_add, Pi.add_apply, transpose_add, Matrix.add_mul,
        trace_add, add_div]
  smul_left x y r := by
    change pair (r • x) y = r * pair x y
    refine tendsto_nhds_unique (pair_limit h (r • x) y)
      (((pair_limit h x y).const_mul r).congr' ?_)
    exact Eventually.of_forall fun n => by
      simp only [normTrace, Subalgebra.coe_smul, Pi.smul_apply, transpose_smul, Matrix.smul_mul,
        trace_smul, smul_eq_mul, mul_div_assoc]

abbrev core : PreInnerProductSpace.Core ℝ (Pre ho) := wordCore ho

instance : SeminormedAddCommGroup (Pre ho) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := core ho)

instance : InnerProductSpace ℝ (Pre ho) := InnerProductSpace.ofCore (core ho)

open UniformSpace

/-- The completion identifies all null vectors. -/
abbrev Space := Completion (Pre ho)

abbrev Op := Space ho →L[ℝ] Space ho

def pre : words ≃ₗ[ℝ] Pre ho := LinearEquiv.refl ℝ ↥words

def vec (x : words) : Space ho := ↑(pre ho x)

theorem dense : DenseRange (vec ho) :=
  Completion.denseRange_coe.comp (pre ho).surjective.denseRange (Completion.continuous_coe _)

theorem inner_limit (x y : words) :
    Tendsto (fun n => normTrace ((x.val n)ᵀ * y.val n)) atTop (𝓝 ⟪vec ho x, vec ho y⟫) := by
  rw [vec, vec, Completion.inner_coe]
  exact pair_limit ho x y

theorem norm_limit (x : words) :
    Tendsto (fun n => normTrace ((x.val n)ᵀ * x.val n)) atTop (𝓝 (‖vec ho x‖ ^ 2)) := by
  rw [← real_inner_self_eq_norm_sq]
  exact inner_limit ho x x

theorem uniform (x : words) : ∃ c, ∀ n, matOpNormLe (x.val n) c := by
  obtain ⟨L, rfl⟩ := all_words x
  exact ev_bound L

theorem mul_le (x y : words) {c : ℝ} (h : ∀ n, matOpNormLe (x.val n) c) :
    ‖vec ho (x * y)‖ ≤ c * ‖vec ho y‖ := by
  have hc := (h 0).1
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  exact le_of_tendsto_of_tendsto' (norm_limit ho (x * y)) ((norm_limit ho y).const_mul _)
    fun i => gram_bound (h i) (y.val i)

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

def op (L : OpenCombo) : Op ho := rep ho (elt L)

def vacuum := vec ho 1

theorem op_vec (L : OpenCombo) (x : words) : op ho L (vec ho x) = vec ho (elt L * x) :=
  act_vec ho _ _

theorem op_mul (L M : OpenCombo) :
    op ho (comboMul L M) = op ho L * op ho M := by
  unfold op
  rw [← map_mul]
  exact congrArg (rep ho) (Subtype.ext (funext fun _ => evalCombo_comboMul ..))

theorem op_append (L M : OpenCombo) : op ho (L ++ M) = op ho L + op ho M := by
  unfold op
  rw [← map_add]
  exact congrArg (rep ho) (Subtype.ext (funext fun _ => evalCombo_append ..))

theorem op_scale (r : ℝ) (L : OpenCombo) : op ho (scaleCombo r L) = r • op ho L := by
  unfold op
  rw [← map_smul]
  exact congrArg (rep ho) (Subtype.ext (funext fun _ => evalCombo_scaleCombo ..))

theorem vacuum_trace (L : OpenCombo) :
    ⟪vacuum ho, op ho L (vacuum ho)⟫ = evalLin modelTrace L := by
  rw [vacuum, op_vec, mul_one]
  refine tendsto_nhds_unique (inner_limit ho 1 (elt L)) ((trace_limit ho L).congr' ?_)
  exact Eventually.of_forall fun n => by
    change normTrace (ev L n) = normTrace ((1 : Mat n)ᵀ * ev L n)
    rw [transpose_one, Matrix.one_mul]

theorem vacuum_path (w : OpenPath) :
    ⟪vacuum ho, op ho (single w) (vacuum ho)⟫ = modelTrace w := by
  rw [vacuum_trace]
  simp [single, evalLin]

/-- A bounded trace norm error vanishes even between two unrelated word vectors. -/
theorem matrix_element {L : OpenCombo} {A : ∀ n, Mat n} {R : ℝ}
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

theorem op_eq {L M : OpenCombo} {A : ∀ n, Mat n} {R S : ℝ}
    (h : ∀ n, RemBound (A n - ev L n) R)
    (g : ∀ n, RemBound (A n - ev M n) S) : op ho L = op ho M :=
  form_ext ho fun x y => tendsto_nhds_unique
    (matrix_element ho h x y) (matrix_element ho g x y)

def Viewed (A : Family) (T : Op ho) : Prop :=
  ∀ x y : words, Tendsto (fun n => normTrace
    ((x.val n)ᵀ * localTorusExt (A (prime n)) * y.val n)) atTop (𝓝 ⟪vec ho x, T (vec ho y)⟫)

variable {ho}

theorem viewed {A : Family} {L : OpenCombo} (h : Represents A L) : Viewed ho A (op ho L) := by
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

/-! ## The chart and its powers -/

variable (ho)

def chart : Op ho := op ho dPlusCombo

def sign : Op ho := op ho signProjCombo

def chartVac : Space ho := (2 : ℝ) • chart ho (vacuum ho)

def symbolOp (b : ℝ) (w : PolyWord) := op ho (compileWord b w)

theorem chart_view : Viewed ho (fun _ => 1) (chart ho) :=
  matrix_element ho (R := 1 / 2) fun n =>
    (localOpenLift_one (card_zmod_mod_four _ (good n))).1

theorem sign_view : Viewed ho (fun p => signProj (ZMod p)) (sign ho) :=
  matrix_element ho (R := 1) fun n =>
    (localOpenLift_signProj (card_zmod_mod_four _ (good n))).1

theorem chart_symm : SymOp (chart ho) :=
  (chart_view ho).symm fun _ _ _ => Matrix.transpose_one

theorem sign_symm : SymOp (sign ho) :=
  (sign_view ho).symm fun _ _ _ => Quartet.signProj_isSymm

theorem chart_norm : ‖chart ho‖ ≤ 1 :=
  (chart_view ho).bound fun _ _ _ => matOpNormLe_one

theorem sign_norm : ‖sign ho‖ ≤ 1 :=
  (sign_view ho).bound fun p _ hp => matOpNormLe_signProj (card_zmod_mod_four p hp)

theorem symbol_view (b : ℝ) (w : PolyWord) : Viewed ho (poly b w) (symbolOp ho b w) :=
  viewed (represents_poly b w)

theorem chart_left {A : Family} {L : OpenCombo} (h : Represents A L) :
    chart ho * op ho L = op ho L := by
  obtain ⟨R, a, c, -, -, -, ht⟩ := h
  rw [chart, ← op_mul]
  apply op_eq ho (A := fun n => localTorusExt (A (prime n))) (R := 1 / 2 * c + 1 * R)
    (S := R) _ (fun n => (ht _ (good n)).1.1)
  intro n
  obtain ⟨hl, hn⟩ := ht _ (good n)
  have hh := (localOpenLift_one _).mul hl hn
  rw [Matrix.one_mul] at hh
  exact hh.1

theorem chart_right {A : Family} {L : OpenCombo} (h : Represents A L) :
    op ho L * chart ho = op ho L := by
  obtain ⟨R, a, c, -, -, -, ht⟩ := h
  rw [chart, ← op_mul]
  apply op_eq ho (A := fun n => localTorusExt (A (prime n))) (R := R * 1 + a * (1 / 2))
    (S := R) _ (fun n => (ht _ (good n)).1.1)
  intro n
  have hh := (ht _ (good n)).1.mul (localOpenLift_one _) matOpNormLe_one
  rw [Matrix.mul_one] at hh
  exact hh.1

theorem chart_idem : chart ho * chart ho = chart ho := by
  refine chart_left ho (A := fun _ => 1) ⟨1 / 2, 1, 1, by norm_num, le_rfl, le_rfl, ?_⟩
  exact fun p _ hp => ⟨localOpenLift_one (card_zmod_mod_four p hp), matOpNormLe_one⟩

theorem chart_projection : OrthoProj (chart ho) :=
  ⟨chart_symm ho, fun x => DFunLike.congr_fun (chart_idem ho) x⟩

theorem op_pow (L : OpenCombo) (k : ℕ) :
    op ho (comboPow L k) = chart ho * op ho L ^ k := by
  induction k with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ k ih => rw [comboPow, op_mul, ih, mul_assoc, pow_succ]

theorem model_power {A : Family} {L : OpenCombo} (h : Represents A L) (k : ℕ) :
    modelMoment L k = ⟪chartVac ho, (op ho L ^ k) (chartVac ho)⟫ := by
  have hh : chart ho * op ho L ^ k * chart ho = chart ho * op ho L ^ k := by
    cases k with
    | zero => rw [pow_zero, mul_one, chart_idem]
    | succ k => rw [pow_succ, mul_assoc, mul_assoc, chart_right ho h]
  rw [modelMoment, ← vacuum_trace ho, op_pow, chartVac, map_smul, real_inner_smul_left,
    real_inner_smul_right, chart_symm ho, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hh]
  ring

theorem chartVac_unit : ⟪chartVac ho, chartVac ho⟫ = 1 := by
  have h : Represents (fun _ => 1) dPlusCombo :=
    ⟨1 / 2, 1, 1, by norm_num, le_rfl, le_rfl,
      fun p _ hp => ⟨localOpenLift_one (card_zmod_mod_four p hp), matOpNormLe_one⟩⟩
  simpa only [pow_zero, one_apply_eq_self, modelMoment_zero ho] using (model_power ho h 0).symm

theorem model_gram {A : Family} {L : OpenCombo} (h : Represents A L)
    (hs : SymOp (op ho L)) (i k : ℕ) :
    ⟪(op ho L ^ i) (chartVac ho), (op ho L ^ k) (chartVac ho)⟫ = modelMoment L (i + k) := by
  induction i generalizing k with
  | zero => rw [pow_zero, one_apply_eq_self, zero_add, model_power ho h]
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, hs, ← mul_apply_eq_comp, ← pow_succ', ih,
      Nat.succ_add, Nat.add_succ]

theorem form_of_upper {A : Family} {L : OpenCombo} (h : Represents A L)
    (hs : SymOp (op ho L)) {e : ℝ}
    (hu : ∀ x, ⟪x, op ho L x⟫ ≤ e * ‖x‖ ^ 2) : FormBound L e := by
  intro n
  rw [two_mul, add_assoc, ← model_gram ho h hs, ← model_gram ho h hs, pow_succ',
    mul_apply_eq_comp, real_inner_self_eq_norm_sq]
  exact hu _

/-! ## Sign compression -/

def forcing (b l g t : ℝ) : Op ho := symbolOp ho b (forcingWord l g t)

def signed (b l g t : ℝ) : Op ho := sign ho * forcing ho b l g t * sign ho

theorem shifted (b l g t M : ℝ) :
    op ho (signComboShift b l g t M) = M • chart ho + signed ho b l g t := by
  rw [signComboShift, compressShift, op_append, op_scale, op_mul, op_mul]
  rfl

theorem shift_symm (b l g t M : ℝ) : SymOp (op ho (signComboShift b l g t M)) := by
  apply (viewed (ho := ho) (represents_sign b l g t M)).symm
  intro p _ hp
  exact (Matrix.IsSymm.smul Matrix.transpose_one M).add (isHermitian_iff_isSymm.mp
    (Quartet.signOp_isHermitian (b := b) (lam := l) (gam := g) (eta := t) hp))

theorem contraction {T : Op ho} (h : ‖T‖ ≤ 1) (x : Space ho) : ‖T x‖ ≤ ‖x‖ :=
  (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) h)

theorem chart_le (x : Space ho) : ⟪x, chart ho x⟫ ≤ ‖x‖ ^ 2 := by
  rw [sq]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (contraction ho (chart_norm ho) x) (norm_nonneg x))

def SignEdge (b l g t e : ℝ) : Prop :=
  ∀ x, ⟪x, signed ho b l g t x⟫ ≤ max 0 e * ‖x‖ ^ 2

theorem sign_of_edge {b l g t e : ℝ} (h : SignEdge ho b l g t e) : SignComparison b l g t e := by
  apply signComparison_of_form ho
  refine form_of_upper ho (represents_sign ..) (shift_symm ho b l g t _) fun x => ?_
  rw [shifted, _root_.add_apply, _root_.smul_apply, inner_add_right, real_inner_smul_right,
    add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (chart_le ho x) (signRadius_nonneg ..)) (h x)

theorem sign_of_forcing {b l g t e : ℝ}
    (h : ∀ x, ⟪x, forcing ho b l g t x⟫ ≤ e * ‖x‖ ^ 2) : SignComparison b l g t e := by
  apply sign_of_edge ho
  intro x
  rw [signed, mul_apply_eq_comp, mul_apply_eq_comp, ← sign_symm ho]
  exact (h _).trans (mul_le_mul (le_max_right _ _)
    (pow_le_pow_left₀ (norm_nonneg _) (contraction ho (sign_norm ho) x) _) (sq_nonneg _)
      (le_max_left ..))

/-! ## Continuous tests

Fix a sequence of approximations before taking powers. The limiting operator
is independent of this choice. The estimate is in operator norm, so the
approximation is uniform in the vector tested.
-/

open Row12FromOpenWordBridge Row12AndRows911BulkMomentsPush
open Row12TwoCopyOperatorBridge WeightedInverse Row12IndependentMarkBridge

private theorem approx_dist {b : ℝ} {v w : PolyWord} {c : ℝ}
    (h : ∀ p [Fact p.Prime], p % 4 = 1 →
      matOpNormLe (poly b v p - poly b w p) c) :
    ‖symbolOp ho b v - symbolOp ho b w‖ ≤ c := by
  exact ((symbol_view ho b v).sub (symbol_view ho b w)).bound h

private theorem cauchy_norm {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, ‖u i - u j‖ < ε) :
    CauchySeq u := by
  simpa only [Metric.cauchySeq_iff, dist_eq_norm] using h

private theorem near_norm {E : Type*} [NormedAddCommGroup E] {u : ℕ → E} {x : E}
    (ht : Tendsto u atTop (𝓝 x)) {ε : ℝ} (h : 0 < ε) : ∀ᶠ i in atTop, ‖u i - x‖ < ε := by
  simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp ht ε h

def limitOp (b : ℝ) (w : ℕ → PolyWord) : Op ho := limUnder atTop (fun j => symbolOp ho b (w j))

private theorem approx_limit {b : ℝ} {w : ℕ → PolyWord} {A : Family}
    (h : Approx b w A) :
    Tendsto (fun j => symbolOp ho b (w j)) atTop (𝓝 (limitOp ho b w)) := by
  obtain ⟨R, e, he, hw⟩ := h
  suffices CauchySeq (fun j => symbolOp ho b (w j)) by
    obtain ⟨T, ht⟩ := cauchySeq_tendsto_of_complete this
    unfold limitOp
    rw [ht.limUnder_eq]
    exact ht
  refine cauchy_norm (fun j => symbolOp ho b (w j)) fun ε hε => ?_
  obtain ⟨N, hn⟩ := eventually_atTop.mp (he.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)))
  refine ⟨N, fun i hi j hj => lt_of_le_of_lt (approx_dist ho (c := e i + e j) ?_) ?_⟩
  rotate_left
  · have hi' : e i < ε / 2 := hn i hi
    have hj' : e j < ε / 2 := hn j hj
    linarith
  intro p _ hp
  have hm := matOpNormLe_add (hw i p hp).2 (matOpNormLe_smul (hw j p hp).2 (-1))
  simpa only [abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg,
    sub_sub_sub_cancel_right] using hm

variable {ι : Type} [Fintype ι]

theorem combo_limit (b : ℝ) (w : ι → ℝ × Piece VWeight) :
    Tendsto (fun j => symbolOp ho b (comboWord w j)) atTop
      (𝓝 (limitOp ho b (comboWord w))) :=
  approx_limit ho (approx_combo b w)

theorem const_op (b r : ℝ) : symbolOp ho b (.const r) = r • chart ho :=
  op_scale ho r dPlusCombo

theorem smul_op (b r : ℝ) (v : PolyWord) :
    symbolOp ho b (polyWordSmul r v) = r • symbolOp ho b v := by
  change op ho (comboMul (scaleCombo r dPlusCombo) (compileWord b v)) = _
  rw [op_mul, op_scale, smul_mul_assoc]
  exact congrArg (r • ·) (chart_left ho (represents_poly b v))

theorem add_op (b : ℝ) (v w : PolyWord) :
    symbolOp ho b (.add v w) = symbolOp ho b v + symbolOp ho b w :=
  op_append ho _ _

theorem mul_op (b : ℝ) (v w : PolyWord) :
    symbolOp ho b (.mul v w) = symbolOp ho b v * symbolOp ho b w :=
  op_mul ho _ _

theorem symmetrize_form (b : ℝ) (w : PolyWord) (x : Space ho) :
    ⟪x, symbolOp ho b (symmetrize w) x⟫ = ⟪x, symbolOp ho b w x⟫ := by
  refine (dense ho).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  refine tendsto_nhds_unique (symbol_view ho b (symmetrize w) u u)
    ((symbol_view ho b w u u).congr ?_)
  intro n
  rw [sym_eval (good n), localTorusExt_smul, localTorusExt_add]
  have he (B : ChartMat (FieldAt n)) :
      ((u.val n)ᵀ * localTorusExt B * u.val n).trace =
      ((u.val n)ᵀ * localTorusExt Bᵀ * u.val n).trace := by
    rw [← trace_transpose]
    simp only [localTorusExt, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  simp only [normTrace, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    trace_smul, smul_eq_mul, trace_add]
  rw [← he]
  ring

theorem majorant_form (b M δ : ℝ) (w : PolyWord) (x : Space ho) :
    ⟪x, symbolOp ho b (majorant M δ w) x⟫ =
      (M + δ) * ⟪x, chart ho x⟫ - ⟪x, symbolOp ho b w x⟫ := by
  rw [majorant, polyWordSub, add_op, smul_op, const_op, _root_.add_apply, neg_one_smul,
    _root_.neg_apply, _root_.smul_apply, inner_add_right, real_inner_smul_right,
    inner_neg_right, symmetrize_form, sub_eq_add_neg]

theorem majorant_symm (b M δ : ℝ) (w : PolyWord) :
    SymOp (symbolOp ho b (majorant M δ w)) := by
  apply (symbol_view ho _ _).symm
  intro p _ hp
  have hs : (poly b (symmetrize w) p).IsSymm := by
    rw [sym_eval hp, IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]
  rw [poly, majorant, chartWordMat_polyWordSub]
  simp only [PolyWord.toChartWord, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
  exact (Matrix.IsSymm.smul Matrix.transpose_one (M + δ)).sub hs

theorem compare_form {b : ℝ} {w : ℕ → PolyWord} {T : Op ho} {Q : Space ho → ℝ}
    (ht : Tendsto (fun j => symbolOp ho b (w j)) atTop (𝓝 T))
    (h : ∀ x, Q x ≤ ⟪x, T x⟫) : FormComparison b w Q := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  apply Eventually.frequently
  filter_upwards [near_norm (E := Op ho) (u := fun j => symbolOp ho b (w j)) (x := T) ht
    (by positivity : 0 < ε / 4)]
    with j hj
  let u := majorant M (ε / 4) (w j)
  let S := symbolOp ho b u
  let v (n : ℕ) := (S ^ n) (chartVac ho)
  have hg (i k : ℕ) : ⟪v i, v k⟫ = modelMoment (compileWord b u) (i + k) :=
    model_gram ho (represents_poly b u) (majorant_symm ho b M _ _) i k
  refine ⟨v, hg, fun n => ?_⟩
  change modelMoment (compileWord b u) _ + _ ≤ _
  rw [two_mul, add_assoc, ← hg]
  have hv : v (n + 1) = S (v n) := by
    unfold v
    rw [pow_succ', mul_apply_eq_comp]
  rw [hv, show S = symbolOp ho b (majorant M (ε / 4) (w j)) from rfl, majorant_form]
  have he : ⟪v n, (T - symbolOp ho b (w j)) (v n)⟫ ≤ ε / 4 * ‖v n‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      ((T - symbolOp ho b (w j)).le_opNorm _) (norm_nonneg _)).trans ?_)
    rw [norm_sub_rev]
    nlinarith only [mul_le_mul_of_nonneg_right hj.le (sq_nonneg ‖v n‖)]
  rw [_root_.sub_apply, inner_sub_right] at he
  linarith only [he, h (v n),
    mul_le_mul_of_nonneg_left (chart_le ho (v n)) (by positivity : 0 ≤ M + ε / 4)]

theorem face_limit (b : ℝ) (p : WeightedInverse.Test) :
    Tendsto (fun j => symbolOp ho b (sandwichWord p j)) atTop
      (𝓝 (-limitOp ho b (comboWord (faceTerms p)))) := by
  simp only [sandwichWord, smul_op, neg_one_smul]
  exact (combo_limit ho b (faceTerms p)).neg

theorem face_of_nonpos (b : ℝ) (p : WeightedInverse.Test)
    (h : ∀ x, ⟪x, limitOp ho b (comboWord (faceTerms p)) x⟫ ≤ 0) :
    LowerComparison b (sandwichWord p) := by
  refine lower_of_forms ho ((approx_combo b (faceTerms p)).smul (-1))
    (lowerForms_of_comparison (compare_form ho (Q := fun _ => 0) (face_limit ho b p) ?_)
      fun _ => le_rfl)
  intro x
  rw [_root_.neg_apply, inner_neg_right]
  exact neg_nonneg.mpr (h x)

theorem twoCopies_of_pos (b : ℝ)
    (h : PosOp (limitOp ho b (comboWord chartTerms))) : Row12Comparison :=
  row12Comparison_of_forms ho (b := b) (lowerForms_of_comparison
    (compare_form ho (combo_limit ho b chartTerms) (Q := fun x =>
      ⟪x, limitOp ho b (comboWord chartTerms) x⟫) fun _ => le_rfl) h)

/-! ## The projection for the vertex factor

Keep tails for which a new ordinary insertion is allowed on the left.
The condition uses the linear gap, even if the other end of the tail
would prevent a cyclic reduction.
-/

def path (w : OpenPath) : Op ho := op ho (single w)

def ket (w : OpenPath) := path ho w (vacuum ho)

theorem path_append (u v : OpenPath) : path ho (u ++ v) = path ho u * path ho v := by
  rw [path, path, path, ← op_mul]
  apply congrArg (rep ho)
  apply Subtype.ext
  funext n
  change ev (single _) n = ev (comboMul _ _) n
  rw [ev_single, evalOpenPath_append, ev, evalCombo_comboMul]
  rw [← ev_single, ← ev_single]
  rfl

theorem path_dual (u : OpenPath) (x y : Space ho) :
    ⟪path ho u x, y⟫ = ⟪x, path ho u.adj y⟫ := by
  refine (dense ho).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  refine (dense ho).induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  rw [path, path, op_vec, op_vec]
  refine tendsto_nhds_unique (inner_limit ho _ _) ((inner_limit ho _ _).congr ?_)
  intro n
  simp only [Subalgebra.coe_mul, Pi.mul_apply, elt, ev_single, transpose_mul,
    evalOpenPath_transpose, Matrix.mul_assoc]

theorem path_gram (u v w : OpenPath) :
    ⟪ket ho u, path ho w (ket ho v)⟫ = modelTrace (u.adj ++ w ++ v) := by
  rw [ket, ket, path_dual, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    ← path_append, ← path_append]
  exact vacuum_path ho _

def Tail (u : OpenPath) := AdmissibleFrom (some true) [] u

private theorem insert_between {u v : OpenPath} (hu : Tail u) (hv : Tail v)
    {d : ℕ} (hd : 2 ≤ d) : AdmissibleOpenPath (u.adj ++ [.ordinary d] ++ v) := by
  have hm : AdmissibleOpenPath (.ordinary d :: u) :=
    ⟨⟨_, List.mem_cons_self, rfl⟩, hd, by simp, hu⟩
  have hh := ((admissibleOpenPath_adj_iff _).mpr hm).2
  rw [OpenPath.adj_cons, show (OpenLetter.ordinary d).adj = .ordinary d from rfl] at hh
  refine ⟨⟨.ordinary d, by simp, rfl⟩, (admissibleFrom_append ..).mpr ⟨hh, ?_⟩⟩
  rw [trailingState_append]
  exact hv

def tails : Submodule ℝ (Space ho) :=
  (Submodule.span ℝ (ket ho '' {u | Tail u})).topologicalClosure

instance : CompleteSpace (tails ho) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def away : Op ho := (tails ho).starProjection

def starts : Op ho := 1 - away ho

theorem away_proj : OrthoProj (away ho) :=
  ⟨(tails ho).inner_starProjection_left_eq_right, fun x =>
    (tails ho).starProjection_eq_self_iff.mpr ((tails ho).starProjection_apply_mem x)⟩

theorem starts_proj : OrthoProj (starts ho) := by
  constructor
  · intro x y
    simp only [starts, _root_.sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
      (away_proj ho).symm _ _]
  · intro x
    simp [starts, (away_proj ho).idem]

private theorem on_tails (f : Space ho →ₗ[ℝ] ℝ) (hf : Continuous f)
    (h : ∀ u, Tail u → f (ket ho u) = 0) (x : Space ho) : f (away ho x) = 0 := by
  have hc : tails ho ≤ LinearMap.ker f := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_eq hf continuous_const)
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  exact hc ((tails ho).starProjection_apply_mem x)

def ordinary (d : ℕ) : Op ho := path ho [.ordinary d]

theorem ordinary_compression {d : ℕ} (hd : 2 ≤ d) (x y : Space ho) :
    ⟪away ho x, ordinary ho d (away ho y)⟫ = 0 := by
  rw [real_inner_comm]
  refine on_tails ho (innerₗ (Space ho) (ordinary ho d (away ho y)))
    (continuous_const.inner continuous_id) ?_ x
  intro u hu
  change ⟪ordinary ho d (away ho y), ket ho u⟫ = 0
  rw [real_inner_comm]
  let f := (innerₗ (Space ho) (ket ho u)).comp (ordinary ho d).toLinearMap
  refine on_tails ho f ?_ (fun v hv => ?_) y
  · change Continuous fun z => ⟪ket ho u, ordinary ho d z⟫
    fun_prop
  change ⟪ket ho u, path ho [.ordinary d] (ket ho v)⟫ = 0
  rw [path_gram]
  exact modelTrace_admissible ho (insert_between hu hv hd)

/-! ## The semicircle estimate from the recurrence -/

open Polynomial.Chebyshev

def Uop (k : ℕ) := ordinary ho (k + 1)

def vertex := Uop ho 1

theorem Uop_norm (k : ℕ) : ‖Uop ho k‖ ≤ (k : ℝ) + 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  refine (dense ho).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro y
  unfold Uop ordinary path
  rw [op_vec]
  apply mul_le
  intro n
  change matOpNormLe (ev (single _) n) _
  rw [ev_single]
  simpa [openPathNormBound, openLetterNormBound] using
    matOpNormLe_evalOpenPath_uncond (card_zmod_mod_four _ (good n)) [.ordinary (k + 1)]

theorem vertex_symm : SymOp (vertex ho) := fun x y => path_dual ho [.ordinary 2] x y

theorem Uop_zero : Uop ho 0 = 1 := by
  change rep ho (elt (single [.ordinary 1])) = _
  rw [← map_one (rep ho)]
  apply congrArg (rep ho)
  apply Subtype.ext
  funext n
  change ev (single _) n = (1 : Mat n)
  rw [ev_single]
  simp [evalOpenPath, evalOpenLetter, ordinaryOp, Matrix.diagonal_one]

theorem Uop_rec (k : ℕ) :
    vertex ho * Uop ho (k + 1) = Uop ho (k + 2) + Uop ho k := by
  unfold vertex Uop ordinary path op
  rw [← map_mul, ← map_add]
  apply congrArg (rep ho)
  apply Subtype.ext
  funext n
  simp only [Subalgebra.coe_mul, Pi.mul_apply, Subalgebra.coe_add, Pi.add_apply, elt,
    ev_single, evalOpenPath, evalOpenLetter, Matrix.mul_one, ordinaryOp,
    Matrix.diagonal_mul_diagonal, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat, U_add_two]
  funext z
  simp [U_one]

def pencil (t : ℝ) : Op ho := (1 + t ^ 2) • 1 - t • vertex ho

theorem pencil_coercive (t : ℝ) : OpCoercive (pencil ho t) ((|t| - 1) ^ 2) := by
  intro x
  have hv : ‖vertex ho‖ ≤ 2 := by
    unfold vertex
    exact (Uop_norm ho 1).trans (by norm_num)
  have hh := (real_inner_le_norm x ((t • vertex ho) x)).trans
    (mul_le_mul_of_nonneg_left ((t • vertex ho).le_opNorm x) (norm_nonneg _))
  rw [norm_smul, Real.norm_eq_abs] at hh
  have ht := mul_le_mul_of_nonneg_left hv (abs_nonneg t)
  rw [pencil, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  nlinarith only [hh, mul_le_mul_of_nonneg_right ht (sq_nonneg ‖x‖),
    congrArg (fun r => r * ‖x‖ ^ 2) (sq_abs t)]

theorem pencil_pos (t : ℝ) : PosOp (pencil ho t) :=
  (pencil_coercive ho t).posOp (sq_nonneg _)

def trial (t : ℝ) (k : ℕ) := ∑ i ∈ Finset.range (k + 1), t ^ i • Uop ho i

theorem pencil_trial (t : ℝ) (k : ℕ) :
    pencil ho t * trial ho t k =
      1 + t ^ (k + 2) • Uop ho k - t ^ (k + 1) • Uop ho (k + 1) := by
  induction k with
  | zero =>
    simp [trial, Uop_zero, pencil, add_smul, vertex]
  | succ k ih =>
    rw [trial, Finset.sum_range_succ, mul_add]
    change pencil ho t * trial ho t k + _ = _
    rw [ih, mul_smul_comm, pencil, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, Uop_rec,
      pow_succ t (k + 2), pow_succ t (k + 1)]
    module

theorem trial_form (t : ℝ) (k : ℕ) (x y : Space ho) :
    ⟪away ho x, trial ho t k (away ho y)⟫ = ⟪away ho x, away ho y⟫ := by
  induction k with
  | zero => simp [trial, Uop_zero]
  | succ k ih =>
    rw [trial, Finset.sum_range_succ, _root_.add_apply, inner_add_right,
      _root_.smul_apply, real_inner_smul_right]
    rw [show ⟪away ho x, Uop ho (k + 1) (away ho y)⟫ = 0 from
      ordinary_compression ho (by omega : 2 ≤ k + 1 + 1) x y, mul_zero, add_zero]
    exact ih

theorem pencil_symm (t : ℝ) : SymOp (pencil ho t) := by
  intro x y
  simp only [pencil, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, vertex_symm ho x y]

private theorem small_term {t : ℝ} (ht : |t| < 1) (x : Space ho) :
    Tendsto (fun k : ℕ => t ^ k • Uop ho k x) atTop (𝓝 0) := by
  have hl := ((tendsto_self_mul_const_pow_of_lt_one (abs_nonneg t) ht).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg t) ht)).mul_const ‖x‖
  rw [zero_add, zero_mul] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hl
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  exact (mul_le_mul_of_nonneg_left ((Uop ho k).le_opNorm x) (by positivity)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Uop_norm ho k)
      (norm_nonneg x)) (by positivity)).trans_eq (by ring))

private theorem trial_limit {t : ℝ} (ht : |t| < 1) (x : Space ho) :
    Tendsto (fun k => pencil ho t (trial ho t k x)) atTop (𝓝 x) := by
  have h := small_term ho ht x
  have he := (tendsto_const_nhds (x := x) |>.add (h.const_smul (t ^ 2))).sub
    (h.comp (tendsto_add_atTop_nat 1))
  rw [smul_zero, add_zero, sub_zero] at he
  refine he.congr fun k => ?_
  simp only [Function.comp_apply, ← mul_apply_eq_comp, pencil_trial, _root_.sub_apply,
    _root_.add_apply, _root_.smul_apply, one_apply_eq_self, smul_smul, pow_add t k 2,
    mul_comm (t ^ 2)]

private theorem pencil_projection {t : ℝ} (ht : |t| < 1) (x : Space ho) :
    ⟪x, away ho x⟫ ≤ ⟪x, pencil ho t x⟫ := by
  have hu := (pencil_coercive ho t).isUnit
    (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne))
  let y := Ring.inverse (pencil ho t) (away ho x)
  have hy : pencil ho t y = away ho x := op_inverse_apply hu _
  have he : ⟪y, away ho x⟫ = ⟪x, away ho x⟫ := by
    have h := (tendsto_const_nhds (x := y)).inner (𝕜 := ℝ) (trial_limit ho ht (away ho x))
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun k => ?_)
    rw [← pencil_symm ho, hy, trial_form, (away_proj ho).symm, (away_proj ho).idem]
  have hp := pencil_pos ho t (x - y)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← pencil_symm ho t y,
    hy, real_inner_comm x (away ho x), he] at hp
  linarith only [hp]

theorem vertex_projection (t : ℝ) (x : Space ho) :
    ⟪x, away ho x⟫ ≤ (1 + t ^ 2) * ⟪x, x⟫ - t * ⟪x, vertex ho x⟫ := by
  have h (r : ℝ) (hr : |r| < 1) :
      ⟪x, away ho x⟫ ≤ (1 + r ^ 2) * ⟪x, x⟫ - r * ⟪x, vertex ho x⟫ := by
    simpa only [pencil, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
      inner_sub_right, real_inner_smul_right] using pencil_projection ho hr x
  have hd := dense_univ.sdiff_finite (Set.finite_singleton (-1 : ℝ) |>.insert 1)
  refine hd.induction (P := fun r => ⟪x, away ho x⟫ ≤
    (1 + r ^ 2) * ⟪x, x⟫ - r * ⟪x, vertex ho x⟫) ?_ (isClosed_le
      continuous_const (by fun_prop)) t
  intro r hr
  have hne : |r| ≠ 1 := by
    intro he
    apply hr.2
    rcases le_total 0 r with h | h
    · exact Or.inl ((abs_of_nonneg h).symm.trans he)
    · exact Or.inr (show r = -1 by rw [abs_of_nonpos h] at he; linarith)
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact h r hl
  have hr0 := abs_pos.mp (zero_lt_one.trans hl)
  have hp : 0 ≤ ⟪x, away ho x⟫ := by
    have hh := real_inner_self_nonneg (x := away ho x)
    rwa [(away_proj ho).symm, (away_proj ho).idem] at hh
  have ha := h r⁻¹ (by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hl)
  refine (le_mul_of_one_le_left hp (by nlinarith [sq_abs r] : 1 ≤ r ^ 2)).trans
    ((mul_le_mul_of_nonneg_left ha (sq_nonneg r)).trans_eq ?_)
  field_simp
  ring

/-! ## A test involving only the pair operators and the first projection -/

def X : Op ho := op ho localXCombo

def B (b : ℝ) : Op ho := op ho (mark b)

def D (g t : ℝ) : Op ho := (g / 2) • chart ho + t • X ho

theorem X_symm : SymOp (X ho) := by
  apply (symbol_view ho 0 .edge).symm
  intro p _ hp
  simpa [poly, PolyWord.toChartWord] using Spectral.localX_isSymm (card_zmod_mod_four p hp)

theorem D_symm (g t : ℝ) : SymOp (D ho g t) := by
  intro x y
  simp only [D, _root_.add_apply, _root_.smul_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, chart_symm ho x y, X_symm ho x y]

theorem sign_corner : chart ho * sign ho = sign ho := by
  refine chart_left ho (A := fun p => signProj (ZMod p)) ⟨1, 1, 1, zero_le_one, le_rfl,
    le_rfl, ?_⟩
  exact fun p _ hp => ⟨localOpenLift_signProj (card_zmod_mod_four _ hp),
    matOpNormLe_signProj (card_zmod_mod_four _ hp)⟩

theorem D_corner (g t : ℝ) : chart ho * D ho g t = D ho g t := by
  have hx : chart ho * X ho = X ho := chart_left ho (represents_poly 0 .edge)
  rw [D, mul_add, mul_smul_comm, mul_smul_comm, chart_idem, hx]

theorem forcing_eq (b l g t : ℝ) :
    forcing ho b l g t = B ho b + l • X ho +
      (chart ho * vertex ho * chart ho * D ho g t +
        D ho g t * (chart ho * vertex ho * chart ho)) := by
  have hv : symbolOp ho b vWord = chart ho * vertex ho * chart ho := by
    change op ho (comboMul (comboMul dPlusCombo (ordCombo 2)) dPlusCombo) = _
    rw [op_mul, op_mul]
    rfl
  have hd : symbolOp ho b (dWord g t) = D ho g t := by
    rw [dWord, add_op, const_op, ← show polyWordSmul t .edge = .mul (.const t) .edge from rfl,
      smul_op]
    rfl
  have ha : symbolOp ho b (aWord l) = B ho b + l • X ho := by
    rw [aWord, add_op, ← show polyWordSmul l .edge = .mul (.const l) .edge from rfl, smul_op]
    rfl
  rw [forcing, forcingWord, bilinWord, add_op, ha, add_op, mul_op, mul_op, hd, hv]

private theorem cross (g t : ℝ) (x : Space ho) (hx : chart ho x = x) :
    let v := sourceCol (D ho g t) x
    ⟪v, matrixLift swapPair (diagAct (vertex ho) v)⟫ =
      ⟪x, (chart ho * vertex ho * chart ho * D ho g t +
        D ho g t * (chart ho * vertex ho * chart ho)) x⟫ := by
  intro v
  have hd : chart ho (D ho g t x) = D ho g t x := DFunLike.congr_fun (D_corner ho g t) x
  simp only [_root_.add_apply, inner_add_right, mul_apply_eq_comp]
  rw [← D_symm ho g t x]
  simp only [← chart_symm ho _ _, hx, hd]
  simp [v, PiLp.inner_apply, matrixLift, diagAct, sourceCol, swapPair, Fin.sum_univ_two]

abbrev PairMat := Matrix (Fin 2) (Fin 2) ℝ

/-- A Schur complement on the two sources. Neither the vertex multiplication
operator nor the sign projection occurs in the precision. -/
def PairTest (b l g t e : ℝ) : Prop :=
  ∃ M : PairMat, M.PosDef ∧ ∀ x, chart ho x = x →
    let v := sourceCol (D ho g t) x
    ⟪x, (B ho b + l • X ho) x⟫ + ⟪v, matrixLift (swapPair * M * swapPair) v⟫ +
      ⟪v, matrixLift M⁻¹ (diagAct (starts ho) v)⟫ ≤ e * ‖x‖ ^ 2

theorem sign_of_pair {b l g t e : ℝ} (h : PairTest ho b l g t e) :
    SignComparison b l g t e := by
  obtain ⟨M, hm, h⟩ := h
  have hj : swapPair.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  apply sign_of_edge ho
  intro y
  let x := sign ho y
  have hx : chart ho x = x := DFunLike.congr_fun (sign_corner ho) y
  let v := sourceCol (D ho g t) x
  have hv := matrix_projection_bound hm hj (vertex_projection ho) v
  have hs : matrixLift M⁻¹ (diagAct (starts ho) v) =
      matrixLift M⁻¹ v - matrixLift M⁻¹ (diagAct (away ho) v) := by
    ext
    simp [starts, matrixLift, diagAct, smul_sub, Finset.sum_sub_distrib]
  have hi : ⟪x, (B ho b + l • X ho) x⟫ + ⟪v, matrixLift (swapPair * M * swapPair) v⟫ +
      ⟪v, matrixLift M⁻¹ (diagAct (starts ho) v)⟫ ≤ e * ‖x‖ ^ 2 := h x hx
  rw [hs, inner_sub_right] at hi
  rw [inner_sub_right] at hv
  rw [signed, mul_apply_eq_comp, mul_apply_eq_comp, ← sign_symm ho]
  refine le_trans (b := e * ‖x‖ ^ 2) ?_ (mul_le_mul (le_max_right _ _)
    (pow_le_pow_left₀ (norm_nonneg _) (contraction ho (sign_norm ho) y) _) (sq_nonneg _)
      (le_max_left ..))
  change ⟪x, forcing ho b l g t x⟫ ≤ _
  rw [forcing_eq, _root_.add_apply, inner_add_right, ← cross ho g t x hx]
  change ⟪x, (B ho b + l • X ho) x⟫ + ⟪v, matrixLift swapPair (diagAct (vertex ho) v)⟫ ≤ _
  linarith only [hi, hv]

/-! ## Continuous functional calculus on the full torus -/

open Realization MeasureTheory

def coordinate (n : ℕ) (i : (FieldAt n)ˣ) : Set.Icc (-2 : ℝ) 2 :=
  ⟨torusVertexV (FieldAt n) i,
    abs_le.mp (AppendixAL2.abs_torusVertexV_le_two (card_zmod_mod_four _ (good n)) i)⟩

def DiagonalWord (f : VertexAlgebra) (x : words) : Prop :=
  ∀ n, x.val n = Matrix.diagonal fun i => f (coordinate n i)

theorem rep_bound {x : words} {c : ℝ} (h : ∀ n, matOpNormLe (x.val n) c) :
    ‖rep ho x‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (h 0).1
  intro y
  refine (dense ho).induction_on y (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro z
  change ‖act ho x (vec ho z)‖ ≤ _
  rw [act_vec]
  exact mul_le ho _ z h

theorem diag_dist {f g : VertexAlgebra} {x y : words}
    (a : DiagonalWord f x) (b : DiagonalWord g y) :
    ‖rep ho x - rep ho y‖ ≤ ‖f - g‖ := by
  rw [← map_sub]
  apply rep_bound
  intro n
  simp only [Subalgebra.coe_sub, Pi.sub_apply, a n, b n, Matrix.diagonal_sub]
  exact matOpNormLe_diagonal (norm_nonneg _) fun i =>
    ContinuousMap.norm_coe_le_norm (f - g) (coordinate n i)

def vfun (w : VWeight) := vertexFn w.fn w.cont

def chebFun (l : List (ℝ × ℕ)) : VertexAlgebra :=
  vertexFn (evalChebList l) (by
    induction l with
    | nil => exact continuousOn_const
    | cons a l ih =>
      change ContinuousOn (fun t => a.1 * (U ℝ ↑(a.2 - 1)).eval (t / 2) +
        evalChebList l t) _
      exact ContinuousOn.add (by fun_prop) ih)

def chebElt (l : List (ℝ × ℕ)) : words :=
  (l.map fun a => a.1 • elt (ordCombo a.2)).sum

theorem cheb_diag (l : List (ℝ × ℕ)) : DiagonalWord (chebFun l) (chebElt l) := by
  intro n
  induction l with
  | nil =>
    simp only [chebElt, List.map_nil, List.sum_nil, Subalgebra.coe_zero, Pi.zero_apply]
    exact Matrix.diagonal_zero.symm
  | cons a l ih =>
    rw [chebElt, List.map_cons, List.sum_cons]
    change (a.1 • ev (ordCombo a.2) n) + (chebElt l).val n = _
    rw [ih, ev, evalCombo_ordCombo, ordinaryOp, ← diagonal_smul, diagonal_add]
    rfl

def coeffs (w : VWeight) (j : ℕ) : List (ℝ × ℕ) :=
  let p := (exists_polynomial_near_of_continuousOn (-2) 2 w.fn w.cont
    (1 / ((j : ℝ) + 1)) (by positivity)).choose
  (exists_chebList_eq_poly p).choose

theorem approx_fun (w : VWeight) :
    Tendsto (fun j => chebFun (coeffs w j)) atTop (𝓝 (vfun w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro j
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  let a := exists_polynomial_near_of_continuousOn (-2) 2 w.fn w.cont
    (1 / ((j : ℝ) + 1)) (by positivity)
  rw [Real.norm_eq_abs]
  change |evalChebList (exists_chebList_eq_poly a.choose).choose t - w.fn t| ≤ _
  rw [(exists_chebList_eq_poly a.choose).choose_spec.2]
  exact (a.choose_spec t t.property).le

def graph (f : VertexAlgebra) (T : Op ho) : Prop :=
  ∃ (g : ℕ → VertexAlgebra) (x : ℕ → ↥words), (∀ j, DiagonalWord (g j) (x j)) ∧
    Tendsto g atTop (𝓝 f) ∧ Tendsto (fun j => rep ho (x j)) atTop (𝓝 T)

private theorem norm_diff {E : Type*} [NormedAddCommGroup E] {u v : ℕ → E} {x y : E}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun i => ‖u i - v i‖) atTop (𝓝 ‖x - y‖) := (hu.sub hv).norm

private theorem graph_unique {f : VertexAlgebra} {T U : Op ho}
    (a : graph ho f T) (b : graph ho f U) : T = U := by
  obtain ⟨g, x, hx, hg, ht⟩ := a
  obtain ⟨k, y, hy, hk, hu⟩ := b
  have h := le_of_tendsto_of_tendsto' (norm_diff (E := Op ho) (u := fun j => rep ho (x j))
    (v := fun j => rep ho (y j)) (x := T) (y := U) ht hu) (hg.sub hk).norm
    fun i => diag_dist ho (hx i) (hy i)
  have hh : ‖T - U‖ ≤ 0 := by simpa using h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

private theorem diag_seq {g : ℕ → VertexAlgebra} {f : VertexAlgebra}
    (hg : Tendsto g atTop (𝓝 f)) (x : ℕ → ↥words) (hx : ∀ i, DiagonalWord (g i) (x i)) :
    ∃ T, Tendsto (fun j => rep ho (x j)) atTop (𝓝 T) := by
  apply cauchySeq_tendsto_of_complete
  refine cauchy_norm (fun j => rep ho (x j)) fun ε hε => ?_
  obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq ε hε
  refine ⟨N, fun i hi j hj => (diag_dist ho (hx i) (hx j)).trans_lt ?_⟩
  simpa only [dist_eq_norm] using hn i hi j hj

def extend (f : VertexAlgebra) : VWeight := ⟨fun t => f (clip t),
  (f.continuous.comp clip_cont).continuousOn⟩

theorem extend_eq (f : VertexAlgebra) : vfun (extend f) = f := by
  ext t
  change f (clip t) = f t
  rw [clip_eq t.property]

theorem has_graph (f : VertexAlgebra) : ∃ T, graph ho f T := by
  have h := approx_fun (extend f)
  rw [extend_eq] at h
  obtain ⟨T, ht⟩ := diag_seq ho h _ fun i => cheb_diag _
  exact ⟨T, _, _, fun i => cheb_diag _, h, ht⟩

def functional (f : VertexAlgebra) : Op ho := (has_graph ho f).choose

private theorem spec (f : VertexAlgebra) : graph ho f (functional ho f) :=
  (has_graph ho f).choose_spec

theorem functional_diag {f : VertexAlgebra} {x : words} (hx : DiagonalWord f x) :
    functional ho f = rep ho x :=
  graph_unique ho (spec ho f)
    ⟨fun _ => f, fun _ => x, fun _ => hx, tendsto_const_nhds, tendsto_const_nhds⟩

local instance space_ne : Nontrivial (Space ho) := by
  refine ⟨chartVac ho, 0, fun h => ?_⟩
  have hh := chartVac_unit ho
  simp [h] at hh

private theorem mul_limit {E : Type*} [NormedRing E] {u v : ℕ → E} {x y : E}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun i => u i * v i) atTop (𝓝 (x * y)) := hu.mul hv

def V : VertexAlgebra →ₐ[ℝ] Op ho where
  toFun := functional ho
  map_one' := by
    rw [← map_one (rep ho)]
    exact functional_diag ho fun n => Matrix.diagonal_one.symm
  map_zero' := by
    rw [← map_zero (rep ho)]
    exact functional_diag ho fun n => Matrix.diagonal_zero.symm
  map_add' f g := by
    obtain ⟨a, x, hx, ha, ht⟩ := spec ho f
    obtain ⟨b, y, hy, hb, hu⟩ := spec ho g
    refine graph_unique ho (spec ho _) ⟨_, fun j => x j + y j, ?_, ha.add hb, ?_⟩
    · intro j n
      simp only [Subalgebra.coe_add, Pi.add_apply, hx j n, hy j n, _root_.add_apply,
        Matrix.diagonal_add]
    · simpa only [map_add] using ht.add hu
  map_mul' f g := by
    obtain ⟨a, x, hx, ha, ht⟩ := spec ho f
    obtain ⟨b, y, hy, hb, hu⟩ := spec ho g
    refine graph_unique ho (spec ho _) ⟨_, fun j => x j * y j, ?_, ha.mul hb, ?_⟩
    · intro j n
      simp only [Subalgebra.coe_mul, Pi.mul_apply, hx j n, hy j n, _root_.mul_apply,
        Matrix.diagonal_mul_diagonal]
    · simp only [map_mul]
      exact mul_limit (E := Op ho) ht hu
  commutes' r := by
    rw [← (rep ho).commutes]
    apply functional_diag
    intro n
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change r • (1 : Mat n) = Matrix.diagonal fun _ => r * 1
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    rfl

theorem V_limit (w : VWeight) :
    Tendsto (fun j => rep ho (chebElt (coeffs w j))) atTop (𝓝 (V ho (vfun w))) := by
  obtain ⟨T, ht⟩ := diag_seq ho (approx_fun w) _ fun j => cheb_diag _
  have h : V ho (vfun w) = T :=
    graph_unique ho (spec ho _) ⟨_, _, fun _ => cheb_diag _, approx_fun w, ht⟩
  rw [h]
  exact ht

theorem V_symm (f : VertexAlgebra) : SymOp (V ho f) := by
  obtain ⟨g, x, hx, _, ht⟩ := spec ho f
  intro v w
  refine (isClosed_eq (f := fun A : Op ho => ⟪A v, w⟫) (g := fun A => ⟪v, A w⟫)
    (by fun_prop) (by fun_prop)).mem_of_tendsto ht (Eventually.of_forall fun i => ?_)
  change ⟪act ho (x i) v, w⟫ = ⟪v, act ho (x i) w⟫
  refine (dense ho).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  refine (dense ho).induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  rw [act_vec, act_vec]
  refine tendsto_nhds_unique (inner_limit ho _ _) ((inner_limit ho _ _).congr ?_)
  intro n
  simp only [Subalgebra.coe_mul, Pi.mul_apply, hx i n, transpose_mul,
    diagonal_transpose, Matrix.mul_assoc]

theorem V_pos (f : VertexAlgebra) (hf : ∀ z, 0 ≤ f z) : PosOp (V ho f) := by
  let r : VertexAlgebra := ⟨fun z => Real.sqrt (f z), f.continuous.sqrt⟩
  have hr : f = r * r := by
    ext z
    exact (Real.mul_self_sqrt (hf z)).symm
  intro x
  rw [hr, map_mul, mul_apply_eq_comp, ← V_symm]
  exact real_inner_self_nonneg

def meanV (f : VertexAlgebra) := ∫ t, f (clip t) ∂semicircle

theorem meanV_limit {f : VertexAlgebra} {g : ℕ → VertexAlgebra}
    (hg : Tendsto g atTop (𝓝 f)) : Tendsto (fun i => meanV (g i)) atTop (𝓝 (meanV f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hg ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hg
  have hi (a : VertexAlgebra) : Integrable (fun t => a (clip t)) semicircle :=
    compact_integrable semicircle (fun t => t) continuous_id a.continuous
  rw [meanV, meanV, ← integral_sub (hi _) (hi _)]
  simpa using norm_integral_le_of_norm_le_const (μ := semicircle)
    (f := fun t => g j (clip t) - f (clip t)) (C := ‖g j - f‖)
    (ae_of_all _ fun t => ContinuousMap.norm_coe_le_norm (g j - f) (clip t))

private theorem mean_cons (a : ℝ × ℕ) (l : List (ℝ × ℕ)) :
    meanV (chebFun (a :: l)) =
      a.1 * (if a.2 - 1 = 0 then 1 else 0) + meanV (chebFun l) := by
  let u (t : ℝ) := (U ℝ ↑(a.2 - 1)).eval (t / 2)
  have hu : Continuous u := by unfold u; fun_prop
  have hi := compact_integrable semicircle (fun t => t) continuous_id
    (f := fun z => u z) (hu.comp continuous_subtypeVal)
  have he : (∫ t, u (clip t) ∂semicircle) = if a.2 - 1 = 0 then 1 else 0 := by
    have hh : (∫ t, u (clip t) ∂semicircle) = ∫ t, u t ∂semicircle := by
      apply integral_congr_ae
      filter_upwards [semicircle_interval] with t ht
      rw [clip_eq ht]
    rw [hh, semicircle_integral]
    exact Paley.Mellin.integral_semicircle_chebyshev_U _
  change (∫ t, a.1 * u (clip t) + chebFun l (clip t) ∂semicircle) = _
  rw [integral_add (hi.const_mul _)
    (compact_integrable semicircle (fun t => t) continuous_id (chebFun l).continuous),
    integral_const_mul, he]
  rfl

theorem cheb_compression (l : List (ℝ × ℕ)) (x y : Space ho) :
    ⟪away ho x, rep ho (chebElt l) (away ho y)⟫ =
      meanV (chebFun l) * ⟪away ho x, away ho y⟫ := by
  induction l with
  | nil =>
    have h : meanV (chebFun []) = 0 := integral_zero _ _
    simp [h, chebElt]
  | cons a l ih =>
    have hh : ⟪away ho x, ordinary ho a.2 (away ho y)⟫ =
        (if a.2 - 1 = 0 then 1 else 0) * ⟪away ho x, away ho y⟫ := by
      split
      · have he : ordinary ho a.2 = Uop ho 0 := by
          have ha : a.2 = 0 ∨ a.2 = 1 := by omega
          rcases ha with h|h <;> rw [h]
          · change rep ho (elt (ordCombo 0)) = rep ho (elt (ordCombo 1))
            apply congrArg (rep ho)
            apply Subtype.ext
            funext n
            change ev (ordCombo 0) n = ev (ordCombo 1) n
            rw [ev, ev, evalCombo_ordCombo, evalCombo_ordCombo]
            rfl
          · rfl
        rw [he, Uop_zero, one_mul]
        rfl
      · rw [zero_mul]
        exact ordinary_compression ho (by omega) _ _
    rw [show chebElt (a :: l) = a.1 • elt (ordCombo a.2) + chebElt l from rfl,
      map_add, map_smul, _root_.add_apply, _root_.smul_apply, inner_add_right,
      real_inner_smul_right, ih, mean_cons]
    change a.1 * ⟪away ho x, ordinary ho a.2 (away ho y)⟫ + _ = _
    rw [hh, add_mul, mul_assoc]

theorem V_compression (f : VertexAlgebra) (x y : Space ho) :
    ⟪away ho x, V ho f (away ho y)⟫ = meanV f * ⟪away ho x, away ho y⟫ := by
  have h := V_limit ho (extend f)
  have g := meanV_limit (approx_fun (extend f))
  rw [extend_eq] at h g
  have hc : Continuous fun T : Op ho => ⟪away ho x, T (away ho y)⟫ := by fun_prop
  refine tendsto_nhds_unique (hc.continuousAt.tendsto.comp h)
    ((g.mul_const _).congr fun j => (cheb_compression ho _ x y).symm)

open scoped Matrix.Norms.Elementwise in
theorem vertexCompression : VertexCompression (V ho) (away ho) Set.univ semicircleTrace := by
  refine ⟨V_symm ho, fun f hf => V_pos ho f fun z => hf z (Set.mem_univ _),
    fun f g he => congrArg (V ho) (ContinuousMap.ext fun z => he (Set.mem_univ z)), ?_⟩
  intro N L h v w
  have he : semicircleTrace L = ∫ t, vertexMatrixAt N (clip t) ∂semicircle := by
    rw [semicircleTrace, ← semicircle_integral]
    apply integral_congr_ae
    filter_upwards [semicircle_interval] with t ht
    rw [h _ (Set.mem_univ _), clip_eq ht]
  rw [he]
  simp only [PiLp.inner_apply, vertexAction, matrixLift,
    inner_sum, real_inner_smul_right, matrix_entry]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    V_compression ho (N i j) (v i) (v j)

/-! ## Exact evaluation of continuous face words -/

theorem cheb_op (b : ℝ) (l : List (ℝ × ℕ)) :
    symbolOp ho b (chebComboWord l) = chart ho * rep ho (chebElt l) * chart ho := by
  induction l with
  | nil => simp [chebComboWord, const_op, chebElt]
  | cons a l ih =>
    have he : symbolOp ho b (.cheb a.2) = chart ho * ordinary ho a.2 * chart ho := by
      change op ho (comboMul (comboMul dPlusCombo (ordCombo a.2)) dPlusCombo) = _
      rw [op_mul, op_mul]
      rfl
    rw [chebComboWord, add_op, ← show polyWordSmul a.1 (.cheb a.2) =
      .mul (.const a.1) (.cheb a.2) from rfl, smul_op, he, ih,
      show chebElt (a :: l) = a.1 • elt (ordCombo a.2) + chebElt l from rfl, map_add,
      map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rfl

theorem vertex_limit (b : ℝ) (a : VWeight) :
    Tendsto (fun j => symbolOp ho b (Rows7To12FromOpenWordCascadePush.vertexWord a j))
      atTop (𝓝 (chart ho * V ho (vfun a) * chart ho)) := by
  change Tendsto (fun j => symbolOp ho b (chebComboWord (coeffs a j))) _ _
  simp only [cheb_op]
  exact mul_limit (E := Op ho) (mul_limit (E := Op ho) tendsto_const_nhds (V_limit ho a))
    tendsto_const_nhds

def action (b : ℝ) : Piece VWeight → Op ho
  | .diag a => V ho (vfun a)
  | .edge a c => V ho (vfun a) * X ho * V ho (vfun c)
  | .mark a c => V ho (vfun a) * B ho b * V ho (vfun c)
  | .two a t c => V ho (vfun a) * X ho * V ho (vfun t) * X ho * V ho (vfun c)

private theorem op_product {u v : ℕ → Op ho} {A C : Op ho}
    (hu : Tendsto u atTop (𝓝 A)) (hv : Tendsto v atTop (𝓝 C)) :
    Tendsto (fun j => u j * v j) atTop (𝓝 (A * C)) := mul_limit (E := Op ho) hu hv

theorem piece_limit (b : ℝ) (p : Piece VWeight) :
    Tendsto (fun j => symbolOp ho b (pieceWord j p)) atTop
      (𝓝 (chart ho * action ho b p * chart ho)) := by
  have hx : chart ho * X ho = X ho := chart_left ho (represents_poly 0 .edge)
  have hy : X ho * chart ho = X ho := chart_right ho (represents_poly 0 .edge)
  have ha : chart ho * B ho b = B ho b := chart_left ho (represents_poly b .marked₀)
  have hb : B ho b * chart ho = B ho b := chart_right ho (represents_poly b .marked₀)
  have he : Tendsto (fun _ : ℕ => symbolOp ho b .edge) atTop (𝓝 (X ho)) :=
    tendsto_const_nhds
  have hm : Tendsto (fun _ : ℕ => symbolOp ho b .marked₀) atTop (𝓝 (B ho b)) :=
    tendsto_const_nhds
  have hc (A C : Op ho) (h : A * chart ho = A) : A * (chart ho * C) = A * C := by
    rw [← mul_assoc, h]
  have hd (A C : Op ho) (h : chart ho * A = A) : chart ho * (A * C) = A * C := by
    rw [← mul_assoc, h]
  cases p with
  | diag a => exact vertex_limit ho b a
  | edge a c =>
    have h := op_product ho (op_product ho (vertex_limit ho b a) he) (vertex_limit ho b c)
    simpa only [pieceWord, action, mul_op, mul_assoc, hc _ _ hy, hd _ _ hx] using h
  | mark a c =>
    have h := op_product ho (op_product ho (vertex_limit ho b a) hm) (vertex_limit ho b c)
    simpa only [pieceWord, action, mul_op, mul_assoc, hc _ _ hb, hd _ _ ha] using h
  | two a t c =>
    have h := op_product ho (op_product ho (op_product ho
      (op_product ho (vertex_limit ho b a) he) (vertex_limit ho b t)) he) (vertex_limit ho b c)
    simpa only [pieceWord, action, mul_op, mul_assoc, hc _ _ hy, hd _ _ hx] using h

theorem combo_eq (b : ℝ) (w : ι → ℝ × Piece VWeight) :
    limitOp ho b (comboWord w) = chart ho * (∑ i, (w i).1 • action ho b (w i).2) * chart ho := by
  have h (l : List ι) :
      Tendsto (fun j => symbolOp ho b (polyWordSum
        (l.map fun i => polyWordSmul (w i).1 (pieceWord j (w i).2)))) atTop
        (𝓝 (chart ho * (l.map fun i => (w i).1 • action ho b (w i).2).sum * chart ho)) := by
    induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil, polyWordSum, const_op, zero_smul, mul_zero, zero_mul]
      exact tendsto_const_nhds
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, polyWordSum, add_op, smul_op, mul_add, add_mul,
        mul_smul_comm, smul_mul_assoc]
      exact ((piece_limit ho b (w a).2).const_smul (w a).1).add ih
  apply tendsto_nhds_unique (combo_limit ho b w)
  simpa only [comboWord, Finset.sum_map_toList] using h Finset.univ.toList

theorem face_eq (b : ℝ) (p : WeightedInverse.Test) :
    limitOp ho b (comboWord (faceTerms p)) =
      chart ho * p.face.sandwich (V ho) (X ho) (B ho b) p.z p.lam p.g * chart ho := by
  let Y := X ho * X ho - (1 / 4 : ℝ) • (1 : Op ho)
  have he : X ho * X ho = (1 / 4 : ℝ) • (1 : Op ho) + Y := (add_sub_cancel ..).symm
  have hm (a c : VWeight) : vfun (a * c) = vfun a * vfun c := rfl
  have hu : vfun 1 = 1 := rfl
  rw [combo_eq, FaceTest.reduce _ _ _ _ _ _ _ _ he]
  congr 2
  simp [faceTerms, Fin.sum_univ_succ, action, hm, hu, Y, mul_sub, sub_mul, mul_assoc,
    smul_sub, smul_smul, div_eq_mul_inv]
  simp only [vfun]
  abel

/-- Only the part of the precision on vectors starting in the vertex factor
needs to be compared with the tree. -/
def FaceTestBound (b : ℝ) (p : WeightedInverse.Test) : Prop :=
  ∀ x : Space ho, let v := sourceCol (X ho) x
    ⟪v, matrixLift p.M⁻¹ (diagAct (starts ho) v)⟫ ≤ ⟪x, facePrecision p (X ho) (B ho b) x⟫

theorem face_of_pair (b : ℝ) (p : WeightedInverse.Test)
    (hm : p.M.PosDef) (hd : 0 < p.D)
    (hq : ∀ t : Set.Icc (-2 : ℝ) 2, (p.Q t).PosDef)
    (ht : (p.M - semicircleTrace (fun z => (p.Q z)⁻¹)).PosDef)
    (h : FaceTestBound ho b p) : LowerComparison b (sandwichWord p) := by
  have hz := vertexCompression ho
  obtain ⟨N, hn, hi⟩ := vertex_inverse hz isClosed_univ (N := facePencil p) (fun z _ => by
    rw [facePencil_at]
    exact hq z)
  have hout (v : Column 2 (Space ho)) : let w := diagAct (away ho) v
      ⟪w, vertexAction (V ho) N w⟫ ≤ ⟪w, matrixLift p.M w⟫ :=
    (hz.trace N (fun z => (p.Q z)⁻¹) (fun z h => by
      rw [hn z h, facePencil_at]) v).trans_le (matrixLift_le ht.posSemidef _)
  have hform (v : Column 2 (Space ho)) :
      ⟪v, faceMatrix p (V ho) v⟫ ≤ ⟪v, matrixLift p.M⁻¹ (diagAct (starts ho) v)⟫ := by
    have hs := second_projection_bound (away_proj ho) hm (pencil_action_symm hz p)
      (pencil_action_pos hz p hd fun z _ => hq z) hi hout v
    have he : matrixLift p.M⁻¹ (diagAct (starts ho) v) =
        matrixLift p.M⁻¹ v - matrixLift p.M⁻¹ (diagAct (away ho) v) := by
      ext
      simp [matrixLift, starts, diagAct, smul_sub, Finset.sum_sub_distrib]
    rw [faceMatrix_sub p hm, inner_sub_right] at hs
    rw [he, inner_sub_right]
    linarith
  apply face_of_nonpos ho
  intro x
  rw [face_eq, mul_apply_eq_comp, mul_apply_eq_comp, ← chart_symm]
  have hs : 0 ≤ vectorState (chart ho x)
      (-p.face.sandwich (V ho) (X ho) (B ho b) p.z p.lam p.g) := by
    rw [face_sandwich_state p _ (X_symm ho) (hz.symm _), sub_nonneg]
    exact (hform _).trans (h _)
  simpa only [vectorState, LinearMap.coe_mk, AddHom.coe_mk, _root_.neg_apply, inner_neg_right,
    neg_nonneg] using hs

theorem row11Comparison_of_pair (h : FaceTestBound ho Degree8.b' semiweight) :
    Row11Comparison :=
  face_of_pair ho _ semiweight semiweight_moment_posDef
    (semiweight_pointwise (u := 0) (s := 1) ⟨le_rfl, zero_le_one⟩ (.inr rfl)).1
    (fun z => semiweight_Q_posDef z.property) semiweight_semicircle_posDef h

/-! ## The four by four vertex operator for the two copies -/

abbrev Box := Set.Icc (-2 : ℝ) 2
abbrev Four := Matrix (Fin 4) (Fin 4) ℝ
abbrev FourV := Matrix (Fin 4) (Fin 4) VertexAlgebra

def entries (f : Box → Four) (hf : Continuous f) : FourV :=
  Matrix.of fun i j =>
    ⟨fun t => f t i j, (continuous_apply j).comp ((continuous_apply i).comp hf)⟩

def atBox (N : FourV) (z : Box) : Four := Matrix.of fun i j => N i j z

theorem box_ext {M N : FourV} (h : ∀ z, atBox M z = atBox N z) : M = N := by
  ext i j z
  exact congrArg (fun A => A i j) (h z)

theorem box_mul (M N : FourV) (z : Box) :
    atBox (M * N) z = atBox M z * atBox N z := by
  ext i j
  simp [atBox, Matrix.mul_apply]

def fourAct (M : FourV) (x : Column 4 (Space ho)) : Column 4 (Space ho) :=
  WithLp.toLp 2 fun i => ∑ j, V ho (M i j) (x j)

theorem four_mul (M N : FourV) (x : Column 4 (Space ho)) :
    fourAct ho (M * N) x = fourAct ho M (fourAct ho N x) := by
  ext i
  simp only [fourAct, WithLp.ofLp_toLp, Matrix.mul_apply, map_sum, map_mul,
    _root_.sum_apply, mul_apply_eq_comp]
  rw [Finset.sum_comm]

theorem four_symm (M : FourV) (h : ∀ z, (atBox M z).IsHermitian) :
    SymOp (fourAct ho M) := by
  have he (i j) : M i j = M j i := by
    ext z
    exact congrArg (fun A => A i j) (Matrix.isHermitian_iff_isSymm.mp (h z)).symm
  intro x y
  simp only [PiLp.inner_apply, fourAct, sum_inner, inner_sum, V_symm ho _ _ _]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [he i j]

def Q : FourV := entries (fun z => fiveCertQ z) (continuous_fiveCertQ.comp continuous_subtypeVal)

def Uinv : FourV := entries (fun z => (fiveCertQ z)⁻¹) (by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact (continuousAt_matrix_inv (fiveCertQ z) (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (fiveCertQ_posDef z.property.1 z.property.2).det_pos.ne')).comp
      (f := fun u : Box => fiveCertQ u) (x := z)
      ((continuous_fiveCertQ.comp continuous_subtypeVal).continuousAt))

theorem Q_symm : SymOp (fourAct ho Q) :=
  four_symm ho Q fun z => (fiveCertQ_posDef z.property.1 z.property.2).isHermitian

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem Q_pos : PosOp (fourAct ho Q) := by
  have hp (z : Box) : 0 ≤ fiveCertQ z :=
    Matrix.nonneg_iff_posSemidef.mpr (fiveCertQ_posDef z.property.1 z.property.2).posSemidef
  let S := entries (fun z => CFC.sqrt (fiveCertQ z))
    (CFC.continuousOn_sqrt.comp_continuous
      (continuous_fiveCertQ.comp continuous_subtypeVal) hp)
  have hs : SymOp (fourAct ho S) := four_symm ho S fun z =>
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (fiveCertQ z))).isHermitian
  have he : S * S = Q := by
    apply box_ext
    intro z
    rw [box_mul]
    exact CFC.sqrt_mul_sqrt_self _ (hp z)
  intro v
  rw [← he, four_mul, ← hs]
  exact real_inner_self_nonneg

theorem Q_inverse (x : Column 4 (Space ho)) :
    fourAct ho Q (fourAct ho Uinv x) = x := by
  have he : Q * Uinv = 1 := by
    apply box_ext
    intro z
    rw [box_mul]
    have h : atBox 1 z = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [atBox, Matrix.one_apply, hij]
    rw [h]
    exact Matrix.mul_nonsing_inv (fiveCertQ z)
      (isUnit_iff_ne_zero.mpr (fiveCertQ_posDef z.property.1 z.property.2).det_pos.ne')
  rw [← four_mul, he]
  ext i
  change (∑ j, V ho ((1 : FourV) i j) (x j)) = x i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem Q_mean (i j : Fin 4) : meanV (Q i j) = vertexMean i j := by
  have he : meanV (Q i j) = ∫ t, fiveCertQ t i j ∂semicircle := by
    apply integral_congr_ae
    filter_upwards [semicircle_interval] with t ht
    change fiveCertQ (clip t) i j = _
    rw [clip_eq ht]
  rw [he, semicircle_integral]
  simp [vertexMean, mul_comm]

theorem Q_compression (v : Column 4 (Space ho)) :
    let w := diagAct (away ho) v
    ⟪w, fourAct ho Q w⟫ = ⟪w, matrixLift vertexMean w⟫ := by
  intro w
  simp only [PiLp.inner_apply, fourAct, matrixLift, inner_sum, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Q_mean]
  exact V_compression ho (Q i j) (v i) (v j)

def constantFour (M : Four) : FourV := entries (fun _ => M) continuous_const

theorem constantFour_act (M : Four) (x : Column 4 (Space ho)) :
    fourAct ho (constantFour M) x = matrixLift M x := by
  ext i
  change (∑ j, V ho (algebraMap ℝ VertexAlgebra (M i j)) (x j)) = ∑ j, M i j • x j
  simp [Algebra.algebraMap_eq_smul_one]

def G : FourV := Matrix.of fun i j => vfun (kernelWeight i j)

theorem G_eq :
    G = constantFour fiveCertR - constantFour fiveCertR * Uinv * constantFour fiveCertR := by
  apply box_ext
  intro z
  have hs (M N : FourV) : atBox (M - N) z = atBox M z - atBox N z := rfl
  rw [hs, box_mul, box_mul]
  change row12G z = twoCopiesG fiveCertR (fiveCertQ z)⁻¹
  rw [row12G, FiveFaceCliqueBridge.clamp2_eq_self z.property]

theorem G_form (v : Column 4 (Space ho)) :
    let z := matrixLift fiveCertR v
    ⟪v, fourAct ho G v⟫ = ⟪v, z⟫ - ⟪z, fourAct ho Uinv z⟫ := by
  have hs (M N : FourV) : fourAct ho (M - N) v = fourAct ho M v - fourAct ho N v := by
    ext i
    simp [fourAct, Finset.sum_sub_distrib]
  dsimp only
  rw [G_eq, hs, four_mul, four_mul, constantFour_act, constantFour_act,
    inner_sub_right, matrixLift_symm fiveCertR_posDef.isHermitian v (fourAct ho Uinv _)]

def plus (b : ℝ) : Op ho := fiveCertZ • 1 - B ho b - fiveCertLam • X ho

def minus : Op ho := 1 + X ho * X ho

abbrev Double := Column 2 (Space ho)

def precision12 (b : ℝ) (x : Double ho) : Double ho :=
  matrixLift fiveCertP (diagAct (plus ho b) x) + matrixLift fiveCertN (diagAct (minus ho) x)

def sources (x : Double ho) : Column 4 (Space ho) :=
  WithLp.toLp 2 ![x 0, x 1, X ho (x 0), X ho (x 1)]

def sourcesAdj (v : Column 4 (Space ho)) : Double ho :=
  WithLp.toLp 2 ![v 0 + X ho (v 2), v 1 + X ho (v 3)]

theorem sources_dual (v : Column 4 (Space ho)) (x : Double ho) :
    ⟪sourcesAdj ho v, x⟫ = ⟪v, sources ho x⟫ := by
  simp [PiLp.inner_apply, sourcesAdj, sources, Fin.sum_univ_two, Fin.sum_univ_four,
    inner_add_left, X_symm ho _ _]
  ring

theorem B_symm (b : ℝ) : SymOp (B ho b) := by
  apply (symbol_view ho b .marked₀).symm
  intro p _ hp
  simpa [poly, PolyWord.toChartWord] using
    Row12SpectralTailAndAnchorBridge.opBb_isSymm (card_zmod_mod_four p hp) b

theorem precision12_symm (b : ℝ) : SymOp (precision12 ho b) := by
  have hp : SymOp (plus ho b) := by
    intro x y
    simp only [plus, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, X_symm ho _ _, B_symm ho b _ _]
  have hn : SymOp (minus ho) := by
    intro x y
    simp only [minus, _root_.add_apply, mul_apply_eq_comp, one_apply_eq_self, inner_add_left,
      inner_add_right, X_symm ho _ _]
  have hP : fiveCertP.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hN : fiveCertN.IsHermitian := by
    rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro x y
  simp only [precision12, inner_add_left, inner_add_right, matrixLift_symm hP _ _,
    matrixLift_symm hN _ _, diagAct_symm hp _ _, diagAct_symm hn _ _, matrixLift_comm]

def liftVertex (i : Fin 2) := V ho (vfun (liftWeight i))

def lift : Space ho →ₗ[ℝ] Double ho where
  toFun x := WithLp.toLp 2 fun i => liftVertex ho i (chart ho x)
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

def frame (i : Fin 4) : Op ho :=
  let L := liftVertex ho (Fin.ofNat 2 i.val)
  if i.val < 2 then L else X ho * L

def frameT (i : Fin 4) : Op ho :=
  let L := liftVertex ho (Fin.ofNat 2 i.val)
  if i.val < 2 then L else L * X ho

theorem frame_dual (i : Fin 4) (x y : Space ho) : ⟪x, frameT ho i y⟫ = ⟪frame ho i x, y⟫ := by
  simp only [frameT, frame, liftVertex]
  split <;> simp only [mul_apply_eq_comp, V_symm ho _ _ _, X_symm ho _ _]

theorem frame_lift (x : Space ho) (i : Fin 4) :
    frame ho i (chart ho x) = sources ho (lift ho x) i := by
  fin_cases i <;> rfl

theorem kernel_action (b : ℝ) (i j : Fin 4) :
    action ho b (kernelPiece i j) = frameT ho i * V ho (G i j) * frame ho j := by
  have hm (a c : VWeight) : vfun (a * c) = vfun a * vfun c := rfl
  simp only [kernelPiece, frameT, frame, liftVertex, G, Matrix.of_apply]
  split <;> split <;> simp only [action, hm, map_mul, mul_assoc]

theorem rhs_action (b : ℝ) (i j : Fin 2) :
    (∑ k : Fin 4, (chartTerms (.inl (i, j, k))).1 • action ho b (chartTerms (.inl (i, j, k))).2) =
      fiveCertP i j • (liftVertex ho i * plus ho b * liftVertex ho j) +
      fiveCertN i j • (liftVertex ho i * minus ho * liftVertex ho j) := by
  have hm (a c : VWeight) : vfun (a * c) = vfun a * vfun c := rfl
  have hu : vfun 1 = 1 := rfl
  simp [Fin.sum_univ_four, chartTerms, action, hm, hu, liftVertex, plus, minus, mul_sub,
    sub_mul, mul_add, add_mul, mul_assoc, smul_sub, smul_add, smul_smul, add_smul, mul_comm]
  abel

theorem chart_form (b : ℝ) (x : Space ho) :
    let y := lift ho x
    let v := sources ho y
    ⟪x, limitOp ho b (comboWord chartTerms) x⟫ =
      ⟪y, precision12 ho b y⟫ - ⟪v, fourAct ho G v⟫ := by
  dsimp only
  rw [combo_eq, mul_apply_eq_comp, mul_apply_eq_comp, ← chart_symm,
    Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, rhs_action]
  rw [_root_.add_apply, inner_add_right, sub_eq_add_neg]
  apply congrArg₂ (· + ·)
  · simp only [_root_.sum_apply, inner_sum, _root_.add_apply, inner_add_right,
      _root_.smul_apply, real_inner_smul_right, mul_apply_eq_comp, precision12,
      PiLp.inner_apply, matrixLift, diagAct, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    all_goals
      unfold liftVertex
      rw [← V_symm]
      rfl
  · simp only [chartTerms, kernel_action, _root_.sum_apply, inner_sum, _root_.smul_apply,
      real_inner_smul_right, mul_apply_eq_comp, frame_dual, frame_lift, neg_one_mul,
      Finset.sum_neg_distrib, PiLp.inner_apply, fourAct]

/-- The first projection bound, before taking the inverse of the pair precision. -/
def TwoTest (b : ℝ) : Prop :=
  ∀ y : Double ho, let v := sources ho y
    ⟪v, matrixLift fiveCertR (diagAct (starts ho) v)⟫ ≤ ⟪y, precision12 ho b y⟫

theorem outer12 (v : Column 4 (Space ho)) :
    ⟪v, fourAct ho G v⟫ ≤ ⟪v, matrixLift fiveCertR (diagAct (starts ho) v)⟫ := by
  let w := diagAct (away ho) v
  let z := matrixLift fiveCertR v
  have hw : ⟪w, fourAct ho Q w⟫ ≤ ⟪w, z⟫ := by
    have hh : ⟪w, matrixLift fiveCertR w⟫ = ⟪w, z⟫ := by
      unfold w z
      rw [← matrixLift_comm, ← diagAct_symm (away_proj ho).symm, diagAct_idem (away_proj ho)]
    exact (Q_compression ho v).trans_le ((matrixLift_le vertexMean_le w).trans_eq hh)
  have hp := Q_pos ho (fourAct ho Uinv z - w)
  have he : fourAct ho Q (fourAct ho Uinv z - w) = z - fourAct ho Q w := by
    apply ext_inner_left ℝ
    intro x
    rw [← Q_symm, inner_sub_right, Q_symm, Q_inverse, Q_symm, inner_sub_right]
  rw [he, inner_sub_left, inner_sub_right, inner_sub_right, ← Q_symm, Q_inverse,
    real_inner_comm w z, real_inner_comm z (fourAct ho Uinv z)] at hp
  have hm : matrixLift fiveCertR (diagAct (starts ho) v) =
      matrixLift fiveCertR v - matrixLift fiveCertR w := by
    ext
    simp [matrixLift, starts, w, diagAct, smul_sub, Finset.sum_sub_distrib]
  rw [G_form, hm, inner_sub_right]
  apply sub_le_sub_left
  rw [← matrixLift_symm fiveCertR_posDef.isHermitian, real_inner_comm]
  change ⟪w, z⟫ ≤ ⟪z, fourAct ho Uinv z⟫
  linarith only [hw, hp]

theorem row12Comparison_of_pair {b : ℝ} (h : TwoTest ho b) : Row12Comparison := by
  apply twoCopies_of_pos ho b
  intro x
  rw [chart_form, sub_nonneg]
  exact (outer12 ho _).trans (h _)

/-- Alternative inverse formulation of the same sufficient estimate. -/
structure Inner12 (b : ℝ) where
  S : Double ho → Double ho
  pos : PosOp (precision12 ho b)
  inv : ∀ x, precision12 ho b (S x) = x
  inner : ∀ x, let w := diagAct (starts ho) x
    ⟪sourcesAdj ho w, S (sourcesAdj ho w)⟫ ≤ ⟪w, matrixLift fiveCertR⁻¹ w⟫

def twoCopies {b : ℝ} (d : Inner12 ho b) : TwoCopyData (Space ho) (Double ho) where
  P₁ := starts ho
  P₂ := away ho
  left := starts_proj ho
  right := away_proj ho
  cover _ := le_rfl
  A := precision12 ho b
  S := d.S
  symm := precision12_symm ho b
  pos := d.pos
  inv := d.inv
  F := sourcesAdj ho
  adj := sources ho
  dual := sources_dual ho
  inner := d.inner
  Q := fourAct ho Q
  U := fourAct ho Uinv
  qs := Q_symm ho
  qp := Q_pos ho
  qu := Q_inverse ho
  outer := Q_compression ho

theorem twoCopies_comparison {b : ℝ} (d : Inner12 ho b) :
    FormComparison b (comboWord chartTerms)
      (fun x => twoCopyForm (twoCopies ho d) (lift ho x)) := by
  apply compare_form ho (combo_limit ho b chartTerms)
  intro x
  rw [chart_form, G_form]
  exact le_rfl

theorem row12Comparison_of_inverse {b : ℝ} (d : Inner12 ho b) : Row12Comparison :=
  row12Comparison_of_twoCopies ho (twoCopies ho d) (lift ho) (twoCopies_comparison ho d)

/-! ## Faithfulness of the trace estimate

A bound on the even moments bounds the operator on the whole tracial
representation. Right multiplication supplies the estimate on a dense set.
-/

def rev (a : words) : words := ⟨_, transpose_mem a⟩

theorem rev_norm (a : words) : ‖vec ho (rev a)‖ = ‖vec ho a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine tendsto_nhds_unique (norm_limit ho _) ((norm_limit ho _).congr ?_)
  intro n
  simp only [rev, normTrace, transpose_transpose, trace_mul_comm (a.val n)]

private theorem eventual_bound {T : Op ho} (hs : SymOp T) {R : ℝ} (hr : 0 ≤ R)
    (x : Space ho) (C : ℝ) (hb : ∀ᶠ k : ℕ in atTop, ‖(T ^ k) x‖ ≤ C * R ^ k) :
    ‖T x‖ ≤ R * ‖x‖ := by
  by_contra! h
  have hp := (mul_nonneg hr (norm_nonneg x)).trans_lt h
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr (by
    rintro rfl
    simp at hp)
  have hT : IsSelfAdjoint T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hs
  have hn := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (mul_nonneg hr (norm_nonneg x)) hp.le) ((div_lt_one hp).mpr h)).comp hn
  have hlim := ht.mul_const C
  rw [zero_mul] at hlim
  refine hx.not_ge (ge_of_tendsto hlim ?_)
  filter_upwards [hn.eventually hb] with n hk
  change ‖x‖ ≤ (R * ‖x‖ / ‖T x‖) ^ (2 ^ n) * C
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ‖x‖, mul_pow]
  refine (norm_dyadic_le hT x n).trans ?_
  exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq (by ring)

theorem norm_of_modelBound {A : Family} {L : OpenCombo} (h : Represents A L)
    (hs : SymOp (op ho L)) {R : ℝ} (hr : 0 ≤ R) (hb : ModelBound L R) :
    ‖op ho L‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  refine (dense ho).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a
  obtain ⟨c, hc⟩ := uniform (rev a)
  apply eventual_bound ho hs hr _ c
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_atTop_mono (fun k : ℕ => Nat.le_add_right k k) tendsto_id).eventually hb] with k hk he
  have hv : ‖(op ho L ^ k) (chartVac ho)‖ ≤ R ^ k := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq,
      model_gram ho h hs, sq, ← pow_add]
    exact he
  have hp : (op ho L ^ k) * chart ho = op ho L ^ k := by
    cases k with
    | zero => omega
    | succ k => rw [pow_succ, mul_assoc, chart_right ho h]
  rw [chartVac, map_smul, ← mul_apply_eq_comp, hp, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hv
  have hw (y : words) : (op ho L ^ k) (vec ho y) = vec ho ((elt L) ^ k * y) := by
    rw [op, ← map_pow]
    exact act_vec ho _ _
  rw [vacuum, hw, mul_one] at hv
  have hh : ‖vec ho ((elt L) ^ k)‖ ≤ R ^ k := by linarith [norm_nonneg (vec ho ((elt L) ^ k))]
  have heq (z : words) : rev (z * a) = rev a * rev z := by
    apply Subtype.ext
    funext n
    exact transpose_mul _ _
  rw [hw, ← rev_norm, heq]
  refine (mul_le ho _ _ hc).trans (mul_le_mul_of_nonneg_left ?_ (hc 0).1)
  rwa [rev_norm]

private theorem remove_error {a b : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ ε * b) : a ≤ 0 := by
  have ht : Tendsto (fun ε : ℝ => ε * b) (𝓝[>] 0) (𝓝 (0 * b)) :=
    (continuous_id.mul continuous_const).continuousWithinAt
  rw [zero_mul] at ht
  exact ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin fun ε hε => h ε hε)

theorem bound_on_chart {A : Family} {L : OpenCombo} (h : Represents A L)
    (hs : SymOp (op ho L)) {R : ℝ} (hr : 0 ≤ R) (hb : ModelBound L R) (x : Space ho) :
    ⟪x, op ho L x⟫ ≤ R * ⟪x, chart ho x⟫ := by
  have hx : ⟪chart ho x, chart ho x⟫ = ⟪x, chart ho x⟫ := by
    rw [chart_symm, (chart_projection ho).idem]
  have he : ⟪chart ho x, op ho L (chart ho x)⟫ = ⟪x, op ho L x⟫ := by
    rw [chart_symm, ← mul_apply_eq_comp, chart_left ho h, ← mul_apply_eq_comp, chart_right ho h]
  rw [← he, ← hx, real_inner_self_eq_norm_sq]
  refine (real_inner_le_norm _ _).trans ?_
  have hc := ((op ho L).le_opNorm (chart ho x)).trans
    (mul_le_mul_of_nonneg_right (norm_of_modelBound ho h hs hr hb) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans_eq (by ring)

theorem sign_iff (b l g t e : ℝ) : SignComparison b l g t e ↔ SignEdge ho b l g t e := by
  refine ⟨fun h x => ?_, sign_of_edge ho⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (chart_le ho x) (le_max_left _ _))
  apply sub_nonpos.mp
  refine remove_error (b := ⟪x, chart ho x⟫) fun δ hδ => ?_
  have he := bound_on_chart ho (represents_sign b l g t _) (shift_symm ho b l g t _)
    (add_nonneg (signRadius_nonneg ..) (add_nonneg (le_max_left ..) hδ.le)) (h δ hδ) x
  rw [shifted, _root_.add_apply, inner_add_right, _root_.smul_apply,
    real_inner_smul_right] at he
  linarith only [he]

theorem pos_of_lower {b : ℝ} {w : ℕ → PolyWord} {T : Op ho}
    (ht : Tendsto (fun j => symbolOp ho b (w j)) atTop (𝓝 T))
    (h : LowerComparison b w) : PosOp T := by
  intro x
  apply neg_nonpos.mp
  refine remove_error (b := ⟪x, chart ho x⟫ / 4) fun ε hε => ?_
  obtain ⟨M, hm, hj⟩ := ((eventually_ge_atTop (0 : ℝ)).and (h ε hε)).exists
  have hc : Continuous fun S : Op ho => -⟪x, S x⟫ := by fun_prop
  refine le_of_tendsto_of_frequently (hc.continuousAt.tendsto.comp ht) (hj.mono fun j h' => ?_)
  have he := bound_on_chart ho (represents_poly b _) (majorant_symm ho b M (ε / 4) (w j))
    (by positivity : 0 ≤ M + ε / 2) h' x
  change ⟪x, symbolOp ho b (majorant M (ε / 4) (w j)) x⟫ ≤ _ at he
  rw [majorant_form] at he
  change -⟪x, symbolOp ho b (w j) x⟫ ≤ _
  linarith only [he]

theorem face_iff (b : ℝ) (p : WeightedInverse.Test) :
    LowerComparison b (sandwichWord p) ↔
      ∀ x, ⟪chart ho x, p.face.sandwich (V ho) (X ho) (B ho b) p.z p.lam p.g (chart ho x)⟫ ≤ 0 := by
  have he (x : Space ho) : ⟪x, limitOp ho b (comboWord (faceTerms p)) x⟫ =
      ⟪chart ho x, p.face.sandwich (V ho) (X ho) (B ho b) p.z p.lam p.g (chart ho x)⟫ := by
    rw [face_eq, mul_apply_eq_comp, mul_apply_eq_comp, ← chart_symm]
  simp only [← he]
  refine ⟨fun h x => ?_, face_of_nonpos ho b p⟩
  have hh := pos_of_lower ho (face_limit ho b p) h x
  rwa [_root_.neg_apply, inner_neg_right, neg_nonneg] at hh

theorem copies_iff :
    Row12Comparison ↔ ∃ b : ℝ, ∀ x, let y := lift ho x
      let v := sources ho y
      ⟪v, fourAct ho G v⟫ ≤ ⟪y, precision12 ho b y⟫ := by
  constructor
  · rintro ⟨b, h⟩
    refine ⟨b, fun x => ?_⟩
    have hh := pos_of_lower ho (combo_limit ho b chartTerms) h x
    rwa [chart_form, sub_nonneg] at hh
  · rintro ⟨b, h⟩
    apply twoCopies_of_pos ho b
    intro x
    rw [chart_form, sub_nonneg]
    exact h x

/-! ## A single variational identity on the word algebra

The quotient at the zero vector is zero. Thus the supremum records only
the positive part of the upper edge. There is no shift or moment order.
-/

def rayleigh (T : Op ho) (a : words) :=
  ⟪vec ho a, T (vec ho a)⟫ / ‖vec ho a‖ ^ 2

def upperEdge (T : Op ho) : ℝ := ⨆ a : ↥words, rayleigh ho T a

private theorem rayleigh_le (T : Op ho) (a : words) : rayleigh ho T a ≤ ‖T‖ := by
  by_cases h : vec ho a = 0
  · simp only [rayleigh, h, inner_zero_left, zero_div]
    exact norm_nonneg T
  rw [rayleigh, div_le_iff₀ (pow_pos (norm_pos_iff.mpr h) 2)]
  exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (T.le_opNorm (vec ho a)) (norm_nonneg _)).trans_eq (by ring))

theorem edge_nonneg (T : Op ho) : 0 ≤ upperEdge ho T := by
  have hv : vec ho 0 = 0 := Completion.coe_zero
  have h : rayleigh ho T 0 = 0 := by rw [rayleigh, hv, inner_zero_left, zero_div]
  exact h.symm.trans_le (le_ciSup (f := rayleigh ho T)
    (⟨‖T‖, Set.forall_mem_range.mpr (rayleigh_le ho T)⟩) 0)

theorem upperEdge_le (T : Op ho) :
    upperEdge ho T ≤ 0 ↔ ∀ x : Space ho, ⟪x, T x⟫ ≤ 0 := by
  constructor
  · intro h x
    refine (dense ho).induction_on x (isClosed_le (by fun_prop) continuous_const) ?_
    intro a
    by_cases ha : vec ho a = 0
    · simp [ha]
    have hh := (le_ciSup (f := rayleigh ho T)
      (⟨‖T‖, Set.forall_mem_range.mpr (rayleigh_le ho T)⟩) a).trans h
    simpa using (div_le_iff₀ (pow_pos (norm_pos_iff.mpr ha) 2)).mp hh
  · intro h
    exact ciSup_le fun a => div_nonpos_of_nonpos_of_nonneg (h _) (sq_nonneg _)

def signGap (b l g t e : ℝ) :=
  upperEdge ho (signed ho b l g t - max 0 e • (1 : Op ho))

def faceGap (b : ℝ) (p : WeightedInverse.Test) :=
  upperEdge ho (chart ho * p.face.sandwich (V ho) (X ho) (B ho b) p.z p.lam p.g * chart ho)

def copiesGap (b : ℝ) :=
  upperEdge ho (-(chart ho * (∑ i, (chartTerms i).1 • action ho b (chartTerms i).2) * chart ho))

theorem signGap_le (b l g t e : ℝ) :
    signGap ho b l g t e ≤ 0 ↔ SignComparison b l g t e := by
  rw [signGap, upperEdge_le, sign_iff ho]
  simp only [SignEdge, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, sub_nonpos]

theorem faceGap_le (b : ℝ) (p : WeightedInverse.Test) :
    faceGap ho b p ≤ 0 ↔ LowerComparison b (sandwichWord p) := by
  rw [faceGap, upperEdge_le, face_iff ho]
  simp only [mul_apply_eq_comp, ← chart_symm ho _ _]

theorem copiesGap_le (b : ℝ) :
    copiesGap ho b ≤ 0 ↔ LowerComparison b (comboWord chartTerms) := by
  rw [copiesGap, upperEdge_le, ← combo_eq]
  simp only [_root_.neg_apply, inner_neg_right, neg_nonpos]
  refine ⟨fun h => ?_, pos_of_lower ho (combo_limit ho b chartTerms)⟩
  exact lower_of_forms ho (approx_combo b chartTerms)
    (lowerForms_of_comparison (compare_form ho (combo_limit ho b chartTerms)
      (Q := fun _ => 0) h) fun _ => le_rfl)

abbrev gap7 := signGap ho row7Params.1 row7Params.2.1 row7Params.2.2.1 row7Params.2.2.2
  (Realization.edge Degree8.dilationLaw)

abbrev gap8 := signGap ho row8B row8Lam row8Gam row8Eta VertexFiber.z

abbrev gap9 := faceGap ho WeightedTree.b' WeightedInverse.weighted

abbrev gap10 := signGap ho row10B row10Lam row10Gam row10Eta (Realization.edge semicircle)

abbrev gap11 := faceGap ho Degree8.b' semiweight

def jointEdge (b : ℝ) :=
  max (gap7 ho) (max (gap8 ho) (max (gap9 ho) (max (gap10 ho)
    (max (gap11 ho) (copiesGap ho b)))))

theorem jointEdge_iff (b : ℝ) :
    jointEdge ho b = 0 ↔ Row7Comparison ∧ Row8Comparison ∧ Row9Comparison ∧
      Row10Comparison ∧ Row11Comparison ∧ LowerComparison b (comboWord chartTerms) := by
  have h : 0 ≤ jointEdge ho b := (edge_nonneg ho _).trans (le_max_left _ _)
  rw [show jointEdge ho b = 0 ↔ jointEdge ho b ≤ 0 from
    ⟨fun e => e.le, fun u => le_antisymm u h⟩]
  simp only [jointEdge, gap7, gap8, gap9, gap10, gap11, max_le_iff, signGap_le, faceGap_le,
    copiesGap_le]

theorem comparisons_iff :
    (∃ b, jointEdge ho b = 0) ↔ Row7Comparison ∧ Row8Comparison ∧ Row9Comparison ∧
      Row10Comparison ∧ Row11Comparison ∧ Row12Comparison := by
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨u, v, w, x, y, z⟩ := (jointEdge_iff ho b).mp h
    exact ⟨u, v, w, x, y, b, z⟩
  · rintro ⟨u, v, w, x, y, b, z⟩
    exact ⟨b, (jointEdge_iff ho b).mpr ⟨u, v, w, x, y, z⟩⟩

/-! ## Row conclusions

The hypotheses below concern only the unshifted operators. The first
three sign bounds use the sharper rational constants in the anchors.
-/

theorem row7_of_edge (h : gap7 ho = 0) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  row7 ho ((signGap_le ho ..).mp h.le)

theorem row8_of_edge (h : gap8 ho = 0) :
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) :=
  row8 ho ((signGap_le ho ..).mp h.le)

theorem row9_of_edge (h : gap9 ho = 0) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  row9 ho ((faceGap_le ho ..).mp h.le)

theorem row10_of_edge (h : gap10 ho = 0) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  row10 ho ((signGap_le ho ..).mp h.le)

theorem row11_of_edge (h : gap11 ho = 0) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  row11 ho ((faceGap_le ho ..).mp h.le)

theorem row12_of_edge {b : ℝ} (h : copiesGap ho b = 0) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12 ho ⟨b, (copiesGap_le ho b).mp h.le⟩

theorem row7_of_pair
    (h : PairTest ho row7Params.1 row7Params.2.1 row7Params.2.2.1 row7Params.2.2.2
      (Realization.edge Degree8.dilationLaw)) :
    paleyCliqueConst < ((67827 / 100000 : ℝ) : EReal) :=
  (row7 ho (sign_of_pair ho h)).trans (EReal.coe_lt_coe_iff.mpr (by norm_num))

theorem row8_of_pair (h : PairTest ho row8B row8Lam row8Gam row8Eta VertexFiber.z) :
    paleyCliqueConst < ((66670 / 100000 : ℝ) : EReal) :=
  (row8 ho (sign_of_pair ho h)).trans (EReal.coe_lt_coe_iff.mpr (by norm_num))

theorem row10_of_pair
    (h : PairTest ho row10B row10Lam row10Gam row10Eta (Realization.edge semicircle)) :
    paleyCliqueConst < ((64470 / 100000 : ℝ) : EReal) :=
  (row10 ho (sign_of_pair ho h)).trans (EReal.coe_lt_coe_iff.mpr (by norm_num))

/-- The cubic certificate covers the two outer intervals. The middle
interval and the change of law are separate conditions. -/
theorem row9_of_pair (h : FaceTestBound ho WeightedTree.b' WeightedInverse.weighted)
    (hc : ∀ t : Box, |(t : ℝ)| < 1 → (WeightedInverse.weighted.Q t).PosDef)
    (ht : let L := fun z => (WeightedInverse.weighted.Q z)⁻¹
      (WeightedInverse.weighted.M - semicircleTrace L).PosDef) :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) := by
  refine row9 ho (face_of_pair ho _ _ weighted_moment_posDef
    (weighted_pointwise (u := 0) (s := 1) ⟨le_rfl, zero_le_one⟩ (.inr rfl)).1 ?_ ht h)
  intro z
  rcases lt_or_ge |(z : ℝ)| 1 with hz | hz
  · exact hc z hz
  · exact weighted_Q_posDef ⟨hz, abs_le.mpr z.property⟩

theorem row11_of_pair (h : FaceTestBound ho Degree8.b' semiweight) :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  row11 ho (row11Comparison_of_pair ho h)

theorem row12_of_pair {b : ℝ} (h : TwoTest ho b) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12 ho (row12Comparison_of_pair ho h)

end Paley.FreeProb.Rows7To12ModelComparisonsPush

end
