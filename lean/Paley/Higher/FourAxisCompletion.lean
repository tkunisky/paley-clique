/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisMoments
public import Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic

/-!
The full torus trace and its Hilbert space.
This extends Rows7To12ModelComparisonsPush to the six Mellin axes.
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

def Rate : Prop :=
    ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧
    ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ w : Script, |traceWord (ZMod p) (card_zmod_mod_four p hp) w - modelTrace w| ≤
          C * B ^ size w / Real.sqrt p

theorem rate : Rate := path_bound

abbrev prime (n : ℕ) := (primeModFourSeq n).val

local instance instPrime (n : ℕ) : Fact (prime n).Prime :=
  ⟨(primeModFourSeq n).property.1⟩

theorem good (n : ℕ) : prime n % 4 = 1 := (primeModFourSeq n).property.2

abbrev FieldAt (n : ℕ) := ZMod (prime n)

abbrev Mat (n : ℕ) := Matrix (FieldAt n)ˣ (FieldAt n)ˣ ℝ

def ev (L : Combo) (n : ℕ) : Mat n :=
  runCombo (FieldAt n) (card_zmod_mod_four _ (good n)) L

def single (w : Script) : Combo := [(1, w)]

theorem ev_single (w : Script) (n : ℕ) :
    ev (single w) n = QuartetSquare.eval (card_zmod_mod_four _ (good n)) w := by
  simp [ev, single, runCombo]

private theorem ev_bound (L : Combo) : ∃ C, ∀ n, matOpNormLe (ev L n) C := by
  induction L with
  | nil => exact ⟨0, fun _ => matOpNormLe_zero⟩
  | cons t l ih =>
    obtain ⟨C, h⟩ := ih
    refine ⟨|t.1| * weight t.2 + C, fun n => ?_⟩
    rw [ev, runCombo_cons]
    exact matOpNormLe_add (matOpNormLe_smul (eval_bound _ _) _) (h n)

variable (ho : Rate)

include ho in
theorem trace_limit (L : Combo) :
    Tendsto (fun n => normTrace (ev L n)) atTop (𝓝 (evalLin modelTrace L)) := by
  simp only [ev, normTrace, trace_runCombo_div]
  induction L with
  | nil => exact tendsto_const_nhds
  | cons t l ih =>
    simp only [evalLin_cons, smul_eq_mul]
    refine Tendsto.add (Tendsto.const_mul _ ?_) ih
    obtain ⟨C, B, -, -, h⟩ := ho
    have ht := Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp primeModFourSeq_tendsto_atTop)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := C * B ^ size t.2)).div_atTop ht)
    exact Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs]
      exact h _ (good n) (primeModFourSeq_ge_thirteen n) t.2

def words : Subalgebra ℝ (∀ n, Mat n) where
  carrier := Set.range ev
  add_mem' := by
    rintro _ _ ⟨L, rfl⟩ ⟨M, rfl⟩
    exact ⟨L ++ M, funext fun _ => runCombo_append ..⟩
  mul_mem' := by
    rintro _ _ ⟨L, rfl⟩ ⟨M, rfl⟩
    exact ⟨times L M, funext fun _ => runCombo_times ..⟩
  algebraMap_mem' r := by
    refine ⟨scaleCombo r (single []), ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    funext n
    rw [ev, runCombo_scaleCombo]
    exact congrArg (r • ·) (ev_single [] n)

def elt (L : Combo) : words := ⟨ev L, L, rfl⟩

theorem all_words (x : words) : ∃ L, x = elt L := by
  obtain ⟨L, h⟩ := x.property
  exact ⟨L, Subtype.ext h.symm⟩

theorem transpose_mem (x : words) : (fun n => (x.val n)ᵀ) ∈ words := by
  obtain ⟨L, rfl⟩ := all_words x
  refine ⟨L.map fun t => (t.1, adj t.2), ?_⟩
  funext n
  change ev _ n = (ev L n)ᵀ
  induction L <;> simp_all only [ev, List.map_cons, List.map_nil, runCombo_cons,
    runCombo_nil, transpose_zero, transpose_add, transpose_smul, eval_transpose]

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
def Pre (_ : Rate) := ↥words

instance : AddCommGroup (Pre ho) := inferInstanceAs (AddCommGroup ↥words)
instance : Module ℝ (Pre ho) := inferInstanceAs (Module ℝ ↥words)

abbrev wordCore (h : Rate) :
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

end

end Paley.Higher.FourAxis
