/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.RankOneTransitions
public import Paley.Arithmetic.Toolkit.MixedOneUMellinOrdinary
public import Paley.Arithmetic.Row5CycleWitnessAndBalancedCovClosure

/-!
# Moving columns and reflected conference words

A reflected word with dilation covariance samples one column without repetition.
This gives unconditional cancellation at every depth, even with Mellin letters.
The sparse estimates use raw entries. The pairing estimates use prepared columns,
which include the square root of the torus size.

The reflected family includes three and four alternating conference steps
with an arbitrary ordinary diagonal block. Pair removal is unconditional for
closed mixed terminals and either single first-degree Mellin axis. The general
marginal terminal still requires its marginal estimate.

The first unresolved transition here is an unclassified low-rank output.
Even at three conference steps, two independent second-mask gaps need not
fit the reflected family. At two steps a mixed word can already have a gap
with an unpaired first mask. These are limits of the criteria below.
We do not claim a minimal counterexample or a classification of all open words.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAColumnL2

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField Matrix
open TameCurveBound LegendreSheaf LegendreSymPower QuadraticGauss QuadraticKummer
open NecklaceMC NecklaceLocalFourier NecklaceSealing
open AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2 AppendixATameFourier
open AppendixAMellinMulti AppendixAMellinStep
open Row5OddInversionCovarianceClosure Row5TwoUCollapse Row5ExactFrozen
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "E" => PadicAlgCl 2
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)
local notation "U" => confTorusOp K
local notation "D" => maskMat K true false
local notation "R" => permTorusMat K permRr

private theorem col_sq {A : Matrix Kˣ Kˣ ℝ} {M : ℝ}
    (hn : Quartet.matOpNormLe A M) (x : Kˣ) : ∑ y, A y x ^ 2 ≤ M ^ 2 := by
  have h := hn.2 (Pi.single x 1)
  have he : A *ᵥ Pi.single x 1 = fun y => A y x := by
    ext y
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [he] at h
  simpa [dotProduct, Pi.single_apply, sq] using h

/-- Reflection samples the column at one along the injective map x ↦ 1/x - 1. -/
theorem reflected_sq_le {A : Matrix Kˣ Kˣ ℝ} {M : ℝ} {b : Bool}
    (ha : Cov false b A) (hn : Quartet.matOpNormLe A M) :
    ∑ x, (R * A) x x ^ 2 ≤ M ^ 2 := by
  let f (x : Kˣ) := if h : x ≠ 1 then x⁻¹ * reflectUnit x h else 1
  have hf (x : Kˣ) (hx : x ≠ 1) : (f x : K) = (x : K)⁻¹ - 1 := by
    simp only [f, dite_eq_left hx, Units.val_mul, Units.val_inv_eq_inv_val, reflectUnit,
      Units.val_mk0]
    field_simp
  have hi : Set.InjOn f ↑(Finset.univ.erase (1 : Kˣ)) := by
    intro x hx y hy he
    have e := congrArg (fun z : Kˣ => (z : K)) he
    rw [hf x (Finset.mem_erase.mp hx).1, hf y (Finset.mem_erase.mp hy).1] at e
    exact Units.ext (inv_injective (sub_left_inj.mp e))
  have h1 : (R * A) 1 1 = 0 := by
    simp [Matrix.mul_apply, permTorusMat_permRr_apply, Units.ne_zero]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : Kˣ)), h1, zero_pow (by decide),
    add_zero]
  refine le_trans ?_ (col_sq hn 1)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ((Finset.univ.erase (1 : Kˣ)).image f)) (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_image hi]
  refine Finset.sum_le_sum fun x hx => le_of_eq ?_
  have h := (Finset.mem_erase.mp hx).1
  let y := reflectUnit x h
  have he : (R * A) x x = A y x := by
    rw [Matrix.mul_apply]
    simp only [permTorusMat_permRr_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single y (fun z _ hz =>
      ite_eq_right fun e : (z : K) = 1 - x => hz (Units.ext e)) (by simp),
      ite_eq_left (show (y : K) = 1 - x from rfl)]
  have hc := ha y x x⁻¹
  simp only [scale, Bool.false_eq_true, ite_false, inv_mul_cancel] at hc
  rw [he, show f x = x⁻¹ * y from dite_eq_left h, hc, mul_pow]
  cases b
  · simp [twist]
  change _ = (quadraticChar K ↑(x⁻¹) : ℝ) ^ 2 * _
  rw [sq (quadraticChar K ↑(x⁻¹) : ℝ), quadraticChar_mul_self_unit _ (x⁻¹).ne_zero, one_mul]

/-- Any number of conference steps, first masks and Mellin letters, with even
inversion parity and one outer reflection. -/
def ReflectedWord (w : OpenPath) : Prop :=
  ∃ m a : OpenPath, w = m ++ (.det (.perm permRr) :: a) ∧
    (∀ s ∈ m, AppendixAS3.IsDiagLetter s) ∧
    (∀ s ∈ a, IsOddInvDilationLetter s) ∧ parity invBit a = false

theorem abs_reflected_le (hq : Fintype.card K % 4 = 1) {w : OpenPath}
    (hw : ReflectedWord w) :
    |openPathNormTrace K hq w| ≤ openPathNormBound w / Real.sqrt N := by
  obtain ⟨m, a, rfl, hm, ha, hi⟩ := hw
  obtain ⟨f, hf⟩ := exists_diagonal_evalOpenPath hq m hm
  have hu : torusL2 f ≤ openPathNormBound m := by
    apply torusL2_le_of_abs_le
    intro x
    simpa [hf] using abs_diag_le_of_matOpNormLe (matOpNormLe_evalOpenPath_uncond hq m) x
  have hc := cov_path hq ha
  rw [hi] at hc
  have hn := matOpNormLe_evalOpenPath_uncond hq a
  have hp := hn.1
  let v := fun x => (R * evalOpenPath K hq a) x x
  have hv : torusL2 v ≤ openPathNormBound a / Real.sqrt N := by
    rw [torusL2, torusL2Sq, ← Real.sqrt_sq hp, ← Real.sqrt_div (sq_nonneg _),
      div_eq_inv_mul]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (reflected_sq_le hc hn) (by positivity))
  have he : openPathNormTrace K hq (m ++ (.det (.perm permRr) :: a)) = npair f v := by
    simp [openPathNormTrace, evalOpenPath_append, hf, evalOpenPath, evalOpenLetter,
      evalDetLetter, Matrix.trace, v, npair, div_eq_inv_mul]
  rw [he]
  simpa [openPathNormBound, openLetterNormBound, mul_div_assoc] using
    (abs_npair_le _ _).trans (mul_le_mul hu hv (torusL2_nonneg v) (openPathNormBound_nonneg m))

theorem openWordCancellationOn_reflected : OpenWordCancellationOn ReflectedWord := by
  refine ⟨3, 64, by norm_num, by norm_num, ?_⟩
  intro w hw F _ _ _ hq _
  refine (abs_reflected_le hq hw).trans ?_
  have h := mul_le_mul_of_nonneg_left (two_div_sqrt_card_units_le hq)
    (openPathNormBound_nonneg w)
  rw [← mul_div_assoc, ← mul_div_assoc] at h
  exact le_trans (div_le_div_of_nonneg_right (by linarith [openPathNormBound_nonneg w])
    (by positivity)) (h.trans (div_le_div_of_nonneg_right
      (by linarith [(openPathNormBound_le w).2]) (by positivity)))

section Examples
local notation "u" => OpenLetter.det DetLetter.confStep
local notation "d" => OpenLetter.det (DetLetter.mask true false)
local notation "ρ" => OpenLetter.det (DetLetter.perm permRr)

theorem reflected_three : ReflectedWord [ρ, u, d, u, d, u, d] := by
  exact ⟨[], _, rfl, by simp, by simp [IsOddInvDilationLetter], rfl⟩

theorem reflected_four : ReflectedWord [ρ, u, d, u, d, u, d, u, d] := by
  exact ⟨[], _, rfl, by simp, by simp [IsOddInvDilationLetter], rfl⟩

theorem reflected_ordinary (m : OpenPath) (hm : ∀ s ∈ m, AppendixAS3.IsDiagLetter s) :
    ReflectedWord (m ++ [ρ, u, d, u, d, u]) ∧
    ReflectedWord (m ++ [ρ, u, d, u, d, u, d, u]) :=
  ⟨⟨m, _, rfl, hm, by simp [IsOddInvDilationLetter], rfl⟩,
    ⟨m, _, rfl, hm, by simp [IsOddInvDilationLetter], rfl⟩⟩

end Examples

/-- Sparse left factors preserve an entrywise bound without a dimension loss. -/
theorem abs_sparse_trace_le (hq : Fintype.card K % 4 = 1) {g : List DetLetter}
    (hg : IsMaskPermList g) {A : Matrix Kˣ Kˣ ℝ} {C : ℝ} (ha : ∀ x y, |A x y| ≤ C) :
    |(evalOpenPath K hq (g.map .det) * A).trace / N| ≤ C := by
  obtain ⟨_, _, _, _, hb⟩ := exists_rowForm_evalOpenPath hq g hg
  rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : 0 < N), Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm C, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hp := (abs_nonneg _).trans (ha x x)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hb x) hp).trans_eq (one_mul _))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun y _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha y x) (abs_nonneg _)

theorem sparse_exits (hq : Fintype.card K % 4 = 1) {g : List DetLetter}
    (hg : IsMaskPermList g) :
    let P := evalOpenPath K hq (g.map .det)
    |(P * (U * maskMat K true true * U)).trace / N| ≤ 3 / Real.sqrt q ∧
    |(P * (U * permTorusMat K (permRr * permRj) * U)).trace / N| ≤
      2 / Real.sqrt q + 1 / q ∧
    |(P * (U * permTorusMat K (permRj * permRr) * U)).trace / N| ≤
      2 / Real.sqrt q + 1 / q :=
  ⟨abs_sparse_trace_le hq hg fun x y => (quartic_transition hq x y).2,
    abs_sparse_trace_le hq hg fun x y => (cycle_bounds hq x y).1,
    abs_sparse_trace_le hq hg fun x y => (cycle_bounds hq x y).2⟩

private theorem prep_bound {A : Matrix Kˣ Kˣ ℝ} {M : ℝ}
    (hn : Quartet.matOpNormLe A M) (x : Kˣ) : torusL2 (prepCol A x) ≤ M := by
  rw [torusL2, torusL2Sq_prepCol]
  exact (Real.sqrt_le_sqrt (col_sq hn x)).trans_eq (Real.sqrt_sq hn.1)

/-- A different exit may be used at each good index. -/
theorem abs_product_trace_le {A B : Matrix Kˣ Kˣ ℝ} {L M C : ℝ}
    (ha : Quartet.matOpNormLe A L) (hb : Quartet.matOpNormLe B M)
    (bad : Finset Kˣ) (hc : 0 ≤ C)
    (h : ∀ x ∉ bad, |npair (prepCol Aᵀ x) (prepCol B x)| ≤ C) :
    |(A * B).trace / N| ≤ bad.card * (L * M) / N + C := by
  have hp : 0 < N := by positivity
  rw [abs_div, Nat.abs_cast, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne',
    mul_comm C, Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he (x : Kˣ) : (A * B).diag x = npair (prepCol Aᵀ x) (prepCol B x) := by
    simp only [diag_apply, Matrix.mul_apply, npair, prepCol, transpose_apply,
      mul_mul_mul_comm (Real.sqrt N) _ (Real.sqrt N), Real.mul_self_sqrt hp.le,
      ← Finset.mul_sum, inv_mul_cancel_left₀ hp.ne']
  calc
    _ ≤ ∑ x : Kˣ, ((if x ∈ bad then L * M else 0) + C) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [he]
      split
      · exact (abs_npair_le _ _).trans ((mul_le_mul (prep_bound (matOpNormLe_transpose ha) x)
          (prep_bound hb x) (torusL2_nonneg _) ha.1).trans (le_add_of_nonneg_right hc))
      · rw [zero_add]
        exact h x ‹_›
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]

theorem abs_product_trace_small {A B : Matrix Kˣ Kˣ ℝ} {L M C : ℝ}
    (ha : Quartet.matOpNormLe A L) (hb : Quartet.matOpNormLe B M)
    (bad : Finset Kˣ) (hc : 0 ≤ C)
    (h : ∀ x ∉ bad, torusL2 (prepCol B x) ≤ C / Real.sqrt q) :
    |(A * B).trace / N| ≤ bad.card * (L * M) / N + L * (C / Real.sqrt q) := by
  have := ha.1
  apply abs_product_trace_le ha hb bad (by positivity)
  exact fun x hx => (abs_npair_le _ _).trans
    (mul_le_mul (prep_bound (matOpNormLe_transpose ha) x) (h x hx) (torusL2_nonneg _) ha.1)

/-- A sparse word closes a quartic or cycle kernel, including the split double mask. -/
def SparseExit (w : OpenPath) : Prop :=
  ∃ g : List DetLetter, IsMaskPermList g ∧ ∃ h : OpenPath,
    w = g.map .det ++ h ∧
    (h = [.det .confStep, .det (.mask true true), .det .confStep] ∨
     h = [.det .confStep, .det (.mask true false), .det (.mask false true), .det .confStep] ∨
     h = [.det .confStep, .det (.perm (permRr * permRj)), .det .confStep] ∨
     h = [.det .confStep, .det (.perm (permRj * permRr)), .det .confStep])

theorem openWordCancellationOn_sparse : OpenWordCancellationOn (RotClosure SparseExit) := by
  apply openWordCancellationOn_rotClosure
  refine ⟨3, 1, by norm_num, le_rfl, ?_⟩
  rintro w ⟨g, hg, h, rfl, hh⟩ F _ _ _ hq _
  obtain ⟨ha, hb, hc⟩ := sparse_exits hq hg
  have hp : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card F) ≤ (Fintype.card F : ℝ) := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have he : 2 / Real.sqrt (Fintype.card F) + 1 / (Fintype.card F : ℝ) ≤
      3 / Real.sqrt (Fintype.card F) := by
    refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left zero_le_one
      (by positivity) hs)) ?_
    rw [← add_div]
    norm_num
  have hm : maskMat F true false * maskMat F false true = maskMat F true true := by
    rw [maskMat, maskMat, Matrix.diagonal_mul_diagonal, maskMat]
    congr 1
    ext
    simp [maskVal]
  rw [one_pow, mul_one, openPathNormTrace, evalOpenPath_append]
  rcases hh with rfl | rfl | rfl | rfl <;>
    simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  · rw [← Matrix.mul_assoc (confTorusOp F)]
    exact ha
  · rw [← Matrix.mul_assoc (maskMat F true false), hm, ← Matrix.mul_assoc (confTorusOp F)]
    exact ha
  · rw [← Matrix.mul_assoc (confTorusOp F)]
    exact hb.trans he
  · rw [← Matrix.mul_assoc (confTorusOp F)]
    exact hc.trans he

section Pairing

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ}

/-- Certificates for a single good diagonal entry. The geometric exit allows
different puncture sets and either orientation of the rank mismatch. -/
inductive PairExit (ι : E →+* ℂ) (v w : Kˣ → ℝ) (ε δ C : ℝ) : Prop
  | small (h : torusL2 w ≤ C)
  | distinct {x y : Kˣ} (hne : x ≠ y)
      (hv : torusL2 (v - transKummerVec K x) ≤ ε)
      (hw : torusL2 (w - transKummerVec K y) ≤ δ) (hc : 2 / N ≤ C)
  | geometric {S T : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
      {G : WeilSheaf K 2 (puncturedAffineLine K T)} {r t : ℕ}
      (p : MovingStage ι F r v ε) (s : MovingStage ι G t w δ)
      (hz : 0 ∈ S ∪ T) (hne : r ≠ t)
      (hc : let A := cutColumn F p.geom.1 (show _ ⊆ _ ∪ T from Finset.subset_union_left)
            let B := cutColumn G s.geom.1 (show _ ⊆ S ∪ _ from Finset.subset_union_right)
            ∃ (ha : A.IsLisse) (hb : B.IsLisse), movingBetti A B ha hb * Real.sqrt q / N ≤ C)

omit [Fact (ringChar K ≠ 2)] in
private theorem pair_error {v w f g : Kˣ → ℝ} {ε δ C : ℝ}
    (hv : torusL2 v ≤ 1) (hw : torusL2 w ≤ 1)
    (hf : torusL2 (v - f) ≤ ε) (hg : torusL2 (w - g) ≤ δ) (hc : |npair f g| ≤ C) :
    |npair v w| ≤ ε + (1 + ε) * δ + C := by
  have fn : torusL2 f ≤ 1 + ε := by
    have h := torusL2_add_le v (f - v)
    rw [add_sub_cancel, torusL2_sub_comm] at h
    exact h.trans (add_le_add hv hf)
  have h₁ : |npair v w - npair f w| ≤ ε := by
    refine (AppendixAL2.abs_pairing_sub_le v f w).trans ?_
    exact (mul_le_of_le_one_right (torusL2_nonneg _) hw).trans hf
  have h₂ : |npair f w - npair f g| ≤ (1 + ε) * δ := by
    rw [npair_comm f w, npair_comm f g, mul_comm]
    exact (AppendixAL2.abs_pairing_sub_le w g f).trans
      (mul_le_mul hg fn (torusL2_nonneg _) ((torusL2_nonneg _).trans hg))
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp hc])

theorem PairExit.bound {v w : Kˣ → ℝ} {ε δ C : ℝ}
    (p : PairExit ι v w ε δ C) (hv : torusL2 v ≤ 1) (hw : torusL2 w ≤ 1)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    |npair v w| ≤ ε + (1 + ε) * δ + C := by
  cases p with
  | small h =>
    exact (abs_npair_le _ _).trans ((mul_le_of_le_one_left (torusL2_nonneg _) hv).trans
      (h.trans (le_add_of_nonneg_left (by positivity))))
  | distinct hn hf hg hc =>
    exact pair_error hv hw hf hg ((abs_npair_transKummerVec_le hn).trans hc)
  | @geometric S T F G r t p s hz hn hc =>
    refine pair_error hv hw (by rw [torusL2_sub_comm]; exact p.approx)
      (by rw [torusL2_sub_comm]; exact s.approx) ?_
    rw [← npair_cutColumn ι p.geom.1 s.geom.1]
    obtain ⟨a, b, c⟩ := columnSheaf_properties _ _
      (covers_cut p.geom.1 (show _ ⊆ _ ∪ T from Finset.subset_union_left))
      p.geom p.pure p.rank
    obtain ⟨i, j, k⟩ := columnSheaf_properties _ _
      (covers_cut s.geom.1 (show _ ⊆ S ∪ _ from Finset.subset_union_right))
      s.geom s.pure s.rank
    obtain ⟨_, _, h⟩ := hc
    exact (abs_npair_movingTrace_le hz a i b j (moving_not_iso_of_rank_ne c k hn)
      (moving_not_iso_of_rank_ne c (fun z => (finrankStalk_dual i.1 z).trans (k z)) hn)).trans h

/-- Master estimate for contractions. For rank one against higher rank use
the geometric exit with the Kummer stage and a uniform Betti bound. -/
theorem abs_trace_of_pair_exits {A B : Matrix Kˣ Kˣ ℝ} {ε δ C : ℝ}
    (ha : Quartet.matOpNormLe A 1) (hb : Quartet.matOpNormLe B 1)
    (bad : Finset Kˣ) (he : 0 ≤ ε) (hd : 0 ≤ δ) (hc : 0 ≤ C)
    (h : ∀ x ∉ bad, PairExit ι (prepCol Aᵀ x) (prepCol B x) ε δ C) :
    |(A * B).trace / N| ≤ bad.card / N + (ε + (1 + ε) * δ + C) := by
  simpa only [mul_one] using abs_product_trace_le ha hb bad
    (show 0 ≤ ε + (1 + ε) * δ + C by positivity) fun x hx =>
      (h x hx).bound (prep_bound (matOpNormLe_transpose ha) x) (prep_bound hb x) he hd

end Pairing

section Runs

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ}

/-- The zero model records a genuinely small prepared column. A point mass
is a separate return, since it need not have small norm. -/
inductive ColumnModel (ι : E →+* ℂ) : Finset K → ℕ → (Kˣ → ℝ) → Prop
  | zero : ColumnModel ι ∅ 0 0
  | point (y : Kˣ) : ColumnModel ι {y.val} 0 (prepCol 1 y)
  | kummer (y : Kˣ) (i j : Bool) :
      ColumnModel ι {0, 1, y.val} 1 (maskVal K i j * transKummerVec K y)
  | higher {S : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
      {r : ℕ} (hr : 2 ≤ r) (p : MovingStage ι F r (movingTrace ι F) 0) :
      ColumnModel ι S r (movingTrace ι F)

variable {S : Finset K} {r : ℕ} {v w : Kˣ → ℝ} {ε δ : ℝ}

theorem MovingStage.model {F : WeilSheaf K 2 (puncturedAffineLine K S)}
    (p : MovingStage ι F r v ε) (hr : 2 ≤ r) : ColumnModel ι S r (movingTrace ι F) :=
  .higher hr ⟨p.geom, p.pure, p.rank, by simp [torusL2, torusL2Sq]⟩

theorem MovingState.model (p : MovingState ι r v ε) :
    ∃ S w, ColumnModel ι S r w ∧ torusL2 (w - v) ≤ ε := by
  cases p with
  | rankOne y i j h => exact ⟨_, _, .kummer y i j, by rwa [torusL2_sub_comm]⟩
  | rankGeTwo hr h => exact ⟨_, _, h.model hr, h.approx⟩

/-- Gaps are read from the right. Each transition compares ideal vectors only.
The indices retain the actual punctures, rank and accumulated cost. -/
inductive AutomatonRun (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1) (v : Kˣ → ℝ) :
    List (List DetLetter) → Finset K → ℕ → (Kˣ → ℝ) → ℝ → Prop
  | start {S : Finset K} {r : ℕ} {w : Kˣ → ℝ} {ε : ℝ}
      (m : ColumnModel ι S r w) (h : torusL2 (w - v) ≤ ε) :
      AutomatonRun ι hq v [] S r w ε
  | step {gs : List (List DetLetter)} {S : Finset K} {r : ℕ} {w : Kˣ → ℝ} {ε : ℝ}
      {g : List DetLetter} {T : Finset K} {t : ℕ} {z : Kˣ → ℝ} {δ : ℝ}
      (c : AutomatonRun ι hq v gs S r w ε)
      (hg : IsMaskPermWord g) (m : ColumnModel ι T t z)
      (h : torusL2 (z - U *ᵥ (evalOpenPath K hq (g.map .det) *ᵥ w)) ≤ δ) :
      AutomatonRun ι hq v (g :: gs) T t z (ε + δ)

variable {hq : Fintype.card K % 4 = 1} {gs : List (List DetLetter)} {g : List DetLetter}

theorem AutomatonRun.sound (c : AutomatonRun ι hq v gs S r w ε) :
    ColumnModel ι S r w ∧ torusL2 (w - evalOpenPath K hq (chainPath gs) *ᵥ v) ≤ ε := by
  induction c with
  | start m h => exact ⟨m, by simpa [chainPath, evalOpenPath] using h⟩
  | @step gs S r w ε g T t z δ _ _ m h ih =>
    refine ⟨m, ?_⟩
    rw [evalOpenPath_chainPath_cons, add_comm]
    refine (torusL2_step_sub_le (matOpNormLe_confTorusOp hq)
      (evalOpenPath K hq (g.map .det) *ᵥ w) _ _).trans (add_le_add h ?_)
    rw [one_mul, ← mulVec_sub]
    exact (torusL2_evalOpenPath_det_mulVec_le hq g _).trans ih.2

theorem AutomatonRun.advance {t : ℕ} (c : AutomatonRun ι hq v gs S r w ε)
    (hg : IsMaskPermWord g)
    (p : MovingState ι t (U *ᵥ (evalOpenPath K hq (g.map .det) *ᵥ w)) δ) :
    ∃ T z, AutomatonRun ι hq v (g :: gs) T t z (ε + δ) := by
  obtain ⟨_, _, m, h⟩ := p.model
  exact ⟨_, _, c.step hg m h⟩

theorem AutomatonRun.mc {ψ : AddChar K E} {hψ : ψ ≠ 1} {B : Finset K} {t L : ℕ}
    (c : AutomatonRun ι hq v gs S r w ε) (hg : IsMaskPermWord g)
    (s : MovingStep ι hψ B r t L) (ht : 2 ≤ t)
    (he : movingTrace ι s.input = evalOpenPath K hq (g.map .det) *ᵥ w) :
    AutomatonRun ι hq v (g :: gs) (insert 0 B) t (movingTrace ι (movingOutput ι hψ s.raw))
      (ε + movingStepError K B.card L t) := by
  refine c.step hg (.higher ht ⟨s.output.geom, s.output.pure, s.output.rank,
    by simp [torusL2, torusL2Sq]⟩) ?_
  rw [← he]
  exact s.error hq

theorem AutomatonRun.return_one {y : Kˣ}
    (c : AutomatonRun ι hq v gs S 2 (movingTrace ι (initialColumn ι y)) ε) :
    ∃ T z, AutomatonRun ι hq v ([] :: gs) T 1 z (ε + (3 / q + 3 / q)) := by
  apply c.advance (by simp [IsMaskPermWord])
  simpa [evalOpenPath] using rankTwo_trace_return ι hq y

theorem AutomatonRun.masks {y : Kˣ} (hy : y ≠ 1)
    (c : AutomatonRun ι hq v gs S 1 (transKummerVec K y) ε) :
    (∃ T z, AutomatonRun ι hq v ([.mask true false] :: gs) T 2 z (ε + (3 / q + 1 / q))) ∧
    (∃ T z, AutomatonRun ι hq v ([.mask false true] :: gs) T 2 z
      (ε + (4 / q + Real.sqrt N / q + 1 / q))) := by
  constructor
  · apply c.advance (by simp [IsMaskPermWord])
    simpa [evalOpenPath, evalOpenLetter, evalDetLetter] using (rankOne_masks ι hq y hy).1
  · apply c.advance (by simp [IsMaskPermWord])
    simpa [evalOpenPath, evalOpenLetter, evalDetLetter] using (rankOne_masks ι hq y hy).2

theorem AutomatonRun.permutation {y : Kˣ} (hy : y ≠ 1)
    (c : AutomatonRun ι hq v gs S 1 (transKummerVec K y) ε)
    (π : Equiv.Perm (Fin 3)) (h₀ : π ≠ 1) (hr : π ≠ permRr) (hx : π ≠ permRx) :
    ∃ T z, AutomatonRun ι hq v ([.perm π] :: gs) T 2 z
      (ε + ((if π = permRj then 4 / q else 4 / q + Real.sqrt N / q) + 1 / q)) := by
  apply c.advance (by simp [IsMaskPermWord])
  simpa [evalOpenPath, evalOpenLetter, evalDetLetter] using
    rankOne_permutation ι hq π h₀ hr hx y hy


variable (ι) (hq)

theorem kummer_run (y : Kˣ) :
    AutomatonRun ι hq (prepCol U y) [] {0, 1, y.val} 1 (transKummerVec K y) (1 / q) := by
  have m := ColumnModel.kummer (ι := ι) y false false
  rw [show maskVal K false false = 1 by ext; simp [maskVal], one_mul] at m
  exact .start m (torusL2_transKummerVec_sub_le hq y)

theorem initial_run (y : Kˣ) :
    AutomatonRun ι hq (prepCol U y) [[.mask true false]] {0, y.val} 2
      (movingTrace ι (initialColumn ι y)) (1 / q + (3 / q + 1 / q)) := by
  have p := initialColumn_stage ι hq y
  refine (kummer_run ι hq y).step (by simp [IsMaskPermWord]) (p.model le_rfl) ?_
  simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
    Matrix.mul_one]
  have hp := p.approx
  rw [rankOne_action hq] at hp
  refine (torusL2_step_sub_le (matOpNormLe_confTorusOp hq)
    (D *ᵥ (Real.sqrt (N / q) • transKummerVec K y)) _ _).trans (add_le_add hp ?_)
  rw [one_mul, ← Matrix.mulVec_sub]
  refine (torusL2_mulVec_le (matOpNormLe_maskMat K true false) _).trans ?_
  rw [one_mul, torusL2_sub_comm, ← show prepCol U y =
    Real.sqrt (N / q) • transKummerVec K y from funext (prepCol_confTorusOp hq y)]
  exact torusL2_transKummerVec_sub_le hq y

/-- The return is twisted by the first mask, so the double mask exits
through the second-mask transition. -/
theorem return_exit_run (y : Kˣ) (hy : y ≠ 1) :
    ∃ T z, AutomatonRun ι hq (prepCol U y)
      [[.mask true true], [], [.mask true false]] T 2 z
      (1 / q + (3 / q + 1 / q) + (3 / q + 3 / q) + (4 / q + Real.sqrt N / q + 1 / q)) := by
  let m := maskVal K true false * transKummerVec K y
  have c : AutomatonRun ι hq (prepCol U y) [[], [.mask true false]] {0, 1, y.val} 1 m
      (1 / q + (3 / q + 1 / q) + (3 / q + 3 / q)) := by
    refine (initial_run ι hq y).step (by simp [IsMaskPermWord]) (.kummer y true false) ?_
    simp only [List.map_nil, evalOpenPath, Matrix.one_mulVec]
    rw [torusL2_sub_comm]
    have h := conf_return_l2 hq y
    have he : prepCol (U * (U * D * U)) y = U *ᵥ prepCol (U * D * U) y := by
      funext x
      rw [prepCol, Matrix.mul_apply, Finset.mul_sum, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun z _ => by rw [prepCol]; ring
    rw [he] at h
    rw [torusL2_sub_comm]
    refine (torusL2_step_sub_le (matOpNormLe_confTorusOp hq)
      (prepCol (U * D * U) y) _ _).trans (add_le_add ?_ ?_)
    · rwa [torusL2_sub_comm]
    · rw [one_mul, torusL2_sub_comm]
      exact (initialColumn_stage ι hq y).approx
  apply c.advance (by simp [IsMaskPermWord])
  have he : maskMat K true true *ᵥ m = maskMat K false true *ᵥ transKummerVec K y := by
    funext x
    simp only [m, maskMat, Matrix.mulVec_diagonal, Pi.mul_apply, maskVal,
      ite_true, Bool.false_eq_true, ite_false, mul_one, one_mul]
    linear_combination ((quadraticChar K (1 - x) : ℝ) * transKummerVec K y x) *
      quadraticChar_mul_self_unit _ x.ne_zero
  simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
    Matrix.mul_one, he]
  exact (rankOne_masks ι hq y hy).2

/-- For a signed seed the explicit length bounds hold up to the first low rank.
No classification of a general low-rank Fourier output is assumed. -/
theorem signed_run_or_drop {ψ : AddChar K E} (hψ : ψ ≠ 1) (y : Kˣ) (hy : y ≠ 1)
    (hg : ∀ a ∈ gs, IsMaskPermWord a) :
    ∃ (pre rest : List (List DetLetter)) (a : K)
      (F : WeilSheaf K 2 (puncturedAffineLine K {0, 1, a})) (t : ℕ) (e : ℝ),
      gs = pre ++ rest ∧ SignedMovingChain ι hq hψ y rest {0, 1, a} F t e ∧
      t ≤ 2 * 3 ^ rest.length ∧ e ≤ movingChainError K rest.length ∧
      (t < 2 ∨ (pre = [] ∧ MovingState ι t
        (evalOpenPath K hq (chainPath rest) *ᵥ prepCol (U * D * U) y)
        (2 / Real.sqrt N + 3 / q + movingChainError K rest.length))) := by
  obtain ⟨pre, rest, a, F, t, e, he, _, c, ht, hd, hp, h⟩ :=
    signedLegendreDatum_chain_or_rank_drop ι hq hψ y hy gs hg
  refine ⟨pre, rest, a, F, t, e, he, c, ht, hd, ?_⟩
  rcases lt_or_ge t 2 with hl | hl
  · exact .inl hl
  exact .inr ⟨hp.resolve_right (not_lt.mpr hl), .rankGeTwo hl (F := F)
    ⟨c.profile.geom, c.profile.pure, c.profile.rank, h⟩⟩

end Runs

section Sliding

local notation "u" => OpenLetter.det DetLetter.confStep
local notation "d" => OpenLetter.det (DetLetter.mask true false)
local notation "j" => OpenLetter.det (DetLetter.perm permRj)
local notation "J" => permTorusMat K permRj

/-- Move a conference step across any sequence of Mellin letters and paired
first-mask inversions. A lone first mask does not commute with a conference step. -/
inductive SlidingGap : OpenPath → OpenPath → Prop
  | nil : SlidingGap [] []
  | mellin {g h : OpenPath} (a b : ℕ) : SlidingGap g h →
      SlidingGap (.mellin a b :: g) (.mellin b a :: h)
  | paired {g h : OpenPath} : SlidingGap g h → SlidingGap (d :: j :: g) (d :: j :: h)

variable {g h : OpenPath}

theorem SlidingGap.slide (hq : Fintype.card K % 4 = 1) (s : SlidingGap g h) :
    U * evalOpenPath K hq g = evalOpenPath K hq h * U := by
  induction s with
  | nil => simp [evalOpenPath]
  | mellin a b _ ih =>
    simp only [evalOpenPath, evalOpenLetter, ← Matrix.mul_assoc, conf_mul_mellinOp]
    rw [Matrix.mul_assoc, ih, Matrix.mul_assoc]
  | paired _ ih =>
    have he : U * D * J = D * J * U := by
      rw [Matrix.mul_assoc D J, permRj_conf_eq hq]
      simp only [← Matrix.mul_assoc, maskMat_d0_mul_self, Matrix.one_mul]
    simp only [evalOpenPath, evalOpenLetter, evalDetLetter, ← Matrix.mul_assoc, he]
    rw [Matrix.mul_assoc (D * J), ih]
    simp only [Matrix.mul_assoc]

theorem SlidingGap.cost (s : SlidingGap g h) :
    openPathNormBound g = openPathNormBound h ∧ wordComplexity g = wordComplexity h := by
  induction s with
  | nil => exact ⟨rfl, rfl⟩
  | mellin a b _ ih =>
    simp only [wordComplexity_cons, OpenLetter.complexity, ih.2]
    constructor
    · simp only [openPathNormBound, List.map_cons, List.prod_cons, openLetterNormBound]
      rw [mul_comm (↑(a + 1) : ℝ)]
      exact congrArg (_ * ·) ih.1
    · rw [add_comm (if 0 < a then a + 1 else 0)]
  | paired _ ih =>
    simpa [openPathNormBound, openLetterNormBound, wordComplexity_cons,
      OpenLetter.complexity] using ih

/-- A pair costs at most three times the original norm bound divided by q - 1.
Both contexts are unrestricted. -/
theorem SlidingGap.remove (hq : Fintype.card K % 4 = 1) (s : SlidingGap g h)
    (a b : OpenPath) :
    |openPathNormTrace K hq (a ++ [u] ++ g ++ [u] ++ b) -
      openPathNormTrace K hq (a ++ h ++ b)| ≤
        3 * openPathNormBound (a ++ [u] ++ g ++ [u] ++ b) / N := by
  have he : evalOpenPath K hq (a ++ [u] ++ g ++ [u] ++ b) =
      evalOpenPath K hq (a ++ h ++ [u, u] ++ b) := by
    simp only [evalOpenPath_append, evalOpenPath, evalOpenLetter, evalDetLetter,
      Matrix.mul_one, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (evalOpenPath K hq a) U, s.slide, ← Matrix.mul_assoc]
  unfold openPathNormTrace
  rw [he]
  have hb : openPathNormBound (a ++ [u] ++ g ++ [u] ++ b) =
      openPathNormBound (a ++ h) * openPathNormBound b := by
    have := s.cost.1
    simp only [openPathNormBound] at this
    simp [openPathNormBound, openLetterNormBound, this, mul_assoc]
  rw [hb, ← mul_assoc]
  have ht := abs_openPathNormTrace_drop_conf_sq_le hq (a ++ h) b
  rw [← card_units_real hq] at ht
  exact ht

/-- Iterate pair removals until a certified terminal is reached. -/
inductive PairReduction (P : OpenPath → Prop) : OpenPath → Prop
  | done {w : OpenPath} : P w → PairReduction P w
  | drop {g h : OpenPath} (a b : OpenPath) : SlidingGap g h →
      PairReduction P (a ++ h ++ b) → PairReduction P (a ++ [u] ++ g ++ [u] ++ b)

theorem openWordCancellationOn_pairReduction {P : OpenPath → Prop}
    (hp : OpenWordCancellationOn P) : OpenWordCancellationOn (PairReduction P) := by
  obtain ⟨C, L, hc, hl, ht⟩ := hp
  let B := max L 64
  have hB : 64 ≤ B := le_max_right _ _
  have hb : 1 ≤ B := by linarith
  refine ⟨C + 6, B, by positivity, hb, ?_⟩
  intro w hw F _ _ _ hq hchar
  induction hw with
  | done h =>
    refine (ht _ h F hq hchar).trans ?_
    have : L ≤ B := le_max_left _ _
    gcongr
    linarith
  | @drop g h a b s _ ih =>
    let x := a ++ [u] ++ g ++ [u] ++ b
    let y := a ++ h ++ b
    have he : wordComplexity x = wordComplexity y + 2 := by
      simp only [x, y, wordComplexity_append, wordComplexity_cons, wordComplexity_nil,
        OpenLetter.complexity, s.cost.2]
      omega
    have hd := (s.remove hq a b).trans (div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) (openPathNormBound_nonneg _)) (by positivity)
      (sqrt_card_le_card_units hq))
    have ht := abs_add_le (openPathNormTrace F hq x - openPathNormTrace F hq y)
      (openPathNormTrace F hq y)
    rw [sub_add_cancel] at ht
    refine ht.trans ((add_le_add hd ih).trans ?_)
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hn : openPathNormBound x ≤ B ^ wordComplexity x :=
      (openPathNormBound_le x).2.trans (by gcongr)
    have ht : 2 * B ^ wordComplexity y ≤ B ^ wordComplexity x := by
      rw [he, pow_add, mul_comm]
      gcongr
      nlinarith
    change 3 * openPathNormBound x + (C + 6) * B ^ wordComplexity y ≤
      (C + 6) * B ^ wordComplexity x
    nlinarith [show 0 ≤ B ^ wordComplexity y by positivity]


open AppendixAOrdinary Row5EvenInversionAndPureCovariantClosure

theorem mixed_pair_closure : OpenWordCancellationOn (RotClosure (PairReduction ClosedMixedPath)) :=
  openWordCancellationOn_rotClosure (openWordCancellationOn_pairReduction
    openWordCancellationOn_closedMixed)

def FirstAxis (w : OpenPath) : Prop :=
  w = [.mellin 1 0] ∨ w = [.mellin 0 1]

theorem axis_pair_closure : OpenWordCancellationOn (RotClosure (PairReduction FirstAxis)) := by
  apply openWordCancellationOn_rotClosure
  apply openWordCancellationOn_pairReduction
  refine ⟨1, 1, by norm_num, le_rfl, ?_⟩
  intro w hw F _ _ _ hq _
  rcases hw with rfl | rfl
  · rw [openPathNormTrace_mellin_one_zero hq, abs_zero]
    positivity
  · rw [openPathNormTrace_mellin_zero_one hq, abs_zero]
    positivity

theorem marginal_pair_closure (hm : Mellin.MellinMarginalStmt) :
    OpenWordCancellationOn (RotClosure (PairReduction IsMarginalMellinOnlyPath)) :=
  openWordCancellationOn_rotClosure (openWordCancellationOn_pairReduction
    (openWordCancellationOn_marginal hm))

def ReturnExit := RotClosure (PairReduction
  (fun w => IsClosedOrdinaryPath w ∨ IsEvenInversionCovPath w))

theorem openWordCancellationOn_returnExit : OpenWordCancellationOn ReturnExit :=
  openWordCancellationOn_rotClosure (openWordCancellationOn_pairReduction
    (openWordCancellationOn_or openWordCancellationOn_closedOrdinary
      openWordCancellationOn_evenInversionCov))

theorem return_exit (l : OpenLetter)
    (hl : (∃ i, l = .det (.mask i true)) ∨ (∃ π, π ≠ 1 ∧ l = .det (.perm π))) :
    ReturnExit [u, d, u, u, l, u] := by
  refine ⟨[u], [d, u, u, l, u], rfl, .drop [d] [l, u, u] .nil
    (.drop [d, l] [] .nil (.done ?_))⟩
  change IsClosedOrdinaryPath [d, l] ∨ IsEvenInversionCovPath [d, l]
  rcases hl with ⟨i, rfl⟩ | ⟨π, hπ, rfl⟩
  · right
    apply RotClosure.self
    refine ⟨[d, .det (.mask i true)], [], [], [], 0, rfl, .refl _, RotClosure.self ?_⟩
    exact ⟨[d, .det (.mask i true)], [], rfl, by
      simp [Row5OddInversionCovarianceClosure.IsDiagLetter], by simp, rfl,
      .inl ⟨rfl, .inl rfl⟩⟩
  · left
    apply RotClosure.self
    exact ⟨_, .refl _, RotClosure.self (.fixed (by simp [IsOrdinaryGap])
      (by simpa [netPerm] using hπ))⟩

open Row5CycleWitnessAndBalancedCovClosure Row5MellinCommutationCollapsePush

/-- Gather every Mellin letter to the left. The remaining deterministic word
retains all unpaired masks and inversions in their original order. -/
theorem gather_mellin (w : OpenPath)
    (hw : ∀ s ∈ w, SlideLetter s ∨ ∃ a b, s = .mellin a b) :
    ∃ m g : OpenPath, (∀ s ∈ m, ∃ a b, s = .mellin a b) ∧
      (∀ s ∈ g, SlideLetter s) ∧
      ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (hk : Fintype.card k % 4 = 1),
        evalOpenPath k hk w = evalOpenPath k hk (m ++ g) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], [], by simp, by simp, by intros; rfl⟩
  | append_singleton w s ih =>
    obtain ⟨m, g, hm, hg, he⟩ := ih fun t ht => hw t (by simp [ht])
    rcases hw s (by simp) with hs | ⟨a, b, rfl⟩
    · refine ⟨m, g ++ [s], hm, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact hg t ht
        · rwa [List.mem_singleton.mp ht]
      · intro k _ _ _ hk
        rw [evalOpenPath_append, he k hk, ← List.append_assoc,
          evalOpenPath_append k hk (m ++ g) [s]]
    · let p := slide g (a, b)
      refine ⟨m ++ [.mellin p.1 p.2], g, ?_, hg, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact hm t ht
        · exact ⟨_, _, List.mem_singleton.mp ht⟩
      · intro k _ _ _ hk
        rw [evalOpenPath_append, he k hk, evalOpenPath_append, evalOpenPath_append,
          evalOpenPath_append]
        simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one, Matrix.mul_assoc]
        rw [slide_mul hk g hg (a, b)]

end Sliding

section Returns

local notation "χ" => fun z : K => (quadraticChar K z : ℝ)
local notation "Cyc" => permTorusMat K (permRr * permRj)

private theorem reflected_kummer (hq : Fintype.card K % 4 = 1)
    (y : Kˣ) (hy : y ≠ 1) (x : Kˣ) (hx : x ≠ 1) :
    (R *ᵥ transKummerVec K y) x = transKummerVec K (reflectUnit y hy) x := by
  rw [Matrix.mulVec, dotProduct]
  simp only [permTorusMat_permRr_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (reflectUnit x hx) (fun z _ hz =>
    ite_eq_right fun e : (z : K) = 1 - x => hz (Units.ext e)) (by simp),
    ite_eq_left (show (reflectUnit x hx : K) = 1 - x from rfl)]
  simp only [transKummerVec, reflectUnit, Units.val_mk0]
  rw [Basic.quadraticChar_sub_comm hq (1 - (x : K)), show (y : K) - (1 - x) =
    x - (1 - (y : K)) by ring]

private theorem cross_factor : permTorusMat K permRx = Cyc * R := by
  ext x y
  by_cases hy : y = 1
  · subst y
    rw [Matrix.mul_apply, permTorusMat_apply, ite_eq_right (pgl2Act_permRx_one_ne x)]
    simp only [permTorusMat_apply, pgl2Act_permRr_one_ne, ite_false, mul_zero,
      Finset.sum_const_zero]
  rw [Matrix.mul_apply, sum_mul_permTorusMat_of_eq _ _ (pgl2Act_permRr_unit hy),
    permTorusMat_apply, permTorusMat_apply, show permRx = permRr * permRj * permRr by decide,
    pgl2Act_permPGL_mul, pgl2Act_permRr_unit hy]

/-- The cycle kills the missing point of the reflected input, so the cross
transition agrees exactly with the cycle at the reflected center. -/
theorem cross_kummer (hq : Fintype.card K % 4 = 1) (y : Kˣ) (hy : y ≠ 1) :
    permTorusMat K permRx *ᵥ transKummerVec K y =
      Cyc *ᵥ transKummerVec K (reflectUnit y hy) := by
  rw [cross_factor, ← Matrix.mulVec_mulVec]
  funext x
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z = 1
  · subst z
    have he : Cyc x 1 = 0 := by
      rw [permTorusMat_apply, pgl2Act_permPGL_mul, pgl2Act_permPGL_permRj (Units.ne_zero _),
        Units.val_one, inv_one, pgl2Act_permPGL_permRr, sub_self]
      simp [Ne.symm x.ne_zero]
    rw [he, zero_mul, zero_mul]
  rw [reflected_kummer hq y hy z hz]

theorem rankOne_cross [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
    (hq : Fintype.card K % 4 = 1) (y : Kˣ) (hy : y ≠ 1) :
    MovingState ι 2 (U *ᵥ (permTorusMat K permRx *ᵥ transKummerVec K y))
      (4 / q + Real.sqrt N / q + 1 / q) := by
  rw [cross_kummer hq y hy]
  exact (rankOne_rj ι hq _).onKummer hq (matOpNormLe_permTorusMat K _)

theorem identity_point (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    torusL2 (prepCol 1 y - U *ᵥ transKummerVec K y) ≤ 2 * Real.sqrt N / q + 1 / q := by
  refine (torusL2_step_sub_le (matOpNormLe_confTorusOp hq) (prepCol U y) _ _).trans
    (add_le_add ?_ ?_)
  · have he := rankOne_action hq (1 : Matrix Kˣ Kˣ ℝ) y
    rw [Matrix.mul_one, Matrix.one_mulVec, ← show prepCol U y =
      Real.sqrt (N / q) • transKummerVec K y from funext (prepCol_confTorusOp hq y)] at he
    rw [← he]
    apply torusL2_le_of_abs_le
    intro x
    rw [Pi.sub_apply, prepCol, prepCol, Matrix.one_apply, conf_square_apply hq,
      ← mul_sub, sub_sub_cancel, abs_mul, abs_div, Nat.abs_cast, abs_of_nonneg
        (Real.sqrt_nonneg _), ← mul_div_assoc, mul_comm 2]
    have h (t : Kˣ) := Paley.FreeProb.Row5FiniteFieldChart.abs_quadraticChar_le_one (t : K)
    gcongr
    exact (abs_add_le _ _).trans (by
      rw [abs_one, abs_mul]
      linarith [mul_le_mul (h x) (h y) (abs_nonneg _) zero_le_one])
  rw [one_mul, torusL2_sub_comm]
  exact torusL2_transKummerVec_sub_le hq y

theorem reflection_point (hq : Fintype.card K % 4 = 1) (y : Kˣ) (hy : y ≠ 1) :
    torusL2 (prepCol 1 (reflectUnit y hy) - U *ᵥ (R *ᵥ transKummerVec K y)) ≤
      2 * Real.sqrt N / q + 1 / q + 1 / Real.sqrt N := by
  refine (torusL2_step_sub_le (matOpNormLe_confTorusOp hq)
    (transKummerVec K (reflectUnit y hy)) _ _).trans (add_le_add (identity_point hq _) ?_)
  rw [one_mul]
  refine (torusL2_le_of_eq_zero_off 1 (fun x hx => by
    rw [Pi.sub_apply, reflected_kummer hq y hy x hx, sub_self])).trans ?_
  have he : (R *ᵥ transKummerVec K y) 1 = 0 := by
    simp [Matrix.mulVec, dotProduct, permTorusMat_permRr_apply, Units.ne_zero]
  rw [Pi.sub_apply, he, sub_zero]
  exact div_le_div_of_nonneg_right
    (Paley.FreeProb.Row5FiniteFieldChart.abs_quadraticChar_le_one _) (by positivity)

end Returns


section Endpoints

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {hq : Fintype.card K % 4 = 1}
  {gs : List (List DetLetter)} {S : Finset K} {r : ℕ} {v w : Kˣ → ℝ} {ε : ℝ}

/-- All six choices act on an untwisted Kummer model. Rank zero here
denotes a point return, not a small column. -/
theorem AutomatonRun.perm_cases {y : Kˣ} (hy : y ≠ 1)
    (c : AutomatonRun ι hq v gs S 1 (transKummerVec K y) ε) (π : Equiv.Perm (Fin 3)) :
    let t := if π = 1 ∨ π = permRr then 0 else 2
    let cost := if π = 1 then 2 * Real.sqrt N / q + 1 / q
      else if π = permRr then 2 * Real.sqrt N / q + 1 / q + 1 / Real.sqrt N
      else (if π = permRj then 4 / q else 4 / q + Real.sqrt N / q) + 1 / q
    ∃ T z, AutomatonRun ι hq v ([.perm π] :: gs) T t z (ε + cost) := by
  dsimp only
  by_cases h : π = 1
  · subst π
    simp only [true_or, ite_true]
    refine ⟨_, _, c.step (by simp [IsMaskPermWord]) (.point y) ?_⟩
    simpa [evalOpenPath, evalOpenLetter, evalDetLetter, permTorusMat_one_eq] using
      identity_point hq y
  rw [ite_eq_right h]
  by_cases hr : π = permRr
  · rw [ite_eq_left (.inr hr), ite_eq_left hr, hr]
    refine ⟨_, _, c.step (by simp [IsMaskPermWord]) (.point (reflectUnit y hy)) ?_⟩
    simpa [evalOpenPath, evalOpenLetter, evalDetLetter] using reflection_point hq y hy
  rw [ite_eq_right (not_or.mpr ⟨h, hr⟩), ite_eq_right hr]
  by_cases hx : π = permRx
  · subst π
    rw [ite_eq_right (show permRx ≠ permRj by decide)]
    apply c.advance (by simp [IsMaskPermWord])
    simpa [evalOpenPath, evalOpenLetter, evalDetLetter] using rankOne_cross ι hq y hy
  exact c.permutation hy π h hr hx

theorem AutomatonRun.restart {y : Kˣ}
    (c : AutomatonRun ι hq v gs S 0 (prepCol 1 y) ε) :
    AutomatonRun ι hq v ([] :: gs) {0, 1, y.val} 1 (transKummerVec K y) (ε + 1 / q) := by
  have m := ColumnModel.kummer (ι := ι) y false false
  rw [show maskVal K false false = 1 by ext; simp [maskVal], one_mul] at m
  refine c.step (by simp [IsMaskPermWord]) m ?_
  have he : U *ᵥ prepCol 1 y = prepCol U y := by
    funext x
    simp [Matrix.mulVec, dotProduct, prepCol, Matrix.one_apply, mul_comm]
  simpa [evalOpenPath, he] using torusL2_transKummerVec_sub_le hq y

theorem AutomatonRun.stage (c : AutomatonRun ι hq v gs S r w ε) (hr : 2 ≤ r) :
    ∃ F : WeilSheaf K 2 (puncturedAffineLine K S), movingTrace ι F = w ∧
      MovingStage ι F r (evalOpenPath K hq (chainPath gs) *ᵥ v) ε := by
  obtain ⟨m, h⟩ := c.sound
  cases m with
  | zero | point | kummer => omega
  | @higher _ F _ _ p => exact ⟨F, rfl, p.geom, p.pure, p.rank, h⟩

/-- A run can be paired against the first conference row after any number
of steps. The Betti bound is on the common open and remains an input. -/
theorem AutomatonRun.pair {y : Kˣ} {C : ℝ} (c : AutomatonRun ι hq v gs S r w ε)
    (hr : 2 ≤ r)
    (hb : ∀ (F : WeilSheaf K 2 (puncturedAffineLine K S)), movingTrace ι F = w →
      ∀ p : MovingStage ι F r (evalOpenPath K hq (chainPath gs) *ᵥ v) ε,
      let A := cutColumn (kummerStart y) (kummerStart_stage ι hq y).geom.1
        (show _ ⊆ _ ∪ S from Finset.subset_union_left)
      let B := cutColumn F p.geom.1
        (show _ ⊆ ({0, (y : K)} : Finset K) ∪ _ from Finset.subset_union_right)
      ∃ (ha : A.IsLisse) (h : B.IsLisse), movingBetti A B ha h * Real.sqrt q / N ≤ C) :
    PairExit ι (prepCol Uᵀ y) (evalOpenPath K hq (chainPath gs) *ᵥ v) (1 / q) ε C := by
  obtain ⟨F, he, p⟩ := c.stage hr
  rw [confTorusOp_transpose hq]
  exact .geometric (kummerStart_stage ι hq y) p (by simp) (by omega) (hb F he p)

/-- A genuinely small prepared column stays small through any further gaps. -/
theorem AutomatonRun.small_step (c : AutomatonRun ι hq v gs S 0 0 ε)
    {g : List DetLetter} (hg : IsMaskPermWord g) :
    AutomatonRun ι hq v (g :: gs) ∅ 0 0 ε := by
  simpa only [add_zero] using c.step hg .zero
    (δ := 0) (by simp [torusL2, torusL2Sq])

end Endpoints

end Paley.Arithmetic.AppendixAColumnL2
