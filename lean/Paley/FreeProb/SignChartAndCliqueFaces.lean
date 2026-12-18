/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.LegendreHasse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic

/-!
# Sign projection and the five faces of a clique

The algebraic reductions in the chart lemma and the finite sampling identities of the
five faces theorem. All frame traces are divided by the dimension of the local chart.

* `normTrace_word_opB0_sub_le` uses the scalar and rank-one decomposition of the error.
* `signProj_normalized_trace_le` takes the bounds on the five twisted traces as input.
* `cliqueFrame_vertex`, `cliqueFrame_edge` and `cliqueFrame_markedPair` evaluate the three
 frame pairings on ordered samples without replacement. This sampling accounts for the
 diagonal correction in `fiveFaceAvg_pair_nonneg`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb

open Quartet Spectral MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

section Words

variable {ι : Type*} [Fintype ι]

/-- Normalized real trace. -/
def normTrace (A : Matrix ι ι ℝ) : ℝ := A.trace / Fintype.card ι

variable [Nonempty ι] [DecidableEq ι]

private lemma frobenius_step (D W : Matrix ι ι ℝ) :
    |normTrace (D * W)| ≤ ‖W‖ * Real.sqrt (normTrace (Dᵀ * D)) := by
  have hn : 0 < (Fintype.card ι : ℝ) := by positivity
  have hd : (Dᵀ * D).trace = (open scoped Matrix.Norms.Frobenius in ‖D‖) ^ 2 := by
    rw [Matrix.trace_mul_comm]
    simpa using (Matrix.frobenius_norm_sq_eq_trace D).symm
  have hd0 : 0 ≤ (open scoped Matrix.Norms.Frobenius in ‖D‖) :=
    open scoped Matrix.Norms.Frobenius in norm_nonneg D
  have h := (Matrix.norm_trace_mul_le_frobenius_norm D W).trans
    (mul_le_mul_of_nonneg_left W.frobenius_norm_le_sqrt_card_right_mul_l2_opNorm
      hd0)
  rw [normTrace, abs_div, abs_of_pos hn, ← Real.norm_eq_abs, normTrace, hd,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hd0]
  refine (div_le_div_of_nonneg_right h hn.le).trans (le_of_eq ?_)
  have hs := Real.sqrt_pos.mpr hn
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring

private lemma word_norm {M : ℝ} (A : List (Matrix ι ι ℝ))
    (h : ∀ a ∈ A, ‖a‖ ≤ M) : ‖A.prod‖ ≤ M ^ A.length := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact (norm_mul_le _ _).trans
      (mul_le_mul (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
        (norm_nonneg _) ((norm_nonneg _).trans (h a (by simp))))

/-- At each position either the letter stays fixed or it changes from `G` to `G'`. -/
def Replaces (G G' : Matrix ι ι ℝ) (A B : List (Matrix ι ι ℝ)) : Prop :=
  List.Forall₂ (fun a b => a = b ∨ a = G ∧ b = G') A B

private lemma telescope {G G' : Matrix ι ι ℝ} {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (step : ∀ W, |normTrace ((G - G') * W)| ≤ ‖W‖ * δ)
    {A B : List (Matrix ι ι ℝ)} (h : Replaces G G' A B)
    (ha : ∀ a ∈ A, ‖a‖ ≤ M) (hb : ∀ b ∈ B, ‖b‖ ≤ M) (Z : Matrix ι ι ℝ) :
    |normTrace (A.prod * Z) - normTrace (B.prod * Z)| ≤
      A.length * M ^ (A.length - 1) * δ * ‖Z‖ := by
  unfold Replaces at h
  induction h generalizing Z with
  | nil => simp
  | @cons a b A B hab _ ih =>
    have hA := fun x hx => ha x (List.mem_cons_of_mem a hx)
    have hB := fun x hx => hb x (List.mem_cons_of_mem b hx)
    have h₁ : |normTrace (a * (A.prod * Z)) - normTrace (b * (A.prod * Z))| ≤
        M ^ A.length * ‖Z‖ * δ := by
      rcases hab with rfl | ⟨rfl, rfl⟩
      · rw [sub_self, abs_zero]
        positivity
      · rw [normTrace, normTrace, ← sub_div, ← Matrix.trace_sub, ← sub_mul]
        exact (step _).trans (mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (word_norm A hA) (norm_nonneg _))) hδ)
    have h₂ := (ih hA hB (Z * b)).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb b (by simp)) (norm_nonneg _)))
      (by positivity))
    have cyc (Y : Matrix ι ι ℝ) : normTrace (b * (Y * Z)) = normTrace (Y * (Z * b)) := by
      rw [normTrace, Matrix.trace_mul_comm, Matrix.mul_assoc, normTrace]
    rw [List.prod_cons, List.prod_cons, Matrix.mul_assoc, Matrix.mul_assoc b,
      List.length_cons, Nat.add_sub_cancel]
    refine (abs_sub_le _ (normTrace (b * (A.prod * Z))) _).trans ?_
    rw [cyc, cyc]
    rw [cyc] at h₁
    refine (add_le_add h₁ h₂).trans (le_of_eq ?_)
    cases A.length <;> simp [pow_succ] <;> ring

/-- Frobenius perturbation estimate for words in arbitrary real matrices. -/
theorem normTrace_word_sub_le {G G' : Matrix ι ι ℝ} {M : ℝ} (hM : 0 ≤ M)
    {A B : List (Matrix ι ι ℝ)} (h : Replaces G G' A B)
    (ha : ∀ a ∈ A, ‖a‖ ≤ M) (hb : ∀ b ∈ B, ‖b‖ ≤ M) :
    |normTrace A.prod - normTrace B.prod| ≤
      A.length * M ^ (A.length - 1) * Real.sqrt (normTrace ((G - G')ᵀ * (G - G'))) := by
  simpa using telescope hM (Real.sqrt_nonneg _) (frobenius_step _) h ha hb 1

private lemma trace_bound (W : Matrix ι ι ℝ) : |normTrace W| ≤ ‖W‖ := by
  rw [normTrace, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity), mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (show |W i i| ≤ ‖W‖ by simpa using W.norm_apply_le_l2_opNorm i i))

private lemma ones_bound (W : Matrix ι ι ℝ) :
    |normTrace (Matrix.of (fun _ _ : ι => (1 : ℝ)) * W)| ≤ ‖W‖ := by
  let x := (EuclideanSpace.equiv ι ℝ).symm (fun _ => 1)
  have h := W.l2_opNorm_mulVec x
  have h' : Real.sqrt (∑ i, (∑ j, W i j) ^ 2) ≤ ‖W‖ * Real.sqrt (Fintype.card ι) := by
    simpa [EuclideanSpace.norm_eq, x, Matrix.mulVec, dotProduct] using h
  have hc := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : ι => (1 : ℝ)) (fun i => ∑ j, W i j))
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at hc
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hc
  rw [normTrace, Matrix.trace_mul_comm, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, mul_one]
  refine hc.trans ((mul_le_mul_of_nonneg_left h' (by positivity)).trans (le_of_eq ?_))
  rw [mul_left_comm, Real.mul_self_sqrt (by positivity)]

end Words

section Chart

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private lemma chart_size (hq : Fintype.card K % 4 = 1) :
    4 * ((localSet K).card : ℝ) + 5 = Fintype.card K := by
  have h := four_mul_card_localSet hq
  have h5 := Basic.card_ge_five_of_card_mod_four hq
  exact_mod_cast (show 4 * (localSet K).card + 5 = Fintype.card K by omega)

/-- The replacement error is a scalar plus a rank-one term. -/
theorem opB0_sub_centered_sq (hq : Fintype.card K % 4 = 1) :
    opB0 K - (localX K ^ 2 - (1 / 4 : ℝ) • 1) =
      (3 / (4 * Fintype.card K : ℝ)) • (1 : Matrix (localSet K) (localSet K) ℝ) +
      (3 / (2 * Fintype.card K : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ)) := by
  have hc := chart_size hq
  have hd : (((localSet K).card : ℝ) - 1) / Fintype.card K =
      1 / 4 - 9 / (4 * Fintype.card K : ℝ) := by
    have hp : 0 < (Fintype.card K : ℝ) := by positivity
    field_simp
    linarith
  rw [sq, localX_sq_eq_bzero hq, hd, smul_sub, sub_smul]
  have he : (9 / (4 * Fintype.card K : ℝ)) =
      3 / (4 * Fintype.card K : ℝ) + 3 / (2 * Fintype.card K : ℝ) := by ring
  rw [he, add_smul]
  abel

/-- The normalized Frobenius error alone decays only as the inverse square root of q. -/
theorem opB0_centered_sq_L2 (hq : Fintype.card K % 4 = 1) (hD : 0 < (localSet K).card) :
    Real.sqrt (normTrace ((opB0 K - (localX K ^ 2 - (1 / 4 : ℝ) • 1)) ^ 2)) =
      3 / (4 * Real.sqrt (Fintype.card K : ℝ)) := by
  let J := Matrix.of (fun _ _ : localSet K => (1 : ℝ))
  have ht : J.trace = ((localSet K).card : ℝ) := by
    simp [J, Matrix.trace]
  have hj : (J * J).trace = ((localSet K).card : ℝ) ^ 2 := by
    simp [J, Matrix.trace, Matrix.mul_apply, sq]
  have hd : (0 : ℝ) < (localSet K).card := by exact_mod_cast hD
  have hp : (0 : ℝ) < Fintype.card K := by positivity
  have hc := chart_size hq
  rw [opB0_sub_centered_sq hq, sq, add_mul, mul_add, mul_add, normTrace]
  unfold J at ht hj
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_coe, ht, hj]
  apply (Real.sqrt_eq_iff_eq_sq _ (by positivity)).mpr
  · rw [div_pow, mul_pow, Real.sq_sqrt hp.le]
    field_simp
    linarith
  · positivity

/-- A single replacement costs at most `9/(4q)` times the norm of the cyclic remainder. -/
theorem normTrace_opB0_step (hq : Fintype.card K % 4 = 1)
    (W : Matrix (localSet K) (localSet K) ℝ) :
    |normTrace ((opB0 K - (localX K ^ 2 - (1 / 4 : ℝ) • 1)) * W)| ≤
      ‖W‖ * (9 / (4 * Fintype.card K : ℝ)) := by
  cases isEmpty_or_nonempty (localSet K) with
  | inl h =>
    simp only [normTrace, Fintype.card_eq_zero, Nat.cast_zero, div_zero, abs_zero]
    positivity
  | inr h =>
    rw [opB0_sub_centered_sq hq, add_mul, Matrix.smul_mul, one_mul, Matrix.smul_mul,
      normTrace, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, add_div, mul_div_assoc, mul_div_assoc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 / (4 * Fintype.card K : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ 3 / (2 * Fintype.card K : ℝ))]
    refine (add_le_add (mul_le_mul_of_nonneg_left (trace_bound W) (by positivity))
      (mul_le_mul_of_nonneg_left (ones_bound W) (by positivity))).trans (le_of_eq ?_)
    ring

/-- The chart replacement in any bounded word, including the empty word. -/
theorem normTrace_word_opB0_sub_le (hq : Fintype.card K % 4 = 1) {M : ℝ} (hM : 0 ≤ M)
    {A B : List (Matrix (localSet K) (localSet K) ℝ)}
    (h : Replaces (opB0 K) (localX K ^ 2 - (1 / 4 : ℝ) • 1) A B)
    (ha : ∀ a ∈ A, ‖a‖ ≤ M) (hb : ∀ b ∈ B, ‖b‖ ≤ M) :
    |normTrace A.prod - normTrace B.prod| ≤
      A.length * M ^ (A.length - 1) * (9 / (4 * Fintype.card K : ℝ)) := by
  cases isEmpty_or_nonempty (localSet K) with
  | inl hD =>
    simp only [normTrace, Fintype.card_eq_zero, Nat.cast_zero, div_zero, sub_zero, abs_zero]
    positivity
  | inr hD =>
    simpa using telescope hM (by positivity) (normTrace_opB0_step hq) h ha hb 1

/-- The identity contribution and the five twisted traces. -/
theorem signProj_trace_cancel (W : Matrix (localSet K) (localSet K) ℝ) :
    (signProj K * W).trace = 1 / 6 * W.trace + 1 / 6 *
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))).erase 1,
        ((Equiv.Perm.sign π : ℤ) : ℝ) * (permMat K π * W).trace := by
  have he : permMat K 1 = 1 := by
    ext i j
    simp only [permMat, Matrix.of_apply, permPGL_one, pgl2Act_one, Option.some.injEq,
      Matrix.one_apply, ← Subtype.ext_iff, eq_comm]
  rw [signProj, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  simp [he, Matrix.trace_smul]
  ring

/-- The off-identity contributions have total absolute weight `5/6`. -/
theorem signProj_trace_error (W : Matrix (localSet K) (localSet K) ℝ) {ε : ℝ}
    (h : ∀ π : Equiv.Perm (Fin 3), π ≠ 1 →
      |(permMat K π * W).trace / (localSet K).card| ≤ ε) :
    |(signProj K * W).trace / (localSet K).card - 1 / 6 * (W.trace / (localSet K).card)| ≤
      5 / 6 * ε := by
  rw [signProj_trace_cancel, add_div, mul_div_assoc, add_sub_cancel_left, mul_div_assoc,
    Finset.sum_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  let T := (Finset.univ : Finset (Equiv.Perm (Fin 3))).erase 1
  have hc : T.card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
    rfl
  have hs : ∑ π ∈ T, |((Equiv.Perm.sign π : ℤ) : ℝ) * (permMat K π * W).trace /
      (localSet K).card| ≤ ∑ _π ∈ T, ε := by
    refine Finset.sum_le_sum fun π hπ => ?_
    rw [mul_div_assoc, abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with he | he <;>
      simpa [he] using h π (Finset.ne_of_mem_erase hπ)
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hs)
    (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans (le_of_eq ?_)
  rw [Finset.sum_const, hc, nsmul_eq_mul]
  norm_num
  ring

/-- The same estimate for the empty word controls the normalizing denominator. -/
theorem signProj_relative_dimension (hD : 0 < (localSet K).card) {ε : ℝ}
    (h : ∀ π : Equiv.Perm (Fin 3), π ≠ 1 → |(permMat K π).trace / (localSet K).card| ≤ ε) :
    |(signProj K).trace / (localSet K).card - 1 / 6| ≤ 5 / 6 * ε := by
  have hn : ((localSet K).card : ℝ) ≠ 0 := by positivity
  have h' := signProj_trace_error (K := K) 1 (ε := ε) (by simpa using h)
  simpa [Matrix.trace_one, hn] using h'

private lemma ratio_bound {a b p n ε : ℝ} (hp : 0 < p) (hn : 0 < n)
    (h : |a / n - 1 / 6 * (b / n)| ≤ 5 / 6 * ε) :
    |a / p - b / n| ≤ (5 / 6 * ε + |p / n - 1 / 6| * |b / n|) / (p / n) := by
  rw [le_div_iff₀ (div_pos hp hn)]
  nth_rw 1 [← abs_of_pos (div_pos hp hn)]
  rw [← abs_mul]
  rw [show (a / p - b / n) * (p / n) =
    (a / n - 1 / 6 * (b / n)) - (p / n - 1 / 6) * (b / n) by field_simp; ring]
  refine (abs_sub _ _).trans (add_le_add h ?_)
  rw [abs_mul]

/-- Divide by the sign dimension. The denominator is its exact relative size. -/
theorem signProj_normalized_trace_le (W : Matrix (localSet K) (localSet K) ℝ)
    (hp : 0 < (signProj K).trace) {ε : ℝ}
    (h : ∀ π : Equiv.Perm (Fin 3), π ≠ 1 →
      |(permMat K π * W).trace / (localSet K).card| ≤ ε) :
    |(signProj K * W).trace / (signProj K).trace - W.trace / (localSet K).card| ≤
      (5 / 6 * ε + |(signProj K).trace / (localSet K).card - 1 / 6| *
        |W.trace / (localSet K).card|) / ((signProj K).trace / (localSet K).card) := by
  have hn : (0 : ℝ) < (localSet K).card := by
    by_contra! hz
    have he : (localSet K).card = 0 := by exact_mod_cast le_antisymm hz (by positivity)
    have : IsEmpty (localSet K) := Fintype.card_eq_zero_iff.mp (by simpa using he)
    simp at hp
  apply ratio_bound hp hn
  exact signProj_trace_error W h

end Chart

section Sampling

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Ordered samples without replacement. -/
def orderedFiveTuples (S : Finset α) : Finset (Fin 5 → α) :=
  Finset.univ.filter fun u => Function.Injective u ∧ ∀ i, u i ∈ S

theorem mem_orderedFiveTuples {S : Finset α} {u : Fin 5 → α} :
    u ∈ orderedFiveTuples S ↔ Function.Injective u ∧ ∀ i, u i ∈ S := by
  simp [orderedFiveTuples]

private def rest (S : Finset α) (t : α × α × α) : Finset α :=
  S \ {t.1, t.2.1, t.2.2}

omit [Fintype α] in
private lemma card_rest {S : Finset α} {t : α × α × α} (ht : t ∈ orderedTriples S) :
    (rest S t).card = S.card - 3 := by
  simp only [orderedTriples, Finset.mem_filter, Finset.mem_product] at ht
  have hsub : ({t.1, t.2.1, t.2.2} : Finset α) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ht.1.1
    · exact ht.1.2.1
    · exact ht.1.2.2
  rw [rest, Finset.card_sdiff_of_subset hsub,
    Finset.card_insert_of_notMem (by simp [ht.2.1, ht.2.2.1]),
    Finset.card_insert_of_notMem (by simp [ht.2.2.2]), Finset.card_singleton]

-- The first face keeps the row vertex, the second keeps the column vertex.
private def pack (t : α × α × α) (p : α × α) : Fin 5 → α :=
  ![p.2, p.1, t.1, t.2.1, t.2.2]

private lemma pack_mem (S : Finset α) (t : α × α × α) (p : α × α) :
    pack t p ∈ orderedFiveTuples S ↔ t ∈ orderedTriples S ∧ p ∈ (rest S t).offDiag := by
  have hl : List.ofFn (pack t p) = [p.2, p.1, t.1, t.2.1, t.2.2] := by
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  rw [mem_orderedFiveTuples, ← List.nodup_ofFn, hl]
  simp [orderedTriples, rest, Fin.forall_fin_succ, pack, ne_comm]
  tauto

omit [Fintype α] [DecidableEq α] in
private lemma unpack (u : Fin 5 → α) :
    pack (u 2, u 3, u 4) (u 1, u 0) = u := by
  funext i
  fin_cases i <;> rfl

private lemma sample_sum {R : Type*} [AddCommMonoid R] (S : Finset α)
    (F : (Fin 5 → α) → R) :
    ∑ u ∈ orderedFiveTuples S, F u =
      ∑ t ∈ orderedTriples S, ∑ p ∈ (rest S t).offDiag, F (pack t p) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun z _ => pack z.1 z.2)
    (fun u _ => ⟨(u 2, u 3, u 4), (u 1, u 0)⟩) ?_ ?_ (fun _ _ => rfl)
    (fun u _ => unpack u) (fun _ _ => rfl)
  · exact fun z hz => (pack_mem _ _ _).mpr (Finset.mem_sigma.mp hz)
  · intro u hu
    rw [Finset.mem_sigma, ← pack_mem, unpack]
    exact hu

private theorem count_samples (S : Finset α) :
    (orderedFiveTuples S).card = (orderedTriples S).card * ((S.card - 3) * (S.card - 4)) := by
  have h := sample_sum S (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [h]
  have hc (t) (ht : t ∈ orderedTriples S) :
      (rest S t).offDiag.card = (S.card - 3) * (S.card - 4) := by
    rw [Finset.offDiag_card, card_rest ht, ← Nat.mul_sub_one]
    rfl
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]

theorem card_orderedFiveTuples (S : Finset α) :
    (orderedFiveTuples S).card =
      S.card * (S.card - 1) * (S.card - 2) * (S.card - 3) * (S.card - 4) := by
  rw [count_samples, card_orderedTriples]
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
  ring

theorem orderedFiveTuples_nonempty {S : Finset α} (hn : 5 ≤ S.card) :
    (orderedFiveTuples S).Nonempty := by
  rw [← Finset.card_pos, count_samples, card_orderedTriples]
  exact Nat.mul_pos (Nat.descFactorial_pos.mpr (by omega)) (Nat.mul_pos (by omega) (by omega))

end Sampling

section Faces

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

/-- Reordering all four arguments leaves the quartet unchanged. -/
theorem quartetV_perm (u : Fin 4 → Option K) (π : Equiv.Perm (Fin 4)) :
    quartetV K (u (π 0)) (u (π 1)) (u (π 2)) (u (π 3)) =
      quartetV K (u 0) (u 1) (u 2) (u 3) := by
  unfold quartetV
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  simpa only [Fin.prod_univ_four] using
    (Equiv.prod_comp π (fun i => projConfR K (u i) z))

/-- The product omits the indicated coordinate, even for a tuple with repetitions. -/
def fiveFaces (u : Fin 5 → Option K) (i : Fin 5) : ℝ :=
  (1 / Real.sqrt (Fintype.card K : ℝ)) *
    ∑ z : Option K, ∏ j, if j = i then 1 else projConfR K (u j) z

/-- Deleting index `i` in increasing order gives exactly the original quartet operator. -/
theorem fiveFaces_eq_quartetV (u : Fin 5 → Option K) (i : Fin 5) :
    fiveFaces K u i = quartetV K (u (i.succAbove 0)) (u (i.succAbove 1))
      (u (i.succAbove 2)) (u (i.succAbove 3)) := by
  unfold fiveFaces quartetV
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fin.prod_univ_succAbove _ i]
  simp [Fin.succAbove_ne, Fin.prod_univ_four]

theorem fiveFaces_perm (u : Fin 5 → Option K) (π : Equiv.Perm (Fin 5)) :
    fiveFaces K (u ∘ π) = fiveFaces K u ∘ π := by
  funext i
  simp only [Function.comp_apply, fiveFaces]
  congr 1
  refine Finset.sum_congr rfl fun z _ => Fintype.prod_equiv π _ _ fun j => ?_
  simp

private def marked {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (t : Option K × Option K × Option K) (u : Option K) : ℝ :=
  quartetV K t.1 t.2.1 t.2.2 u

private lemma faces_pack (t : Option K × Option K × Option K) (p : Option K × Option K) :
    fiveFaces K (pack t p) =
      ![marked t p.1, marked t p.2,
        quartetV K t.2.1 t.2.2 p.1 p.2, quartetV K t.1 t.2.2 p.1 p.2,
        quartetV K t.1 t.2.1 p.1 p.2] := by
  funext i
  fin_cases i <;> simp [fiveFaces, Fin.prod_univ_five, pack, marked, quartetV, mul_comm,
    mul_left_comm, mul_assoc]

/-- Uniform average of a test on the five faces. -/
def fiveFaceAvg (S : Finset (Option K)) (φ : (Fin 5 → ℝ) → ℝ) : ℝ :=
  ((orderedFiveTuples S).card : ℝ)⁻¹ * ∑ u ∈ orderedFiveTuples S, φ (fiveFaces K u)

private theorem faces_sum_perm {R : Type*} [AddCommMonoid R] (S : Finset (Option K))
    (π : Equiv.Perm (Fin 5)) (φ : (Fin 5 → ℝ) → R) :
    ∑ u ∈ orderedFiveTuples S, φ (fiveFaces K u ∘ π) =
      ∑ u ∈ orderedFiveTuples S, φ (fiveFaces K u) := by
  have hm (u) (hu : u ∈ orderedFiveTuples S) (σ : Equiv.Perm (Fin 5)) :
      u ∘ σ ∈ orderedFiveTuples S := by
    obtain ⟨hinj, hs⟩ := mem_orderedFiveTuples.mp hu
    exact mem_orderedFiveTuples.mpr ⟨hinj.comp σ.injective, fun i => hs (σ i)⟩
  refine Finset.sum_bij' (fun u _ => u ∘ π) (fun u _ => u ∘ π.symm)
    (fun u hu => hm u hu _) (fun u hu => hm u hu _) ?_ ?_ ?_
  · intro u _
    funext i
    simp
  · intro u _
    funext i
    simp
  · intro u _
    rw [fiveFaces_perm]

theorem fiveFaceAvg_perm (S : Finset (Option K)) (π : Equiv.Perm (Fin 5))
    (φ : (Fin 5 → ℝ) → ℝ) :
    fiveFaceAvg K S (fun v => φ (v ∘ π)) = fiveFaceAvg K S φ := by
  unfold fiveFaceAvg
  rw [faces_sum_perm]

open scoped ENNReal

/-- The empirical law, with each ordered sample contributing one atom. -/
def fiveFaceMeasure (S : Finset (Option K)) : Measure (Fin 5 → ℝ) :=
  ((orderedFiveTuples S).card : ℝ≥0∞)⁻¹ •
    ∑ u ∈ orderedFiveTuples S, Measure.dirac (fiveFaces K u)

/-- The common one-face marginal. -/
def oneFaceMeasure (S : Finset (Option K)) : Measure ℝ :=
  (fiveFaceMeasure K S).map (fun v => v 0)

theorem fiveFaceMeasure_probability (S : Finset (Option K)) (hn : 5 ≤ S.card) :
    IsProbabilityMeasure (fiveFaceMeasure K S) := by
  have hc := (Finset.card_pos.mpr (orderedFiveTuples_nonempty hn)).ne'
  constructor
  simp [fiveFaceMeasure, ENNReal.inv_mul_cancel, hc]

theorem oneFaceMeasure_probability (S : Finset (Option K)) (hn : 5 ≤ S.card) :
    IsProbabilityMeasure (oneFaceMeasure K S) := by
  have := fiveFaceMeasure_probability K S hn
  constructor
  rw [oneFaceMeasure, Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ]
  simp

theorem integral_fiveFaceMeasure (S : Finset (Option K)) (φ : (Fin 5 → ℝ) → ℝ) :
    ∫ v, φ v ∂fiveFaceMeasure K S = fiveFaceAvg K S φ := by
  rw [fiveFaceMeasure, integral_smul_measure, integral_finsetSum_measure
    (fun _ _ => integrable_dirac (by simp))]
  simp [fiveFaceAvg]

theorem integral_oneFaceMeasure (S : Finset (Option K)) (f : ℝ → ℝ) :
    ∫ x, f x ∂oneFaceMeasure K S = fiveFaceAvg K S (fun v => f (v 0)) := by
  have hm : Measurable (fun v : Fin 5 → ℝ => v 0) := measurable_pi_apply 0
  rw [oneFaceMeasure, fiveFaceMeasure, Measure.map_smul _ hm.aemeasurable,
    Measure.map_finset_sum hm.aemeasurable]
  simp only [Measure.map_dirac]
  rw [integral_smul_measure, integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp [fiveFaceAvg]

/-- The full permutation identity holds as an equality of measures. -/
theorem fiveFaceMeasure_perm (S : Finset (Option K)) (π : Equiv.Perm (Fin 5)) :
    (fiveFaceMeasure K S).map (fun v => v ∘ π) = fiveFaceMeasure K S := by
  have hm : Measurable (fun v : Fin 5 → ℝ => v ∘ π) :=
    Measurable.of_eval fun i => measurable_pi_apply (π i)
  rw [fiveFaceMeasure, Measure.map_smul _ hm.aemeasurable,
    Measure.map_finset_sum hm.aemeasurable]
  simp only [Measure.map_dirac]
  rw [faces_sum_perm K S π Measure.dirac]

theorem fiveFaceMeasure_marginal (S : Finset (Option K)) (i : Fin 5) :
    (fiveFaceMeasure K S).map (fun v => v i) = oneFaceMeasure K S := by
  have hm : Measurable (fun v : Fin 5 → ℝ => v ∘ Equiv.swap 0 i) :=
    Measurable.of_eval fun j => measurable_pi_apply (Equiv.swap 0 i j)
  have h := congrArg (Measure.map (fun v : Fin 5 → ℝ => v 0))
    (fiveFaceMeasure_perm K S (Equiv.swap 0 i))
  rw [Measure.map_map (measurable_pi_apply 0) hm] at h
  simpa [Function.comp_def, oneFaceMeasure] using h

end Faces

section Conditional

variable {α : Type*}

private lemma diagonal_split (R : Finset α) (F : α → α → ℝ) :
    (∑ x ∈ R, ∑ y ∈ R, F x y) =
      (∑ x ∈ R, F x x) + ∑ p ∈ R.offDiag, F p.1 p.2 := by
  classical
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag R), Finset.sum_diag]

private lemma sum_rows (R : Finset α) (f : α → ℝ) :
    ∑ p ∈ R.offDiag, f p.1 = ((R.card : ℝ) - 1) * ∑ x ∈ R, f x := by
  have h := diagonal_split R (fun x _ => f x)
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
  linarith

end Conditional

section Empirical

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

omit [Field K] in
private lemma sample_weights {S : Finset (Option K)} (hn : 5 ≤ S.card) :
    ((orderedFiveTuples S).card : ℝ) =
      (orderedTriples S).card * (((S.card : ℝ) - 3) * ((S.card : ℝ) - 4)) := by
  rw [count_samples, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ S.card),
    Nat.cast_sub (by omega : 4 ≤ S.card), Nat.cast_ofNat, Nat.cast_ofNat]

private lemma marginal_avg {S : Finset (Option K)} (hn : 5 ≤ S.card) (f : ℝ → ℝ) :
    fiveFaceAvg K S (fun v => f (v 0)) =
      ((orderedTriples S).card : ℝ)⁻¹ * ((S.card : ℝ) - 3)⁻¹ *
        ∑ t ∈ orderedTriples S, ∑ u ∈ rest S t, f (marked t u) := by
  have h4 : (0 : ℝ) < S.card - 4 := by
    have : (5 : ℝ) ≤ S.card := by exact_mod_cast hn
    linarith
  rw [fiveFaceAvg, sample_weights hn, sample_sum]
  have aux (t) (ht : t ∈ orderedTriples S) :
      ∑ p ∈ (rest S t).offDiag, f (fiveFaces K (pack t p) 0) =
        ((S.card : ℝ) - 4) * ∑ u ∈ rest S t, f (marked t u) := by
    simp only [faces_pack, Matrix.cons_val_zero]
    rw [sum_rows (rest S t) (fun u => f (marked t u)), card_rest ht,
      Nat.cast_sub (by omega : 3 ≤ S.card), Nat.cast_ofNat]
    ring
  rw [Finset.sum_congr rfl aux, ← Finset.mul_sum, mul_inv, mul_inv]
  field_simp

/-- The exact loss from drawing the two remaining points without replacement. -/
theorem fiveFaceAvg_pair_nonneg (S : Finset (Option K)) (hn : 5 ≤ S.card) (f : ℝ → ℝ) :
    0 ≤ fiveFaceAvg K S (fun v => f (v 0) * f (v 1)) +
      1 / ((S.card : ℝ) - 4) * fiveFaceAvg K S (fun v => f (v 0) ^ 2) := by
  rw [marginal_avg hn (fun x => f x ^ 2), fiveFaceAvg, sample_weights hn, sample_sum]
  have hh : 1 / ((S.card : ℝ) - 4) * (((orderedTriples S).card : ℝ)⁻¹ *
      ((S.card : ℝ) - 3)⁻¹) =
      ((orderedTriples S).card * (((S.card : ℝ) - 3) * ((S.card : ℝ) - 4)))⁻¹ := by
    rw [mul_inv, mul_inv, one_div]
    ring
  rw [← mul_assoc (1 / _), hh, ← mul_add, ← Finset.sum_add_distrib, ← sample_weights hn]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ?_)
  let a := fun u => f (marked t u)
  have h := diagonal_split (rest S t) (fun u v => a u * a v)
  rw [← Finset.sum_mul_sum] at h
  simp only [faces_pack, Matrix.cons_val_zero, Matrix.cons_val_one, sq]
  rw [add_comm, ← h]
  exact mul_self_nonneg _

/-- Integral form of finite pair positivity, with the same diagonal correction. -/
theorem fiveFaceMeasure_pair_nonneg (S : Finset (Option K)) (hn : 5 ≤ S.card) (f : ℝ → ℝ) :
    0 ≤ (∫ v, f (v 0) * f (v 1) ∂fiveFaceMeasure K S) +
      1 / ((S.card : ℝ) - 4) * ∫ x, f x ^ 2 ∂oneFaceMeasure K S := by
  rw [integral_fiveFaceMeasure, integral_oneFaceMeasure]
  exact fiveFaceAvg_pair_nonneg S hn f

end Empirical

section Coordinates

open scoped MatrixGroups

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {t : Option K × Option K × Option K}
variable (hq : Fintype.card K % 4 = 1)
variable (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)

private def chart (ht : t ∈ orderedTriples S) : PGL(Fin 2, K) :=
  let h := (Finset.mem_filter.mp ht).2
  tripleChart h.1 h.2.1 h.2.2

omit [Fintype K] in
private lemma chart_spec (ht : t ∈ orderedTriples S) :
    pgl2Act (chart ht) t.1 = none ∧ pgl2Act (chart ht) t.2.1 = some 0 ∧
      pgl2Act (chart ht) t.2.2 = some 1 :=
  tripleChart_spec _ _ _

include hq hS in
private lemma chart_exists (ht : t ∈ orderedTriples S) {u : Option K}
    (hu : u ∈ rest S t) : ∃ x : localSet K, pgl2Act (chart ht) u = some x.val := by
  have hs := chart_spec ht
  simp only [orderedTriples, Finset.mem_filter, Finset.mem_product] at ht
  rcases ht with ⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩
  simp only [rest, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  obtain ⟨x, hx, h⟩ := projConfR_maps_to_localSet hq hs.1 hs.2.1 hs.2.2
    (hS _ ha _ hb hab) (hS _ ha _ hc hac) (hS _ hb _ hc hbc)
    (hS _ ha _ hu.1 (Ne.symm hu.2.1)) (hS _ hb _ hu.1 (Ne.symm hu.2.2.1))
    (hS _ hc _ hu.1 (Ne.symm hu.2.2.2))
  exact ⟨⟨x, hx⟩, h⟩

include hq hS in
private lemma chart_quartet (ht : t ∈ orderedTriples S) {a b c d : Option K}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    quartetV K (pgl2Act (chart ht) a) (pgl2Act (chart ht) b)
      (pgl2Act (chart ht) c) (pgl2Act (chart ht) d) = quartetV K a b c d := by
  have hm := Finset.mem_filter.mp ht
  obtain ⟨h₀, h₁, h₂⟩ : t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S := by
    simpa only [Finset.mem_product] using hm.1
  exact quartetV_clique_chart_eq hq S hS h₀ h₁ h₂ hm.2.1 hm.2.2.1 hm.2.2.2 ha hb hc hd

include hq hS in
private lemma chart_vertex (ht : t ∈ orderedTriples S) {u : Option K} (hu : u ∈ rest S t)
    {x : localSet K} (hx : pgl2Act (chart ht) u = some x.val) :
    vertexV K x = marked t u := by
  obtain ⟨ha, hb, hc⟩ : t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S := by
    simpa only [Finset.mem_product] using (Finset.mem_filter.mp ht).1
  have h := chart_quartet hq hS ht ha hb hc (Finset.mem_sdiff.mp hu).1
  rw [(chart_spec ht).1, (chart_spec ht).2.1, (chart_spec ht).2.2, hx] at h
  exact h

include hq hS in
private lemma chart_edge (ht : t ∈ orderedTriples S) {u v : Option K}
    (hu : u ∈ rest S t) (hv : v ∈ rest S t) (huv : u ≠ v)
    {x y : localSet K} (hx : pgl2Act (chart ht) u = some x.val)
    (hy : pgl2Act (chart ht) v = some y.val) :
    projConfR K (some x.val) (some y.val) = 1 := by
  have hs := chart_spec ht
  rw [← hx, ← hy]
  have hm := Finset.mem_filter.mp ht
  obtain ⟨ha, hb, hc⟩ : t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S := by
    simpa only [Finset.mem_product] using hm.1
  simp only [rest, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu hv
  rw [projConfR_chart_switching hq hs.1 hs.2.1 hs.2.2
    (hS _ ha _ hb hm.2.1) (hS _ ha _ hc hm.2.2.1) (hS _ hb _ hc hm.2.2.2) hu.2.1 hv.2.1,
    hS _ ha _ hu.1 (Ne.symm hu.2.1), hS _ ha _ hv.1 (Ne.symm hv.2.1), hS _ hu.1 _ hv.1 huv, one_mul,
    one_mul]

include hq hS in
private lemma chart_pair (b : ℝ) (ht : t ∈ orderedTriples S) {u v : Option K}
    (hu : u ∈ rest S t) (hv : v ∈ rest S t) (huv : u ≠ v)
    {x y : localSet K} (hx : pgl2Act (chart ht) u = some x.val)
    (hy : pgl2Act (chart ht) v = some y.val) :
    opBb K b x y = 1 / (4 * Real.sqrt (Fintype.card K : ℝ)) *
      (fiveFaces K (pack t (u, v)) 2 + fiveFaces K (pack t (u, v)) 3 +
        fiveFaces K (pack t (u, v)) 4) := by
  have hcxy := chart_edge hq hS ht hu hv huv hx hy
  have hxy : x ≠ y := by
    rintro rfl
    exact huv ((pgl2Act_bijective _).1 (hx.trans hy.symm))
  obtain ⟨ha, hb, hc⟩ : t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S := by
    simpa only [Finset.mem_product] using (Finset.mem_filter.mp ht).1
  have he {a b} (h₁ : a ∈ S) (h₂ : b ∈ S) :=
    chart_quartet hq hS ht h₁ h₂ (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1
  have e₁ := he ha hb
  have e₂ := he ha hc
  have e₃ := he hb hc
  simp only [(chart_spec ht).1, (chart_spec ht).2.1, (chart_spec ht).2.2, hx, hy] at e₁ e₂ e₃
  simp only [opBb, opB0, opB1, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, hxy,
    ↓reduceIte, hcxy, smul_eq_mul, e₁, e₂, e₃, faces_pack, Matrix.cons_val]
  ring

include hq hS in
private lemma chart_nonempty (hn : 5 ≤ S.card) : 0 < (localSet K).card := by
  obtain ⟨t, ht⟩ : (orderedTriples S).Nonempty := by
    rw [← Finset.card_pos, card_orderedTriples]
    exact Nat.descFactorial_pos.mpr (by omega)
  obtain ⟨u, hu⟩ : (rest S t).Nonempty := by
    rw [← Finset.card_pos, card_rest ht]
    omega
  obtain ⟨x, _⟩ := chart_exists hq hS ht hu
  exact Finset.card_pos.mpr ⟨x, x.property⟩

-- Compute the frame pairing without assuming that the test matrix is symmetric.
private lemma frame_expand (S : Finset (Option K)) (hD : 0 < (localSet K).card)
    (A : Matrix (localSet K) (localSet K) ℝ) :
    normTrace (cliqueFrame S * A) = ((orderedTriples S).card : ℝ)⁻¹ *
      ∑ t ∈ orderedTriples S, ∑ x, ∑ y,
        cliqueChartVec S t x * cliqueChartVec S t y * A x y := by
  have hp : (0 : ℝ) < (localSet K).card := by exact_mod_cast hD
  have he : (cliqueFrame S * A).trace =
      ((localSet K).card : ℝ) / (orderedTriples S).card *
        ∑ x, ∑ y, ∑ t ∈ orderedTriples S,
          cliqueChartVec S t x * cliqueChartVec S t y * A x y := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, cliqueFrame]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [normTrace, Fintype.card_coe, he, div_mul_eq_mul_div, div_right_comm,
    mul_div_cancel_left₀ _ hp.ne', div_eq_inv_mul]
  congr 1
  rw [Finset.sum_comm (s := orderedTriples S)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

include hq hS in
private lemma chart_sum (ht : t ∈ orderedTriples S)
    (A : Matrix (localSet K) (localSet K) ℝ) (F : Option K → Option K → ℝ)
    (he : ∀ u ∈ rest S t, ∀ v ∈ rest S t, ∀ x y : localSet K,
      pgl2Act (chart ht) u = some x.val → pgl2Act (chart ht) v = some y.val →
      A x y = F u v) :
    (∑ x, ∑ y, cliqueChartVec S t x * cliqueChartVec S t y * A x y) =
      (((S.card - 3 : ℕ) : ℝ))⁻¹ * ∑ u ∈ rest S t, ∑ v ∈ rest S t, F u v := by
  let r := fun x : localSet K => pgl2Act (chart ht)⁻¹ (some x.val)
  let I := Finset.univ.filter fun x => r x ∈ rest S t
  let c := (Real.sqrt ((S.card - 3 : ℕ) : ℝ))⁻¹
  have hv (x) : cliqueChartVec S t x = if r x ∈ rest S t then c else 0 := by
    simp only [cliqueChartVec, ht, ↓reduceDIte, r, rest, c, chart]
    apply ite_congr
    · rfl
    · exact fun _ => rfl
    · exact fun _ => rfl
  have hs : (∑ x, ∑ y, cliqueChartVec S t x * cliqueChartVec S t y * A x y) =
      (c * c) * ∑ x ∈ I, ∑ y ∈ I, A x y := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hv]
    by_cases hx : r x ∈ rest S t
    · rw [ite_eq_left hx, ite_eq_left hx, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hv]
      split <;> simp
    · simp [hx]
  have hc : c * c = (((S.card - 3 : ℕ) : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hinj : Function.Injective r := fun _ _ h =>
    Subtype.ext (Option.some_injective _ ((pgl2Act_bijective _).1 h))
  have hsurj (u) (hu : u ∈ rest S t) : ∃ x, ∃ _ : x ∈ I, r x = u := by
    obtain ⟨x, hx⟩ := chart_exists hq hS ht hu
    have hr : r x = u := by
      simp [r, ← hx, ← pgl2Act_mul, pgl2Act_one]
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.symm ▸ hu⟩, hr⟩
  have hr (x) : pgl2Act (chart ht) (r x) = some x.val := by
    simp [r, ← pgl2Act_mul, pgl2Act_one]
  have hm (x) (hx : x ∈ I) : r x ∈ rest S t := (Finset.mem_filter.mp hx).2
  rw [hs, hc]
  congr 1
  refine Finset.sum_bij (fun x _ => r x) hm (fun _ _ _ _ h => hinj h) hsurj fun x hx => ?_
  exact Finset.sum_bij (fun y _ => r y) hm (fun _ _ _ _ h => hinj h) hsurj
    (fun y hy => he _ (hm x hx) _ (hm y hy) x y (hr x) (hr y))

include hq hS in
private lemma frame_sum (hn : 5 ≤ S.card) (A : Matrix (localSet K) (localSet K) ℝ)
    (d : (Option K × Option K × Option K) → Option K → ℝ)
    (F : (Option K × Option K × Option K) → Option K → Option K → ℝ)
    (hd : ∀ t (ht : t ∈ orderedTriples S), ∀ u ∈ rest S t, ∀ x : localSet K,
      pgl2Act (chart ht) u = some x.val → A x x = d t u)
    (he : ∀ t (ht : t ∈ orderedTriples S), ∀ u ∈ rest S t, ∀ v ∈ rest S t,
      u ≠ v → ∀ x y : localSet K, pgl2Act (chart ht) u = some x.val →
      pgl2Act (chart ht) v = some y.val → A x y = F t u v) :
    normTrace (cliqueFrame S * A) =
      ((orderedTriples S).card : ℝ)⁻¹ * ((S.card : ℝ) - 3)⁻¹ *
        ∑ t ∈ orderedTriples S, ((∑ u ∈ rest S t, d t u) +
          ∑ p ∈ (rest S t).offDiag, F t p.1 p.2) := by
  rw [frame_expand S (chart_nonempty hq hS hn)]
  conv_rhs => rw [mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  let H := fun u v => if u = v then d t u else F t u v
  have hA : ∀ u ∈ rest S t, ∀ v ∈ rest S t, ∀ x y : localSet K,
      pgl2Act (chart ht) u = some x.val → pgl2Act (chart ht) v = some y.val →
      A x y = H u v := by
    intro u hu v hv x y hx hy
    by_cases huv : u = v
    · subst v
      have hxy : x = y := Subtype.ext (Option.some_injective _ (hx.symm.trans hy))
      subst y
      simpa [H] using hd t ht u hu x hx
    · simpa [H, huv] using he t ht u hu v hv huv x y hx hy
  rw [chart_sum hq hS ht A H hA, diagonal_split, Nat.cast_sub (by omega : 3 ≤ S.card),
    Nat.cast_ofNat]
  congr 1
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun u _ => by simp [H]) ?_
  exact Finset.sum_congr rfl fun p hp => ite_eq_right (Finset.mem_offDiag.mp hp).2.2

/-- Functional calculus on the diagonal vertex operator. -/
def diagF (K : Type*) [Field K] [Fintype K] [DecidableEq K] (f : ℝ → ℝ) :
    Matrix (localSet K) (localSet K) ℝ :=
  Matrix.diagonal (fun x => f (vertexV K x))

theorem diagF_id : diagF K id = opV K := rfl

include hq hS in
/-- The diagonal samples one of the two unmarked vertices. -/
theorem cliqueFrame_vertex (hn : 5 ≤ S.card) (f : ℝ → ℝ) :
    normTrace (cliqueFrame S * diagF K f) = fiveFaceAvg K S (fun v => f (v 0)) := by
  rw [marginal_avg hn]
  have hd (t) (ht : t ∈ orderedTriples S) (u) (hu : u ∈ rest S t) (x : localSet K)
      (hx : pgl2Act (chart ht) u = some x.val) : diagF K f x x = f (marked t u) := by
    rw [diagF, Matrix.diagonal_apply_eq, chart_vertex hq hS ht hu hx]
  have he (t) (ht : t ∈ orderedTriples S) (u) (_ : u ∈ rest S t) (v) (_ : v ∈ rest S t)
      (huv : u ≠ v) (x y : localSet K) (hx : pgl2Act (chart ht) u = some x.val)
      (hy : pgl2Act (chart ht) v = some y.val) : diagF K f x y = 0 := by
    apply Matrix.diagonal_apply_ne
    rintro rfl
    exact huv ((pgl2Act_bijective _).1 (hx.trans hy.symm))
  rw [frame_sum hq hS hn _ (fun t u => f (marked t u)) (fun _ _ _ => 0) hd he]
  simp

include hq hS in
private lemma frame_offDiag (hn : 5 ≤ S.card) (A : Matrix (localSet K) (localSet K) ℝ)
    (r : ℝ) (φ : (Fin 5 → ℝ) → ℝ) (hd : ∀ x, A x x = 0)
    (he : ∀ t (ht : t ∈ orderedTriples S), ∀ u ∈ rest S t, ∀ v ∈ rest S t,
      u ≠ v → ∀ x y : localSet K, pgl2Act (chart ht) u = some x.val →
      pgl2Act (chart ht) v = some y.val → A x y = r * φ (fiveFaces K (pack t (u, v)))) :
    normTrace (cliqueFrame S * A) = r * ((S.card : ℝ) - 4) * fiveFaceAvg K S φ := by
  have h4 : (0 : ℝ) < S.card - 4 := by
    have : (5 : ℝ) ≤ S.card := by exact_mod_cast hn
    linarith
  rw [frame_sum hq hS hn A (fun _ _ => 0)
    (fun t u v => r * φ (fiveFaces K (pack t (u, v)))) (fun _ _ _ _ x _ => hd x) he,
    fiveFaceAvg, sample_weights hn, sample_sum]
  simp only [Finset.sum_const_zero, zero_add, ← Finset.mul_sum, mul_inv]
  field_simp

include hq hS in
/-- Each row has exactly `n - 4` other unmarked vertices. -/
theorem cliqueFrame_edge (hn : 5 ≤ S.card) (f g : ℝ → ℝ) :
    normTrace (cliqueFrame S * diagF K f * localX K * diagF K g) =
      (((S.card : ℝ) - 4) / Real.sqrt (Fintype.card K : ℝ)) *
        fiveFaceAvg K S (fun v => f (v 0) * g (v 1)) := by
  rw [Matrix.mul_assoc (cliqueFrame S), Matrix.mul_assoc (cliqueFrame S),
    div_eq_mul_one_div, mul_comm _ (1 / _)]
  apply frame_offDiag hq hS hn
  · intro x
    simp [diagF, Matrix.mul_diagonal, Matrix.diagonal_mul, localX, projU, projConfR_diag hq]
  · intro t ht u hu v hv huv x y hx hy
    rw [diagF, diagF, Matrix.mul_diagonal, Matrix.diagonal_mul,
      chart_vertex hq hS ht hu hx, chart_vertex hq hS ht hv hy, faces_pack]
    simp only [localX, projU, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      chart_edge hq hS ht hu hv huv hx hy, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private lemma three_marks (S : Finset (Option K)) (f g : ℝ → ℝ) :
    fiveFaceAvg K S (fun v => f (v 0) * g (v 1) * (v 2 + v 3 + v 4)) =
      3 * fiveFaceAvg K S (fun v => f (v 0) * g (v 1) * v 2) := by
  have h (i : Fin 5) (hi : i ≠ 0) (hi' : i ≠ 1) :
      fiveFaceAvg K S (fun v => f (v 0) * g (v 1) * v i) =
        fiveFaceAvg K S (fun v => f (v 0) * g (v 1) * v 2) := by
    simpa [Equiv.swap_apply_def, hi.symm, hi'.symm] using
      fiveFaceAvg_perm K S (Equiv.swap 2 i) (fun v => f (v 0) * g (v 1) * v 2)
  have h₃ := h 3 (by decide) (by decide)
  have h₄ := h 4 (by decide) (by decide)
  simp only [fiveFaceAvg, mul_add, Finset.sum_add_distrib] at h₃ h₄ ⊢
  linarith

include hq hS in
/-- On a clique the three omitted marks contribute equally for every interpolation. -/
theorem cliqueFrame_markedPair (hn : 5 ≤ S.card) (b : ℝ) (f g : ℝ → ℝ) :
    normTrace (cliqueFrame S * diagF K f * opBb K b * diagF K g) =
      (3 * ((S.card : ℝ) - 4) / (4 * Real.sqrt (Fintype.card K : ℝ))) *
        fiveFaceAvg K S (fun v => f (v 0) * g (v 1) * v 2) := by
  rw [Matrix.mul_assoc (cliqueFrame S), Matrix.mul_assoc (cliqueFrame S)]
  refine (frame_offDiag hq hS hn _ (1 / (4 * Real.sqrt (Fintype.card K : ℝ)))
    (fun v => f (v 0) * g (v 1) * (v 2 + v 3 + v 4)) ?_ ?_).trans ?_
  · intro x
    simp [diagF, Matrix.mul_diagonal, Matrix.diagonal_mul, opBb, opB1, opB0]
  · intro t ht u hu v hv huv x y hx hy
    rw [diagF, diagF, Matrix.mul_diagonal, Matrix.diagonal_mul,
      chart_vertex hq hS ht hu hx, chart_vertex hq hS ht hv hy,
      chart_pair hq hS b ht hu hv huv hx hy, faces_pack]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [three_marks]
    ring

include hq hS in
theorem fiveFaceAvg_mean (hn : 5 ≤ S.card) :
    fiveFaceAvg K S (fun v => v 0) = ((orderedQuadruples S).card : ℝ)⁻¹ *
      ∑ q ∈ orderedQuadruples S, quartetV K q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have hd : diagF K (fun _ => 1) = 1 := Matrix.diagonal_one
  have h := cliqueFrame_markedPair hq hS hn 0 (fun _ => 1) (fun _ => 1)
  have hswap : fiveFaceAvg K S (fun v => v 2) = fiveFaceAvg K S (fun v => v 0) := by
    simpa using fiveFaceAvg_perm K S (Equiv.swap 0 2) (fun v => v 0)
  simp only [hd, mul_one, one_mul, normTrace, Fintype.card_coe, hswap,
    tau_cliqueFrame_mul_opBb_eq hq S hS hn] at h
  have h4 : (0 : ℝ) < S.card - 4 := by
    have : (5 : ℝ) ≤ S.card := by exact_mod_cast hn
    linarith
  exact mul_left_cancel₀ (by positivity) h.symm

include hq hS in
/-- The exterior fourth moment determines the empirical first moment. -/
theorem fiveFaceAvg_fourth_moment (hn : 5 ≤ S.card) :
    let g := fun z => ∑ x ∈ S, projConfR K z x
    fiveFaceAvg K S (fun v => v 0) =
      ((S.card : ℝ) * ((S.card - 1).descFactorial 4 : ℝ) +
        ∑ z ∈ Finset.univ \ S, (g z ^ 4 - (6 * (S.card : ℝ) - 8) * g z ^ 2 +
          3 * (S.card : ℝ) * ((S.card : ℝ) - 2))) /
        (Real.sqrt (Fintype.card K : ℝ) * (orderedQuadruples S).card) := by
  intro g
  have he := quartetV_clique_fourth_moment hq S hS
  dsimp only at he
  unfold g
  rw [fiveFaceAvg_mean hq hS hn, ← he, mul_div_mul_left _ _ (by positivity), div_eq_inv_mul]

end Coordinates

section Support

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset (Option K)}

theorem oneFaceMeasure_support_of_bound (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
    (hb : ∀ x, |vertexV K x| ≤ 2) :
    ∀ᵐ x ∂oneFaceMeasure K S, x ∈ Set.Icc (-2 : ℝ) 2 := by
  unfold oneFaceMeasure
  have hm : Measurable (fun v : Fin 5 → ℝ => v 0) := measurable_pi_apply 0
  apply (ae_map_iff hm.aemeasurable
    (p := fun x : ℝ => x ∈ Set.Icc (-2) 2) measurableSet_Icc).mpr
  rw [fiveFaceMeasure]
  refine Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr fun u hu => ?_) _
  let t := (u 2, u 3, u 4)
  let w := (u 1, u 0)
  have hpack : pack t w = u := unpack u
  obtain ⟨ht, hw⟩ := (pack_mem S t w).mp (hpack.symm ▸ hu)
  have hr := (Finset.mem_offDiag.mp hw).1
  obtain ⟨x, hx⟩ := chart_exists hq hS ht hr
  have hv := hb x
  rw [chart_vertex hq hS ht hr hx] at hv
  have hf : fiveFaces K u 0 = marked t w.1 := by
    rw [← hpack, faces_pack]
    rfl
  simpa only [ae_dirac_eq, Filter.eventually_pure, hf, Set.mem_Icc] using abs_le.mp hv

private lemma vertex_bound_prime {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (hc : Fintype.card K = p) (x : localSet K) : |vertexV K x| ≤ 2 := by
  let e := (ZMod.ringEquivOfPrime K (Fact.out : p.Prime) hc).symm
  have hχ (a : K) : quadraticChar (ZMod p) (e a) = quadraticChar K a := by
    have hs : IsSquare (e a) ↔ IsSquare a :=
      ⟨fun h => by simpa using h.map e.symm, fun h => h.map e⟩
    simp [quadraticChar_apply, quadraticCharFun, hs]
  have hx : e x.val ∈ localSet (ZMod p) := by
    obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp x.property).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hχ _).trans ha, ?_⟩
    simpa only [map_sub, map_one] using (hχ _).trans hb
  let y : localSet (ZMod p) := ⟨e x.val, hx⟩
  have hq : Fintype.card K % 4 = 1 := hc ▸ hp
  have hz : Fintype.card (ZMod p) % 4 = 1 := by rwa [ZMod.card]
  have he : vertexV K x = vertexV (ZMod p) y := by
    rw [vertexV, vertexV, quartetV, quartetV, hc, ZMod.card, Fintype.sum_option,
      Fintype.sum_option]
    simp only [projConfR_diag hq, projConfR_diag hz, zero_mul, zero_add]
    congr 1
    refine Fintype.sum_equiv e.toEquiv _ _ fun z => ?_
    have hd (a : K) : quadraticChar (ZMod p) (e a - e z) = quadraticChar K (a - z) := by
      rw [← map_sub, hχ]
    simp only [projConfR_none_some hq, projConfR_none_some hz, projConfR_some_some hq,
      projConfR_some_some hz, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, y, hd,
      show quadraticChar (ZMod p) (0 - e z) = quadraticChar K (0 - z) by
        simpa only [map_zero] using hd 0,
      show quadraticChar (ZMod p) (1 - e z) = quadraticChar K (1 - z) by
        simpa only [map_one] using hd 1]
  rw [he]
  exact Arithmetic.legendre_hasse_bound hp y

/-- Hasse support for any realization of a prime field. -/
theorem oneFaceMeasure_support (hp : (Fintype.card K).Prime)
    (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) :
    ∀ᵐ x ∂oneFaceMeasure K S, x ∈ Set.Icc (-2 : ℝ) 2 := by
  have : Fact (Fintype.card K).Prime := ⟨hp⟩
  exact oneFaceMeasure_support_of_bound hq hS (vertex_bound_prime hq rfl)

theorem fiveFaceMeasure_support (hp : (Fintype.card K).Prime)
    (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) :
    ∀ᵐ v ∂fiveFaceMeasure K S, ∀ i, v i ∈ Set.Icc (-2 : ℝ) 2 := by
  refine ae_all_iff.mpr fun i => ?_
  have hm : Measurable (fun v : Fin 5 → ℝ => v i) := measurable_pi_apply i
  apply ae_of_ae_map hm.aemeasurable (p := fun x : ℝ => x ∈ Set.Icc (-2) 2)
  rw [fiveFaceMeasure_marginal]
  exact oneFaceMeasure_support hp hq hS

end Support

end Paley.FreeProb
