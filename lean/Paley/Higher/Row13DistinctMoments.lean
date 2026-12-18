/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13InteriorBound

import Mathlib.Tactic

/-!
Averaging the interior payment over distinct quartets.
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

open TwoCopiesRowLimitBridge Row12DistinctTripleRepair

local notation "n" => (S.card : ℝ)
local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

omit [Field K] [Fintype K] in
theorem anchors_ne (hn : 3 ≤ S.card) : (orderedTriples S).Nonempty := by
  rwa [← card_pos, card_orderedTriples, Nat.descFactorial_pos]

section Grouping

variable {α : Type*} [DecidableEq α] (A : Finset α)

theorem sum_distinct_faces (f : (α × α × α) → α → ℝ) :
    (∑ t ∈ orderedTriples A, ∑ a ∈ rest A t, f t a) =
      ∑ q ∈ orderedQuadruples A, f (q.1,q.2.1,q.2.2.1) q.2.2.2 := by
  rw [sum_sigma' _ (rest A) f]
  refine sum_bij' (fun z _ => (z.1.1,z.1.2.1,z.1.2.2,z.2))
    (fun q _ => ⟨(q.1,q.2.1,q.2.2.1),q.2.2.2⟩) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  · intro z hz
    simp only [mem_sigma, mem_rest, orderedTriples, orderedQuadruples, mem_filter,
      mem_product] at hz ⊢
    grind
  · intro q hq
    simp only [mem_sigma, mem_rest, orderedTriples, orderedQuadruples, mem_filter,
      mem_product] at hq ⊢
    grind

theorem expect_distinct_faces (f : (α × α × α) → α → ℝ) :
    (𝔼 t ∈ orderedTriples A, 𝔼 a ∈ rest A t, f t a) =
      𝔼 q ∈ orderedQuadruples A, f (q.1,q.2.1,q.2.2.1) q.2.2.2 := by
  have h := sum_distinct_faces A (fun _ _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [sum_congr rfl fun t ht => congrArg Nat.cast (card_rest ht), sum_const, nsmul_eq_mul] at h
  simp only [expect_eq_sum_div_card]
  rw [sum_congr rfl (fun t ht => by rw [card_rest ht]), ← Finset.sum_div,
    sum_distinct_faces A f, ← h]
  ring

end Grouping

def dUnique (S : Finset (Option K)) := 𝔼 t ∈ orderedTriples S, markMean S t

def jUnique (S : Finset (Option K)) := 𝔼 t ∈ orderedTriples S, markMean S t ^ 2

def shiftUnique (S : Finset (Option K)) := 𝔼 t ∈ orderedTriples S, restShift S t

def innerMean (S : Finset (Option K)) := 𝔼 t ∈ orderedTriples S, innerEnergy S t

theorem q_unique (S : Finset (Option K)) :
    (𝔼 t ∈ orderedTriples S, restSquare S t) = quartetMeanSq S :=
  expect_distinct_faces S (fun t a => anchorV t a ^ 2)

include hq hc in
theorem d_unique_eq (hn : 3 ≤ S.card) :
    dUnique S = meanCorrect (TwoCopies.scale S) yq n⁻¹ (shiftUnique S) := by
  rw [dUnique, expect_congr rfl fun t ht => (mean_correct hq hc ht).symm]
  simp only [meanCorrect, ← mul_expect, expect_sub_distrib, expect_add_distrib,
    expect_const (anchors_ne hn), shiftUnique]

theorem q_unique_lower (hn : 4 ≤ S.card) :
    row13C ^ 2 + 2 * row13C * shiftUnique S ≤ quartetMeanSq S := by
  have h := expect_le_expect (s := orderedTriples S) fun _ ht => square_lower ht hn
  rw [expect_add_distrib, expect_const (anchors_ne (by omega)), ← mul_expect, q_unique] at h
  exact h

include hq hc in
theorem inner_average (hn : 4 ≤ S.card) (hv : ∀ t ∈ orderedTriples S, HasseRest S t)
    {ε : ℝ} (he : StableInside S ε) :
    ε ≤ innerMean S + innerPay (dUnique S) (jUnique S) (quartetMeanSq S) := by
  have hs := anchors_ne (S := S) (by omega)
  have h := expect_le_expect (s := orderedTriples S) fun t ht =>
    inner_lower hq hc ht hn (hv t ht) he
  rw [expect_const hs, expect_add_distrib, expect_pay hs, q_unique] at h
  exact h

/-- Uniform bounds on the face statistics in the range relevant to the certificate. -/
structure Regular (S : Finset (Option K)) : Prop where
  modfour : Fintype.card K % 4 = 1
  clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1
  size : 4 ≤ S.card
  lo : 1 / 2 ≤ TwoCopies.scale S
  hi : TwoCopies.scale S ≤ 1
  face : ∀ t ∈ orderedTriples S, HasseRest S t
  mean : ∀ t ∈ S ×ˢ S ×ˢ S, |markMean S t| ≤ 7
  outside : ∀ t ∈ S ×ˢ S ×ˢ S, ∀ z ∈ Sᶜ, |TwoCopies.outside t.1 t.2.1 t.2.2 z| ≤ 2

theorem regular_prime {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {A : Finset (Option (ZMod p))}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod p) x y = 1)
    (hn : 4 ≤ A.card) (hl : 1 / 2 ≤ TwoCopies.scale A) (hu : TwoCopies.scale A ≤ 1) :
    Regular A := by
  refine ⟨card_zmod_mod_four p hp, hA, hn, hl, hu, fun _ h => rest_hasse hp h, ?_, ?_⟩
  · intro t ht
    simp only [mem_product] at ht
    exact abs_mean_le_seven hp (by omega) hA hl hu ht.1 ht.2.1 ht.2.2
  · intro t ht z hz
    simp only [mem_product] at ht
    exact abs_outside_le_two hp ht.1 ht.2.1 ht.2.2 hz

namespace Regular

variable (h : Regular S)
include h

theorem three : 3 ≤ S.card := le_trans (by decide) h.size

theorem nonempty : S.Nonempty := card_pos.mp (le_trans (by decide) h.size)

theorem small : n ≤ Real.sqrt (Fintype.card K) := (div_le_one (by positivity)).mp h.hi

theorem d_gap : |TwoCopies.first S - dUnique S| ≤ 3 / n * (7 + 7) := by
  rw [TwoCopies.first, TwoCopies.marks, marks_eq_expect]
  exact repeat_cost h.three _ (by norm_num) h.mean

theorem j_gap : |TwoCopies.second S - jUnique S| ≤ 3 / n * (49 + 49) := by
  rw [TwoCopies.second, TwoCopies.marks, marks_eq_expect]
  refine repeat_cost h.three (fun t => markMean S t ^ 2) (by norm_num) fun t ht => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith only [sq_abs (markMean S t), h.mean t ht, abs_nonneg (markMean S t)]

theorem q_bound : |quartetMeanSq S| ≤ 4 := by
  rw [← q_unique]
  refine abs_expect_le (fun t ht => abs_expect_le (fun a ha => ?_) (by norm_num)) (by norm_num)
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith only [sq_abs (anchorV t a), h.face t ht a ha, abs_nonneg (anchorV t a)]

end Regular

end

end Paley.Higher.SignedLines
