/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksSine
public import Paley.Arithmetic.Toolkit.TannakianAndVariation
import all Paley.Arithmetic.Toolkit.TannakianAndVariation
import Mathlib.Tactic

/-!
Detection of tests with a single period-four oscillation by the quadratic mask directions.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

theorem flat_four {b : ℕ} {y : Test} (h : Tail b y)
    (i c : Fin 3) {n : ℕ} (hn : b ≤ n) :
    y (.block i c (n + 8)) + y (.block i c n) = 2 * y (.block i c (n + 4)) := by
  rw [(h.mono hn).expand i c 8, (h.mono hn).expand i c 4]
  push_cast
  ring

theorem sine_four (s t i c : Fin 3) (n : ℕ) :
    oscSinTest s t (.block i c (n + 4)) = oscSinTest s t (.block i c n) ∧
    oscCosTest s t (.block i c (n + 4)) = oscCosTest s t (.block i c n) := by
  simp only [oscSinTest, oscCosTest, Nat.cast_add, Nat.cast_ofNat]
  rw [show (n + 4 + 1 : ℤ) = n + 1 + 4 by ring, osc_add_four,
    show (n + 4 + 2 : ℤ) = n + 2 + 4 by ring, osc_add_four]
  exact ⟨rfl, rfl⟩

theorem periodic_four {b : ℕ} {y : Test} (h : OscillatoryOrAffineTail b y)
    (i c : Fin 3) {n : ℕ} (hn : b ≤ n) :
    y (.block i c (n + 8)) + y (.block i c n) = 2 * y (.block i c (n + 4)) := by
  rcases h with ⟨h,-⟩ | ⟨f, s, t, a, d, k, r, hf, hdec, -⟩
  · exact flat_four h i c hn
  rw [hdec, hdec, hdec, (sine_four s t i c (n + 4)).1, (sine_four s t i c (n + 4)).2,
    (sine_four s t i c n).1, (sine_four s t i c n).2]
  linear_combination flat_four hf i c hn

theorem extend_periodic {b : ℕ} {y : Test} (ht : OscillatoryOrAffineTail b y)
    (h : ∀ i n, n ≤ b + 7 → y (.block i 0 n) = y (.block i 1 n)) (i : Fin 3) (n : ℕ) :
    y (.block i 0 n) = y (.block i 1 n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ b + 7
    · exact h i n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    have h₀ := periodic_four ht i 0 (show b ≤ k by omega)
    have h₁ := periodic_four ht i 1 (show b ≤ k by omega)
    rw [ih k (by omega), ih (k + 4) (by omega)] at h₀
    omega

theorem detects_periodic {b : ℕ} {y : Test} (ht : OscillatoryOrAffineTail b y)
    (hv : ¬ Invisible y) :
    ∃ g ∈ directions (b + 8), g.ray.eval y ≠ 0 := by
  by_contra! hall
  have hd : y .defect = 0 := hall (direction []) (by simp [directions])
  have hs := extend_periodic ht (fun i n hn => isolate y n i
    fun m => hall _ (mem_directions (by omega) false i m))
  have ht' := extend_periodic (oscillatoryOrAffineTail_conferenceStepPullback ht 0)
    (fun i n hn => isolate (conferenceStepPullback 0 y) n i fun m => by
      have he := hall _ (mem_directions (n := n) (by omega) true i m)
      change (act _ (unit .defect)).eval y = 0 at he
      rw [act_append] at he
      rw [direction, act_append]
      exact he)
  have he : y (.block 0 0 0) + y (.block 1 0 0) + y (.block 2 0 0) = 0 := by
    have hx := hall _ (mem_directions (n := 0) (by omega) false 0 0)
    change (act _ (unit .defect)).eval y = 0 at hx
    rw [act_append] at hx
    change (opMaskF (opPerm _ (rotate 0)) 0).eval y = 0 at hx
    have h0 : rotate 0 = 1 := by ext; simp [rotate]
    rw [opMaskF_zero, h0, AppendixAPermTransport.opPerm_one, jacobi_pos, hd, ← hs] at hx
    simpa using hx
  apply hv
  refine ⟨by simp [balancedTest, rankTest, hd], fun i c n hc => ?_⟩
  have hn : y (.block i c n) = ((n : ℤ) + 1) * y (.block i 0 0) := by
    rw [← recurrence hs ht' he]
    fin_cases c <;> first | rfl | exact (hs i n).symm | contradiction
  unfold balancedTest
  rw [hn]
  fin_cases i
  · simp [rankTest]
    linear_combination ((n : ℤ) + 1) * he
  · simp [rankTest]
    ring
  · simp [rankTest]
    ring

def suite (n : ℕ) := directions (1 + 2 * n + 8)

theorem detects_sine {n : ℕ} {w : OpenPath} (hw : ValidDegrees w)
    (h : wordComplexity w ≤ n) :
    ∃ g ∈ suite n, g.ray.eval (pullbackOpenPath w sineTest) ≠ 0 := by
  have hv : ¬ Invisible (pullbackOpenPath w sineTest) := detected hw
  exact detects_periodic ((pullbackOpenPath_oscOrAffine_of_valid sine_gap hw).mono
    (by omega : 1 + 2 * wordComplexity w ≤ 1 + 2 * n)) hv

theorem avoid {n : ℕ} (ws : List OpenPath)
    (hw : ∀ w ∈ ws, ValidDegrees w ∧ wordComplexity w ≤ n) (r : MonodromyRecord) :
    ∃ s k, Perturb (suite n) r s k ∧ k ≤ ws.length ∧
      ∀ w ∈ ws, (applyOpenPath s w).eval sineTest ≠ 0 := by
  let ys := ws.map fun w ↦ pullbackOpenPath w sineTest
  have hd : Detects (suite n) ys := by
    intro y hy
    obtain ⟨w, h, rfl⟩ := List.mem_map.mp hy
    exact detects_sine (hw w h).1 (hw w h).2
  have hv : Variation (fun s ↦ ∃ k, Perturb (suite n) r s k ∧ k ≤ ys.length) ys :=
    variation_of_directions (u := r) hd fun _ k p hk ↦ ⟨k, p, hk⟩
  obtain ⟨s, ⟨k, p, hk⟩, he⟩ := hv.select
  refine ⟨s, k, p, by simpa only [ys, List.length_map] using hk, fun w h ↦ ?_⟩
  rw [← eval_pullbackOpenPath]
  exact he _ (List.mem_map_of_mem h)

end

end Paley.Arithmetic.MellinBlocks
