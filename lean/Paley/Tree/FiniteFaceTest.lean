/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Knot Test (`lem:knots`) and Two-Weight `5/8` Schur Reduction (`thm:two`)

Implements the finite multilinear knot-positivity test of Lemma 12.3 (`lem:knots`,
the manuscript ), the block Schur-complement quadratic-form
inequality used in Lemma 10.2 (`lem:branch`) and Theorem 14.3 (`thm:two`), and the complete
algebraic contradiction combining exterior and interior Schur bounds at `c = 5/8` :
- `exists_knot_convex`: every point in `[knots 0, knots (Fin.last (m + 1))]` is a convex combination
 of two consecutive knots `knots i.castSucc, knots i.succ`.
- `piecewiseMultilinear_ge_of_knots`, `piecewiseMultilinear_gt_of_knots`: a function separately
 affine on every knot cell attains its minimum over `[knots 0, knots (Fin.last (m + 1))]^n` at a
 knot tuple (`lem:knots`).
- `blockSchur_quad_ge`: if `⟨y, Q y⟩ + 2 ⟨y, B x⟩ + ⟨x, C x⟩ ≥ ε ‖x‖²` and `Q y = -B x`, then
 `⟨y, B x⟩ + ⟨x, C x⟩ ≥ ε ‖x‖²` (eliminating `Q⁻¹` without inverting `Q` explicitly).
- `twoWeight_interior_quad_identity`: exact algebraic cancellation of `y` and `h` in
 `𝔼[(1, m) K(t) (1, m)ᵀ] = 𝔼[k(t)] + 3 c x J / 2`.
- `twoWeight_exterior_minus_interior_ge`: completes the square using
 `p₀ (α - 3 c β / 4) ≥ (0.38 β / 2)²` and `lem:exmean` (`W₀ ≥ -3 c d / 4 - 0.38 √d`) to prove the
 strict contradiction in `thm:two`.
-/

open scoped BigOperators Matrix

public section

namespace Paley.Tree

section KnotMultilinear

/-- Every point `x ∈ [knots 0, knots (Fin.last (m + 1))]` on a monotone knot grid of `m + 2` knots
is a convex combination of two consecutive knots `knots i.castSucc` and `knots i.succ`. -/
theorem exists_knot_convex {m : ℕ} (knots : Fin (m + 2) → ℝ)
    (hmono : ∀ i : Fin (m + 1), knots i.castSucc ≤ knots i.succ)
    {x : ℝ} (hlo : knots 0 ≤ x) (hhi : x ≤ knots (Fin.last (m + 1))) :
    ∃ (i : Fin (m + 1)) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
      x = (1 - t) * knots i.castSucc + t * knots i.succ := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    by_cases heq : knots 0 = knots 1
    · refine ⟨0, by norm_num, by norm_num, ?_⟩
      have hx : x = knots 0 := le_antisymm (hhi.trans_eq heq.symm) hlo
      simp [hx]
    · have hlt : knots 0 < knots 1 := lt_of_le_of_ne (hmono 0) heq
      have hden : 0 < knots 1 - knots 0 := sub_pos.mpr hlt
      have h1 : knots (Fin.last (0 + 1)) = knots 1 := rfl
      refine ⟨(x - knots 0) / (knots 1 - knots 0),
        div_nonneg (sub_nonneg.mpr hlo) hden.le,
        (div_le_one hden).mpr (by linarith [hhi, h1]), ?_⟩
      change x = (1 - (x - knots 0) / (knots 1 - knots 0)) * knots 0 +
        (x - knots 0) / (knots 1 - knots 0) * knots 1
      field_simp [hden.ne']; ring
  | succ k ih =>
    by_cases hmid : x ≤ knots (Fin.last (k + 1)).castSucc
    · let knots' : Fin (k + 2) → ℝ := fun j => knots j.castSucc
      have hmono' : ∀ j : Fin (k + 1), knots' j.castSucc ≤ knots' j.succ := fun j => by
        simpa [knots'] using hmono j.castSucc
      obtain ⟨j, t, ht0, ht1, hx⟩ := ih knots' hmono' hlo hmid
      exact ⟨j.castSucc, t, ht0, ht1, hx⟩
    · push Not at hmid
      have hlt : knots (Fin.last (k + 1)).castSucc < knots (Fin.last (k + 1)).succ :=
        lt_of_lt_of_le hmid hhi
      have hden : 0 < knots (Fin.last (k + 1)).succ - knots (Fin.last (k + 1)).castSucc :=
        sub_pos.mpr hlt
      have hlast : knots (Fin.last (k + 1)).succ = knots (Fin.last (k + 1 + 1)) := rfl
      refine ⟨Fin.last (k + 1),
        (x - knots (Fin.last (k + 1)).castSucc) /
          (knots (Fin.last (k + 1)).succ - knots (Fin.last (k + 1)).castSucc),
        div_nonneg (sub_nonneg.mpr hmid.le) hden.le,
        (div_le_one hden).mpr (by linarith [hhi, hlast]), ?_⟩
      field_simp [hden.ne']; ring

/-- A function `Φ : (Fin n → ℝ) → ℝ` is separately affine on every knot cell of `knots` if
fixing all other coordinates and varying coordinate `r` along `[knots i, knots (i + 1)]`
is affine. -/
@[expose] def IsPiecewiseMultilinear {n m : ℕ} (knots : Fin (m + 2) → ℝ)
    (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (r : Fin n) (x : Fin n → ℝ),
    (∀ j, knots 0 ≤ x j ∧ x j ≤ knots (Fin.last (m + 1))) →
    ∀ (i : Fin (m + 1)) (t : ℝ), 0 ≤ t → t ≤ 1 →
      Φ (Function.update x r ((1 - t) * knots i.castSucc + t * knots i.succ)) =
        (1 - t) * Φ (Function.update x r (knots i.castSucc)) +
          t * Φ (Function.update x r (knots i.succ))

/-- Lemma 12.3 (`lem:knots`, non-strict version): a piecewise multilinear function bounded below by
`c` on all knot tuples is bounded below by `c` everywhere on `[knots 0, knots last]^n`. -/
theorem piecewiseMultilinear_ge_of_knots {n m : ℕ} {knots : Fin (m + 2) → ℝ}
    (hmono : ∀ i : Fin (m + 1), knots i.castSucc ≤ knots i.succ)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : IsPiecewiseMultilinear knots Φ) {c : ℝ}
    (hknots : ∀ idx : Fin n → Fin (m + 2), c ≤ Φ (fun j => knots (idx j))) :
    ∀ x : Fin n → ℝ, (∀ j, knots 0 ≤ x j ∧ x j ≤ knots (Fin.last (m + 1))) → c ≤ Φ x := by
  -- Induction on the number `k` of free (non-knot) coordinates `j.val < k`.
  have hknot_bounds : ∀ i : Fin (m + 2),
      knots 0 ≤ knots i ∧ knots i ≤ knots (Fin.last (m + 1)) := by
    have hle : ∀ a b : Fin (m + 2), a ≤ b → knots a ≤ knots b := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      induction d generalizing a b with
      | zero =>
        have : a = b := Fin.ext (by omega)
        rw [this]
      | succ d ih =>
        have hlt : a.val < m + 1 := by omega
        let a' : Fin (m + 1) := ⟨a.val, hlt⟩
        have h1 : knots a ≤ knots a'.succ := by
          simpa [a'] using hmono a'
        have h2 : knots a'.succ ≤ knots b := ih a'.succ b (by change a.val + 1 ≤ b.val; omega)
          (by change b.val = (a.val + 1) + d; omega)
        exact h1.trans h2
    intro i
    exact ⟨hle 0 i (Fin.zero_le i), hle i (Fin.last (m + 1)) (Fin.le_last i)⟩
  have hind : ∀ k : ℕ, k ≤ n → ∀ x : Fin n → ℝ,
      (∀ j, knots 0 ≤ x j ∧ x j ≤ knots (Fin.last (m + 1))) →
      (∀ j : Fin n, k ≤ j.val → ∃ idx : Fin (m + 2), x j = knots idx) →
      c ≤ Φ x := by
    intro k
    induction k with
    | zero =>
      intro _ x _ htail
      have hidx : ∀ j : Fin n, ∃ idx : Fin (m + 2), x j = knots idx := fun j =>
        htail j (Nat.zero_le _)
      choose idx hidx_eq using hidx
      have hx_eq : x = fun j => knots (idx j) := funext hidx_eq
      rw [hx_eq]
      exact hknots idx
    | succ k ih =>
      intro hkn x hx htail
      let r : Fin n := ⟨k, hkn⟩
      obtain ⟨i, t, ht0, ht1, hxr⟩ := exists_knot_convex knots hmono (hx r).1 (hx r).2
      have hupd_eq : Function.update x r ((1 - t) * knots i.castSucc + t * knots i.succ) = x := by
        ext j
        by_cases hj : j = r
        · subst hj; simp [hxr]
        · simp [hj]
      rw [← hupd_eq, hΦ r x hx i t ht0 ht1]
      have hleft : c ≤ Φ (Function.update x r (knots i.castSucc)) := by
        refine ih (by omega) _ (fun j => ?_) (fun j hj => ?_)
        · by_cases h : j = r
          · subst h; simp [hknot_bounds]
          · simp [h, hx j]
        · by_cases h : j = r
          · subst h; exact ⟨i.castSucc, by simp⟩
          · have hgt : k + 1 ≤ j.val := by
              have hne : j.val ≠ k := fun heq => h (Fin.ext heq)
              omega
            simpa [h] using htail j hgt
      have hright : c ≤ Φ (Function.update x r (knots i.succ)) := by
        refine ih (by omega) _ (fun j => ?_) (fun j hj => ?_)
        · by_cases h : j = r
          · subst h; simp [hknot_bounds]
          · simp [h, hx j]
        · by_cases h : j = r
          · subst h; exact ⟨i.succ, by simp⟩
          · have hgt : k + 1 ≤ j.val := by
              have hne : j.val ≠ k := fun heq => h (Fin.ext heq)
              omega
            simpa [h] using htail j hgt
      nlinarith
  intro x hx
  exact hind n le_rfl x hx fun j hj => absurd hj (not_le_of_gt j.isLt)

/-- Lemma 12.3 (`lem:knots`, strict version): if a piecewise multilinear function is strictly
positive on all knot tuples, it is bounded below by its positive minimum on the knot grid. -/
theorem piecewiseMultilinear_gt_of_knots {n m : ℕ} {knots : Fin (m + 2) → ℝ}
    (hmono : ∀ i : Fin (m + 1), knots i.castSucc ≤ knots i.succ)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : IsPiecewiseMultilinear knots Φ) {c : ℝ}
    (hknots : ∀ idx : Fin n → Fin (m + 2), c < Φ (fun j => knots (idx j))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin n → ℝ,
      (∀ j, knots 0 ≤ x j ∧ x j ≤ knots (Fin.last (m + 1))) → c + δ ≤ Φ x := by
  let S : Finset (Fin n → Fin (m + 2)) := Finset.univ
  have hne : S.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨idx₀, _, hmin⟩ := S.exists_min_image (fun idx => Φ (fun j => knots (idx j))) hne
  refine ⟨Φ (fun j => knots (idx₀ j)) - c, sub_pos.mpr (hknots idx₀), ?_⟩
  have hge := piecewiseMultilinear_ge_of_knots hmono hΦ (c := Φ (fun j => knots (idx₀ j)))
    (fun idx => hmin idx (Finset.mem_univ _))
  intro x hx
  linarith [hge x hx]

end KnotMultilinear

section BlockSchurAndTwoWeight

/-- Elementary block Schur-complement quadratic-form inequality:
if `⟨y, Q y⟩ + 2 ⟨y, B x⟩ + ⟨x, C x⟩ ≥ ε ‖x‖²` for all `y, x` and `Q y = -B x`,
then `⟨y, B x⟩ + ⟨x, C x⟩ ≥ ε ‖x‖²` (equivalently `-⟨B x, Q⁻¹ B x⟩ + ⟨x, C x⟩ ≥ ε ‖x‖²`). -/
theorem blockSchur_quad_ge {d k : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin k) ℝ} {C : Matrix (Fin k) (Fin k) ℝ} {ε : ℝ}
    (hblock : ∀ (y : Fin d → ℝ) (x : Fin k → ℝ),
      ε * dotProduct x x ≤
        dotProduct y (Q *ᵥ y) + 2 * dotProduct y (B *ᵥ x) + dotProduct x (C *ᵥ x))
    {x : Fin k → ℝ} {y : Fin d → ℝ} (hsolve : Q *ᵥ y = -(B *ᵥ x)) :
    ε * dotProduct x x ≤ dotProduct y (B *ᵥ x) + dotProduct x (C *ᵥ x) := by
  have h := hblock y x
  rw [hsolve, dotProduct_neg] at h
  linarith

/-- Exact quadratic-form cancellation for the interior `2 × 2` matrix `K(t)` in Theorem 14.3
(`thm:two`):
writing `K(t) = [[k(t) + y D, (-y + (3 c x / 2 - h) D) / 2], [(-y + (3 c x / 2 - h) D) / 2, h]]`,
the quadratic form `(1, m) K(t) (1, m)ᵀ` expands to
`k(t) + y (D - m) + (3 c x / 2 - h) (m D) + h m²`,
so taking expectations with `𝔼[D] = 𝔼[m] = d` and `𝔼[m D] = 𝔼[m²] = J` yields
`𝔼[k(t)] + 3 c x J / 2`. -/
theorem twoWeight_interior_quad_identity (kVal y c x h D m : ℝ) :
    (kVal + y * D) + 2 * (((-y + (3 * c * x / 2 - h) * D) / 2) * m) + h * m ^ 2 =
      kVal + y * (D - m) + (3 * c * x / 2 - h) * (m * D) + h * m ^ 2 := by
  ring

/-- Completing-the-square lower bound for the exterior-minus-interior gap in Theorem 14.3
(`thm:two`):
if `p₀ > 0`, `β > 0`, `p₀ (α - 3 c β / 4) ≥ (0.38 β / 2)²`, `d ≥ 0`, and
`W₀ ≥ -3 c d / 4 - 0.38 √d` (Lemma 14.2 `lem:exmean`), then
`a ((1 - c² + 3 c d) / 4) + β W₀ + 2 x ((1 - c²) d / 4 + 3 c J / 4) ≥`
`(a (1 - c² + 3 c d) / 4 + x (1 - c²) d / 2 - α d - p₀) + 3 c x J / 2`. -/
theorem twoWeight_exterior_ge_interior_expectation
    {c α p₀ a β x d J W₀ : ℝ}
    (hp₀ : 0 < p₀) (hβ : 0 < β) (hd : 0 ≤ d)
    (hdisc : ((38 / 100 : ℝ) * β / 2) ^ 2 ≤ p₀ * (α - 3 * c * β / 4))
    (hexmean : -3 * c * d / 4 - (38 / 100 : ℝ) * Real.sqrt d ≤ W₀) :
    (a * (1 - c ^ 2 + 3 * c * d) / 4 + x * (1 - c ^ 2) * d / 2 - α * d - p₀) +
        3 * c * x * J / 2 ≤
      a * ((1 - c ^ 2 + 3 * c * d) / 4) + β * W₀ +
        2 * x * ((1 - c ^ 2) * d / 4 + 3 * c * J / 4) := by
  have hβW : β * (-3 * c * d / 4 - (38 / 100 : ℝ) * Real.sqrt d) ≤ β * W₀ :=
    mul_le_mul_of_nonneg_left hexmean hβ.le
  have hsq : 0 ≤ (α - 3 * c * β / 4) * d - (38 / 100 : ℝ) * β * Real.sqrt d + p₀ := by
    have hsd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd
    have hquad : 0 ≤ (p₀ - ((38 / 100 : ℝ) * β / 2) * Real.sqrt d) ^ 2 +
        (p₀ * (α - 3 * c * β / 4) - ((38 / 100 : ℝ) * β / 2) ^ 2) * Real.sqrt d ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    have hexpand : p₀ * ((α - 3 * c * β / 4) * d - (38 / 100 : ℝ) * β * Real.sqrt d + p₀) =
        (p₀ - ((38 / 100 : ℝ) * β / 2) * Real.sqrt d) ^ 2 +
          (p₀ * (α - 3 * c * β / 4) - ((38 / 100 : ℝ) * β / 2) ^ 2) * Real.sqrt d ^ 2 := by
      linear_combination (p₀ * (α - 3 * c * β / 4)) * (-hsd)
    nlinarith [hquad, hexpand, hp₀]
  linarith

/-- Contradiction assembly for Theorem 14.3 (`thm:two`):
combining the exterior Schur lower bound (`≥ a 𝔼[‖w‖²] + β W₀ + 2 x 𝔼[⟨w, w'⟩]`),
the interior Schur lower bound (`≥ -(𝔼[k] + 3 c x J / 2) + ε`), and
`twoWeight_exterior_ge_interior_expectation` contradicts `E_ext + E_int ≤ 0` whenever `ε > 0`. -/
theorem twoWeight_contradiction
    {c α p₀ a β x d J W₀ E_ext E_int ε : ℝ}
    (hp₀ : 0 < p₀) (hβ : 0 < β) (hd : 0 ≤ d) (hε : 0 < ε)
    (hdisc : ((38 / 100 : ℝ) * β / 2) ^ 2 ≤ p₀ * (α - 3 * c * β / 4))
    (hexmean : -3 * c * d / 4 - (38 / 100 : ℝ) * Real.sqrt d ≤ W₀)
    (hext : a * ((1 - c ^ 2 + 3 * c * d) / 4) + β * W₀ +
        2 * x * ((1 - c ^ 2) * d / 4 + 3 * c * J / 4) ≤ E_ext)
    (hint : -(a * (1 - c ^ 2 + 3 * c * d) / 4 + x * (1 - c ^ 2) * d / 2 - α * d - p₀ +
        3 * c * x * J / 2) + ε ≤ E_int)
    (htotal : E_ext + E_int ≤ 0) : False := by
  have hgap := twoWeight_exterior_ge_interior_expectation (a := a) (x := x) (J := J)
    hp₀ hβ hd hdisc hexmean
  linarith

end BlockSchurAndTwoWeight

end Paley.Tree

end
