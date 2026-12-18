/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.LegendreHasse
public import Paley.Arithmetic.MellinRankBound
public import Paley.Basic.ConferenceMatrix
public import Paley.Higher.MomentsAndThinning
public import Paley.Quartet.PairChartMixed

import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unconditional Elimination of Legendre Hasse and Table 1 Assembly

Uses the unconditional Hasse bound (`Paley.Arithmetic.legendreHasseBound_proved`) and the
unconditional degenerate Mellin character bounds (`Paley.Arithmetic.norm_mellinSignedSum_one_le`,
`Paley.Arithmetic.norm_mellinSignedSum_quad_le`) to:
- Narrow the scalar character-sum hypothesis to nontrivial characters `η ^ 2 ≠ 1`
 (`NontrivialMellinBound → Quartet.MellinUniformBound`).
- Eliminate `LegendreHasseBound` from `ForcingNormBound`, `MixedFormVanishes`, and the conditional
 forcing assemblies for Table 1 Rows 5, 6, 7, and 10.
- Prove unconditionally that `thm:final` (`paleyCliqueConst < 11879 / 20000`) implies the exact
 frozen statement of Theorem 1.1 (`Paley.main`), as well as every coarser Table 1 bound.
-/

public section

namespace Paley.Higher

section MellinReduction

/-- Uniform Weil/Katz bound for the signed Mellin sum `h₀(η)` restricted to characters of order
greater than two (`η ^ 2 ≠ 1`); the degenerate cases `η = 1` and `η = χ` are proved
unconditionally in `Paley.Arithmetic.MellinRankBound`. -/
@[expose] def NontrivialMellinBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
    let hq4 : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
    ∀ η : MulChar (ZMod p) ℂ, η ^ 2 ≠ 1 → ‖Paley.mellinSignedSum (ZMod p) hq4 η‖ ≤ 2

/-- A multiplicative character `η : MulChar K ℂ` on a finite field satisfies `η ^ 2 = 1` if and
only if it is either the trivial character `1` or the quadratic character `χ`. -/
lemma mulChar_sq_eq_one_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (η : MulChar K ℂ) :
    η ^ 2 = 1 ↔ η = 1 ∨ η = MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ) := by
  constructor
  · intro hη
    by_cases h1 : η = 1
    · exact Or.inl h1
    · right
      have hη_sq_val : ∀ z : K, z ≠ 0 → η z ^ 2 = 1 := fun z hz => by
        have h1' : (η ^ 2) z = (1 : MulChar K ℂ) z := congrFun (congrArg DFunLike.coe hη) z
        rw [sq, MulChar.mul_apply, ← sq, MulChar.one_apply (isUnit_iff_ne_zero.mpr hz)] at h1'
        exact h1'
      ext x
      have hx : (x : K) ≠ 0 := x.ne_zero
      by_cases hsqx : IsSquare (x : K)
      · rcases hsqx with ⟨y, hy_eq⟩
        have hy : y ≠ 0 := fun h => hx (by simp [hy_eq, h])
        have hηy : η (x : K) = 1 := by
          rw [hy_eq, map_mul, ← sq]; exact hη_sq_val y hy
        have hχy : quadraticChar K (x : K) = 1 := by
          rw [hy_eq, ← sq]; exact quadraticChar_sq_one' hy
        simp [MulChar.ringHomComp_apply, hηy, hχy]
      · have hχx : quadraticChar K (x : K) = -1 :=
          (quadraticChar_neg_one_iff_not_isSquare.mpr hsqx)
        obtain ⟨u, hu0, hu_ne⟩ : ∃ u : K, u ≠ 0 ∧ η u ≠ 1 := by
          by_contra hall; push Not at hall
          apply h1
          ext z
          rw [hall (z : K) z.ne_zero, MulChar.one_apply z.isUnit]
        have hηu : η u = -1 := (sq_eq_one_iff.mp (hη_sq_val u hu0)).resolve_left hu_ne
        have hu_nsq : ¬ IsSquare u := by
          rintro ⟨y, rfl⟩
          have hy : y ≠ 0 := fun h => hu0 (by simp [h])
          exact hu_ne (by rw [map_mul, ← sq]; exact hη_sq_val y hy)
        have hχu : quadraticChar K u = -1 :=
          quadraticChar_neg_one_iff_not_isSquare.mpr hu_nsq
        have hmul_sq : IsSquare ((x : K) * u) := by
          have hχmul : quadraticChar K ((x : K) * u) = 1 := by
            rw [map_mul, hχx, hχu]; norm_num
          exact (quadraticChar_one_iff_isSquare (mul_ne_zero hx hu0)).mp hχmul
        rcases hmul_sq with ⟨y, hy⟩
        have hy0 : y ≠ 0 := fun h => mul_ne_zero hx hu0 (by simp [hy, h])
        have hprod : η (x : K) * η u = 1 := by
          rw [← map_mul, hy, map_mul, ← sq]; exact hη_sq_val y hy0
        have hηx : η (x : K) = -1 := by
          rw [hηu] at hprod; linear_combination -hprod
        simp [MulChar.ringHomComp_apply, hηx, hχx]
  · rintro (rfl | rfl)
    · simp
    · ext x
      have hx : (x : K) ≠ 0 := x.ne_zero
      rw [sq, MulChar.mul_apply, MulChar.ringHomComp_apply, MulChar.one_apply x.isUnit]
      have hsq : (quadraticChar K (x : K)) ^ 2 = 1 := quadraticChar_sq_one hx
      have hsqC : ((quadraticChar K (x : K) : ℂ) ^ 2) = 1 := by exact_mod_cast hsq
      simpa [sq] using hsqC

/-- `NontrivialMellinBound` (only characters with `η² ≠ 1`) implies `Quartet.MellinUniformBound`
(all characters), since `η = 1` and `η = χ` are proved unconditionally. -/
theorem mellinUniformBound_of_nontrivial (h : NontrivialMellinBound) :
    Quartet.MellinUniformBound := by
  intro p hp hp4 hq4 η
  by_cases hsq : η ^ 2 = 1
  · rcases (mulChar_sq_eq_one_iff η).mp hsq with rfl | rfl
    · exact Arithmetic.norm_mellinSignedSum_one_le hq4
    · exact Arithmetic.norm_mellinSignedSum_quad_le hq4
  · exact h p hp4 η hsq

/-- Uniform forcing operator norm bound requiring ONLY `NontrivialMellinBound`
(`LegendreHasseBound` is discharged unconditionally by `legendreHasseBound_proved`). -/
theorem forcingNormBound_of_nontrivialMellin (b lam gam eta : ℝ)
    (h : NontrivialMellinBound) :
    Quartet.ForcingNormBound b lam gam eta :=
  Quartet.forcingNormBound_of_bounds (mellinUniformBound_of_nontrivial h)
    Arithmetic.legendreHasseBound_proved

/-- Mixed-form decay (`lem:mixed`) requiring ONLY `NontrivialMellinBound`
(`LegendreHasseBound` is discharged unconditionally). -/
theorem mixedFormVanishes_of_nontrivialMellin {b lam gam eta z c₀ : ℝ} (hc₀ : 0 < c₀)
    (h : NontrivialMellinBound) :
    Quartet.MixedFormVanishes b lam gam eta z c₀ :=
  Quartet.mixedFormVanishes_of_bounds hc₀ (mellinUniformBound_of_nontrivial h)
    Arithmetic.legendreHasseBound_proved

/-- Row 5 (`thm:quartet`) requiring ONLY `NontrivialMellinBound` and `SignSpaceEdgeAt`. -/
theorem cliqueBound_c68634297_quartet_of_edge_nontrivial (h : NontrivialMellinBound)
    (hedge : Quartet.SignSpaceEdgeAt (Quartet.qParamB : ℝ) 0 0 0 (35330 / 100000)) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  Quartet.cliqueBound_c68634297_quartet_of_edge_mellin (mellinUniformBound_of_nontrivial h) hedge

/-- Row 6 (`thm:linear`) requiring ONLY `NontrivialMellinBound` and `SignSpaceEdgeAt`. -/
theorem cliqueBound_c68030_linear_of_edge_nontrivial (h : NontrivialMellinBound)
    (hedge : Quartet.SignSpaceEdgeAt (572792982099 / 1000000000000)
      (7389505918 / 1000000000000) 0 0 (35211 / 100000)) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  Quartet.cliqueBound_c68030_linear_of_edge_mellin (mellinUniformBound_of_nontrivial h) hedge

/-- Row 7 (`thm:dilation`) requiring ONLY `NontrivialMellinBound` and `SignSpaceEdgeAt`
(`LegendreHasseBound` discharged unconditionally). -/
theorem cliqueBound_c66605_dilation_of_edge_nontrivial (h : NontrivialMellinBound)
    (hedge : Quartet.SignSpaceEdgeAt (608788268242 / 1000000000000)
      (18185 / 1000000000000) (13878429826 / 1000000000000 / (1497 / 1000))
      (92075206593 / 1000000000000 / (1497 / 1000)) (393460531394 / 1000000000000)) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  Quartet.cliqueBound_c66605_dilation_of_edge_bounds (mellinUniformBound_of_nontrivial h)
    Arithmetic.legendreHasseBound_proved hedge

/-- Row 10 (`thm:semi`) requiring ONLY `NontrivialMellinBound` and `SignSpaceEdgeAt`
(`LegendreHasseBound` discharged unconditionally). -/
theorem cliqueBound_c64180_semicircle_of_edge_nontrivial (h : NontrivialMellinBound)
    (hedge : Quartet.SignSpaceEdgeAt (608788268242 / 1000000000000)
      (18185 / 1000000000000) (13878429826 / 1000000000000)
      (92075206593 / 1000000000000) (393460531394 / 1000000000000)) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  Quartet.cliqueBound_c64180_semicircle_of_edge_bounds (mellinUniformBound_of_nontrivial h)
    Arithmetic.legendreHasseBound_proved hedge

end MellinReduction

section MainAndHierarchy

/-- Unconditional implication `thm:final → thm:main`:
`paleyCliqueConst < 11879 / 20000` implies the exact frozen statement of Theorem 1.1 (`Paley.main`),
combining `Filter.eventually_lt_of_limsup_lt` with Paley self-complementarity
(`Basic.paleyGraph_indepNum_eq_cliqueNum`). -/
theorem main_of_final (h : paleyCliqueConst < ((11879 / 20000 : ℝ) : EReal)) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) := by
  have hev := Filter.eventually_lt_of_limsup_lt h
  rw [Filter.eventually_comap] at hev
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max P₀ 5, fun p hp hp4 hle => ?_⟩
  have hq4 : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  refine ⟨Basic.paleyGraph_indepNum_eq_cliqueNum hq4, ?_⟩
  have hltE :
      ((SimpleGraph.cliqueNum (paleyGraph (ZMod p) hq4) : ℝ) / Real.sqrt (p : ℝ) : EReal) <
        ((11879 / 20000 : ℝ) : EReal) :=
    hP₀ p ((le_max_left P₀ 5).trans hle) ⟨p, hp.out, hp4⟩ rfl
  have hlt : (SimpleGraph.cliqueNum (paleyGraph (ZMod p) hq4) : ℝ) / Real.sqrt (p : ℝ) <
      (11879 : ℝ) / 20000 := EReal.coe_lt_coe_iff.mp hltE
  have hp_pos : (0 : ℝ) < Real.sqrt (p : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 5)
      ((le_max_right P₀ 5).trans hle)))
  exact ((div_lt_iff₀ hp_pos).mp hlt).le

/-- End-to-end conditional proof of the exact frozen Theorem 1.1 (`Paley.main`) from the three
interval exclusions of Lemma 20.4 (`lem:three`) via `final_bound_of_three_exclusions`. -/
theorem main_of_three_exclusions (Realizes : ℝ → ℝ → Prop)
    (hlow : ∀ H, Realizes (11879 / 20000) H → 0 ≤ H → H ≤ 161 / 100000 → False)
    (hmid : ∀ H, Realizes (11879 / 20000) H → 161 / 100000 ≤ H → H ≤ 3 / 500 → False)
    (hhigh : ∀ Hr, Realizes (2969 / 5000) Hr → 3 / 500 ≤ Hr → False)
    (hexists : ((11879 / 20000 : ℝ) : EReal) ≤ paleyCliqueConst →
      ∃ H, Realizes (11879 / 20000) H ∧ 0 ≤ H)
    (hthin : ∀ H, Realizes (11879 / 20000) H → ∃ Hr, Realizes (2969 / 5000) Hr ∧
      2969 / 5000 * (H / (11879 / 20000) + 11879 / 20000 - 2969 / 5000) ≤ Hr) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_final (final_bound_of_three_exclusions Realizes hlow hmid hhigh hexists hthin)

/-- Monotonicity of Table 1: any strict upper bound `c_* < c₁` implies `c_* < c₂` for `c₁ ≤ c₂`. -/
lemma paleyCliqueConst_lt_of_lt_of_le {c₁ c₂ : ℝ}
    (h : paleyCliqueConst < (c₁ : EReal)) (hle : c₁ ≤ c₂) :
    paleyCliqueConst < (c₂ : EReal) :=
  lt_of_lt_of_le h (EReal.coe_le_coe_iff.mpr hle)

/-- `thm:final` (`c_* < 11879 / 20000 = 0.59395`) implies all intermediate Table 1 strict bounds
from Row 22 (`0.59455`) up through Row 6 (`0.68030`) and Row 12 (`5/8`). -/
theorem table1_strict_hierarchy_of_final
    (h : paleyCliqueConst < ((11879 / 20000 : ℝ) : EReal)) :
    paleyCliqueConst < ((59455 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59525 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59650 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59760 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59795 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5989 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5996 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6055 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6100 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6148 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) ∧
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  ⟨paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num),
   paleyCliqueConst_lt_of_lt_of_le h (by norm_num)⟩

end MainAndHierarchy

end Paley.Higher

end
