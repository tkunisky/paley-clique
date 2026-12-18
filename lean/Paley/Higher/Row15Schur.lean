/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15OuterTests

import Mathlib.Tactic

/-!
Eliminating the four source variables
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row15 Finset

open Matrix

/-- The strict Schur inequality for either embedding. -/
theorem outer_schur {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    {J : Matrix (Fin 4) (Fin 2) ℝ} {K : Square 2}
    (h : (twoCopiesOuter (V s) R H J K).PosDef)
    {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    ((R * J) *ᵥ x) ⬝ᵥ (V s)⁻¹ *ᵥ (R * J) *ᵥ x <
      x ⬝ᵥ (Jᵀ * (R - H) * J + K) *ᵥ x := by
  let b := (R * J) *ᵥ x
  let y := -((V s)⁻¹ *ᵥ b)
  have hn : Sum.elim y x ≠ 0 := by
    intro he
    exact hx (funext fun i => congrFun he (.inr i))
  have hv := V_posDef s hs
  have he : V s *ᵥ y = -b := by
    rw [show y = -((V s)⁻¹ *ᵥ b) from rfl, mulVec_neg, mulVec_mulVec,
      mul_nonsing_inv _ ((V s).isUnit_iff_isUnit_det.mp hv.isUnit), one_mulVec]
  have hp := h.dotProduct_mulVec_pos hn
  rw [star_trivial, twoCopiesOuter_quad (isHermitian_iff_isSymm.mp R_posDef.isHermitian),
    he, dotProduct_neg] at hp
  change b ⬝ᵥ _ < _
  rw [dotProduct_comm]
  simp only [y, b, neg_dotProduct] at hp ⊢
  linarith only [hp]

/-- Energy before adding the separate cubic contrast. The argument is in `[-2,2]`. -/
def energyAt (t : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  v ⬝ᵥ (twoCopiesG R (V (t/2))⁻¹ - H) *ᵥ v

private lemma energy_strict {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2)
    {J : Matrix (Fin 4) (Fin 2) ℝ} {K : Square 2}
    (h : (twoCopiesOuter (V (t / 2)) R H J K).PosDef)
    {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < energyAt t (J *ᵥ x) + x ⬝ᵥ K *ᵥ x := by
  have hr := (isHermitian_iff_isSymm.mp R_posDef.isHermitian).eq
  have hp := outer_schur ⟨by linarith [ht.1], by linarith [ht.2]⟩ h hx
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm _ (J *ᵥ x)] at hp
  rw [energyAt, twoCopiesG, sub_mulVec, dotProduct_sub, sub_mulVec, dotProduct_sub,
    ← mulVec_mulVec, ← mulVec_mulVec]
  have hmove (y z : Fin 4 → ℝ) : y ⬝ᵥ R *ᵥ z = (R *ᵥ y) ⬝ᵥ z := by
    simpa only [hr] using (dotProduct_transpose_mulVec R y z).trans (dotProduct_comm ..)
  rw [hmove _ ((V (t/2))⁻¹ *ᵥ _)]
  simp only [sub_mulVec, dotProduct_sub] at hp
  linarith only [hp]

theorem interior_energy {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) (m : ℝ) :
    0 < energyAt t ![1, t-c15, c15, c15*m] + ![1, m] ⬝ᵥ k15 t *ᵥ ![1, m] := by
  have hp := interior_posDef (t/2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [interior, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hp
  have hn : ![1, m] ≠ (0 : Fin 2 → ℝ) := fun he => one_ne_zero (congrFun he 0)
  simpa only [twoCopiesW_mulVec] using energy_strict ht hp hn

theorem exterior_energy {s : ℝ} (hs : s ∈ Set.Icc (-2 : ℝ) 2) (w w' : ℝ) :
    a15 * w^2 + β15 * (s * w^2) + 2 * x15 * (w * w') ≤
      energyAt s ![0, 0, w, w'] := by
  have hp := exterior_posDef (s/2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [exterior, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hp
  by_cases hn : ![w, w'] = (0 : Fin 2 → ℝ)
  · have hw : w = 0 := congrFun hn 0
    have hw' : w' = 0 := congrFun hn 1
    rw [← twoCopiesY_mulVec, hn, hw, hw']
    simp [energyAt]
  have he := energy_strict hs hp hn
  rw [twoCopiesY_mulVec, neg_mulVec, dotProduct_neg, b15, twoCopiesB_quad,
    ← sub_eq_add_neg] at he
  exact (sub_pos.mp he).le

end

end Paley.Higher.ResidualTree
