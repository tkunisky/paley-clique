/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExteriorAndBoxDischarge

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete columns `a'`, `v'` and seven more box bounds of the final `0.59395` input

`FinalExteriorDischarge.FinalConcreteInput` reduces `Paley.main` at `0.59395` to chart cores,
exterior trace limits, `ConcreteGramLimits` with two free columns `u`, `v`, the trace limits
`ExteriorGramLimits` of the seven exterior vectors, and the box bounds of the slots of
`[7, 56)` outside its fourteen `boxSlots`.
This file fixes the two columns to the paper's `a'` and `v'` (Appendix E, `app:projections`)
and derives seven more box bounds.

Throughout, `S` is a clique of `ℙ¹(K)` with `p = |K| ≡ 1 (mod 4)`, `E = Sᶜ`,
`W = U b - c_p b`, `R_{ij} = U (s_i s_j W)` (`LastCross.R`) with the padded signs `s_i`, and
`H_{2j} = moment S j`.

* The columns (`condA`, `condV`): `a' = 𝔼_j 𝔼_i R_{ij}` and `v' = 𝔼_j 𝔼_i s_i s_j R_{ij}` on
 `E`, with `i`, `j` uniform on `S`.
 Since `U` is a symmetric involution and `|s_i| ≤ 1`, `‖R_{ij}‖² ≤ ‖W‖² = 1 - c_p²`, so
 `∑_E v'² ≤ 1 - c_p²` by Jensen (`sum_condV_sq_le`, `gramCStar_condV_le`).
 Since `U W = -c_p W` off the clique (`projU_extW_of_not_mem`) and `𝔼_i C_{zi} = f_z`,
 `C_*(W, a') = -c_p H₄` exactly (`gramCStar_W_condA`), and `D_*(a', a') = Y₁[1,1]`
 (`gramDStar_condA`).
* `SharpGramLimits`: `ConcreteGramLimits` with `u = a'`, `v = v'`, without the `(0, 1)` and
 `(1, 0)` entries of `C_*` (now derived from `e.hH` and `c_p → c`), and with the `(1, 1)`
 entry of `D_*` stated as the trace limit `Y₁[1,1] → m 25`, the field `hY` of
 `LowJensenTraces`.
 The limit of `C_*(v', v')` gives `gramC 2 2 ≤ 1 - c²` (`gramC_two_two_le`).
* `Δ ≤ (2 + |c|)²` (`ChartCore.delta_le`): `Δ = 𝔼 (t - c)²` with `t ∈ [-2, 2]` almost surely
 under a probability measure; at the three intervals `|c| ≤ 1`, so `Δ ≤ 9`.
* Box bounds (`moreBox`), for `0.59 ≤ c ≤ 0.6`, `(H / c)² ≤ b ≤ 8 / 5` and `Δ ≤ 9`:
 - `L₀` (slot 13) and `(Y₁)₂₂` (slot 27) from `gramC 2 2 ≤ 1 - c²`, the diagonals of `C`
 (`= D + (C - D)`), `C - D` and `D`, and the cross bound `|T₀ - c H₆| ≤ H / c`;
 - `J₀` (slot 12) from the minor `C₁₂² ≤ C₁₁ C₂₂`;
 - `(Y₁)₁₂`, `(Y₂)₂₃` (slots 26, 37) from the minors `D₁₂²`, `D₂₃²` of `D`;
 - `P₀` (slot 21) from the Hölder bound `P₀³ ≤ (1 - c²) H₆ H Δ ≤ 9`;
 - `t₃` (slot 22) from the minor `BN² ≤ BB · NN` of the exterior Gram block,
 `t₃² ≤ M₂ c² (b - (XX₄)₀₀) ≤ 2`.
* Reduction (`FinalSharpConcreteInput`, `main_of_sharpInput`): `Paley.main` at `0.59395`, the
 Table 1 cascade (Rows 6–22) and Row 12 follow from chart cores, exterior trace limits
 (including `BT → m 2`), `SharpGramLimits`, `ExteriorGramLimits`, the box bounds outside
 `boxSlots ∪ moreSlots`, the long box bounds and, on the first interval, `t₃ → m 22` only
 (`Y₁[1,1] → m 25` is now part of `SharpGramLimits`).

What is not proved here, and remains as hypotheses of `FinalSharpConcreteInput`:

* `ChartCore`, the trace limits of `ExteriorTraceLimits` and `BT → m 2`.
* `m 0 = 1`; the entries of `C_*` that involve `a'` or `v'`, other than `(W, a')` (slots 4,
 7, 9–13); the entries of `D_*` that involve `a'`, `v'` other than `(a', a')`, and the
 trace `Y₁[1,1] → m 25`; the two-matrix limits `hL`, `hM`.
* `ExteriorGramLimits` unchanged: the seventh vector `N`, the thirteen off-diagonal limits
 that are not finite-field identities (none of them is an exact identity in terms of the
 traces of `ExteriorTraceLimits`), and the five diagonal bounds.
* The box bounds of the twenty-eight slots of `[7, 56)` outside `boxSlots ∪ moreSlots`
 (slots 14–20, 23, 24, 29, 31–33, 35, 39–45, 47, 49–54, none of which enters the blocks `C`,
 `D`, `K` or the exterior block), and the long box bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalConcreteBoxes

open Filter Finset Matrix Topology
open Paley.Spectral Paley.Tree Paley.Higher.Exterior Paley.Higher.LastCross
open scoped BigOperators

/-! ## The columns `a'` and `v'` at a finite field -/

section FiniteField

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] (S : Finset (Option K))

/-- The column `a' = 𝔼_j 𝔼_i R_{ij}` of `app:projections`, on the exterior. -/
def condA (z : ↥(Sᶜ)) : ℝ := 𝔼 j : S, 𝔼 i : S, R S i j z.val

/-- The column `v' = 𝔼_j 𝔼_i s_i s_j R_{ij}` of `app:projections`, on the exterior, with the
padded signs `s_i = sign S i`. -/
def condV (z : ↥(Sᶜ)) : ℝ := 𝔼 j : S, 𝔼 i : S, sign S i z.val * sign S j z.val * R S i j z.val

variable {S}

theorem sign_sq_le (hq : Fintype.card K % 4 = 1) (i z : Option K) : sign S i z ^ 2 ≤ 1 := by
  unfold sign
  split_ifs
  · norm_num
  · simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (conf_abs_le hq z i) 2

theorem sq_mul_sq_le_one {x y : ℝ} (hx : x ^ 2 ≤ 1) (hy : y ^ 2 ≤ 1) : x ^ 2 * y ^ 2 ≤ 1 :=
  (mul_le_mul hx hy (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- `‖R_{ij}‖² ≤ ‖W‖² = 1 - c_p²`: `U` is an orthogonal involution and the signs are bounded
by one. -/
theorem sum_R_sq_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hS : S.Nonempty) (i j : Option K) :
    ∑ z, R S i j z ^ 2 ≤ 1 - cliqueCp S ^ 2 := by
  have h := dotProduct_projU_mulVec hq (sign S i * sign S j * extW S)
    (sign S i * sign S j * extW S)
  rw [← dotProduct_extW_self hq hc hS]
  simp only [R, dotProduct, ← sq] at h ⊢
  rw [h]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [Pi.mul_apply]
  have hi := sign_sq_le (S := S) hq i z
  have hj := sign_sq_le (S := S) hq j z
  have he : (sign S i z * sign S j z * extW S z) ^ 2 =
      sign S i z ^ 2 * sign S j z ^ 2 * extW S z ^ 2 := by ring
  rw [he]
  exact mul_le_of_le_one_left (sq_nonneg _) (sq_mul_sq_le_one hi hj)

/-- `∑_{z ∉ S} v'_z² ≤ 1 - c_p²`. -/
theorem sum_condV_sq_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hS : S.Nonempty) :
    ∑ z, condV S z ^ 2 ≤ 1 - cliqueCp S ^ 2 := by
  let _ : Nonempty S := hS.to_subtype
  have hJ := jensen_chain (Sᶜ) (fun _ => (1 : ℝ))
    (fun z (i j : S) => sign S i z * sign S j z * R S i j z)
  simp only [one_pow, one_mul] at hJ
  have h1 : ∑ z, condV S z ^ 2 =
      ∑ z ∈ Sᶜ, (𝔼 j : S, 𝔼 i : S, sign S i z * sign S j z * R S i j z) ^ 2 := by
    rw [← Finset.sum_coe_sort (Sᶜ)]
    rfl
  have h2 : ∑ z ∈ Sᶜ, (𝔼 j : S, 𝔼 i : S, (sign S i z * sign S j z * R S i j z) ^ 2) ≤
      ∑ z ∈ Sᶜ, (𝔼 j : S, 𝔼 i : S, R S i j z ^ 2) := by
    refine Finset.sum_le_sum fun z _ => expect_le_expect fun j _ => expect_le_expect fun i _ => ?_
    have he : (sign S i z * sign S j z * R S i j z) ^ 2 =
        sign S i z ^ 2 * sign S j z ^ 2 * R S i j z ^ 2 := by ring
    rw [he]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (sq_mul_sq_le_one (sign_sq_le hq _ _) (sign_sq_le hq _ _))
  have h3 : ∑ z ∈ Sᶜ, (𝔼 j : S, 𝔼 i : S, R S i j z ^ 2) ≤ 1 - cliqueCp S ^ 2 := by
    simp_rw [← Finset.expect_sum_comm]
    refine expect_le univ_nonempty fun j _ => expect_le univ_nonempty fun i _ => ?_
    refine le_trans ?_ (sum_R_sq_le hq hc hS i j)
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  rw [h1]
  exact (hJ.1.trans hJ.2).trans (h2.trans h3)

/-- `C_*(v', v') = ∑_{z ∉ S} v'_z² ≤ 1 - c_p²` at every finite field. -/
theorem gramCStar_condV_le (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hS : S.Nonempty)
    (W a : ↥(Sᶜ) → ℝ) :
    gramCStar univ (FinalExteriorDischarge.extBias S) W a (condV S) 2 2 ≤ 1 - cliqueCp S ^ 2 := by
  rw [FinalExteriorDischarge.gramCStar_apply]
  refine le_trans (le_of_eq ?_) (sum_condV_sq_le hq hc hS)
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [exteriorGramRow, sq]

/-- `D_*(a', a') = Y₁[1,1]`: the `(1, 1)` entry of `D_*` with the concrete column `a'` is the
trace of `LowJensenTraces.hY`. -/
theorem gramDStar_condA (W v : ↥(Sᶜ) → ℝ) :
    gramDStar univ (FinalExteriorDischarge.extBias S) W (condA S) v 1 1 = Y₁₁ S := by
  rw [FinalExteriorDischarge.gramDStar_apply, Y₁₁, ← Finset.sum_coe_sort (Sᶜ)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [exteriorGramRow, FinalExteriorDischarge.extBias, biasSq, condA, sq]

/-- `U W = -c_p W` off the clique, from `U² = 1` and `W = U b - c_p b`. -/
theorem projU_extW_of_not_mem (hq : Fintype.card K % 4 = 1) {z : Option K} (hz : z ∉ S) :
    (projU K *ᵥ extW S) z = -cliqueCp S * extW S z := by
  have h : projU K *ᵥ extW S = cliqueVec S - cliqueCp S • (projU K *ᵥ cliqueVec S) := by
    rw [extW, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, projU_mul_self hq,
      Matrix.one_mulVec]
  rw [h]
  simp [extW, cliqueVec, hz]

/-- `⟨W, R_{ij}⟩_E = -c_p ∑_{z ∉ S} C_{zi} C_{zj} W_z²`. -/
theorem sum_extProjW_mul_R (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (i j : Option K) :
    ∑ z : ↥(Sᶜ), extProjW S z * R S i j z.val =
      -cliqueCp S * ∑ z : ↥(Sᶜ), projConfR K z.val i * projConfR K z.val j * extProjW S z ^ 2 := by
  set x := sign S i * sign S j * extW S with hx
  have hW (z : Option K) (hz : z ∉ Sᶜ) : extW S z = 0 :=
    extW_eq_zero_on_clique hq hc (by simpa using hz)
  have hUU : projU K *ᵥ (projU K *ᵥ extW S) = extW S := by
    rw [Matrix.mulVec_mulVec, projU_mul_self hq, Matrix.one_mulVec]
  have hdot := dotProduct_projU_mulVec hq (projU K *ᵥ extW S) x
  rw [hUU] at hdot
  have h1 : ∑ z : ↥(Sᶜ), extProjW S z * R S i j z.val = extW S ⬝ᵥ (projU K *ᵥ x) := by
    rw [dotProduct, ← Finset.sum_subset (subset_univ (Sᶜ)) fun z _ hz => by
      rw [hW z hz, zero_mul], ← Finset.sum_coe_sort (Sᶜ)]
    rfl
  have h2 : (projU K *ᵥ extW S) ⬝ᵥ x = ∑ z : ↥(Sᶜ), (projU K *ᵥ extW S) z.val * x z.val := by
    rw [dotProduct, ← Finset.sum_subset (subset_univ (Sᶜ)) fun z _ hz => by
      rw [hx, Pi.mul_apply, hW z hz, mul_zero, mul_zero], ← Finset.sum_coe_sort (Sᶜ)]
  rw [h1, hdot, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : z.val ∉ S := mem_compl.mp z.property
  rw [projU_extW_of_not_mem hq hz, hx]
  simp only [Pi.mul_apply, sign, hz, ite_false, extProjW]
  ring

/-- `C_*(W, a') = -c_p H₄` at every finite field. -/
theorem gramCStar_W_condA (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hS : S.Nonempty)
    (v : ↥(Sᶜ) → ℝ) :
    gramCStar univ (FinalExteriorDischarge.extBias S) (extProjW S) (condA S) v 0 1 =
      -cliqueCp S * moment S 2 := by
  let _ : Nonempty S := hS.to_subtype
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hcard : (Fintype.card S : ℝ) = S.card := by rw [Fintype.card_coe]
  have hf (z : Option K) : ∑ i : S, projConfR K z i = S.card * cliqueBias K S z := by
    rw [cliqueBias, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    exact Finset.sum_coe_sort S (fun a => projConfR K z a)
  rw [FinalExteriorDischarge.gramCStar_apply]
  simp only [exteriorGramRow, cons_val_zero, cons_val_one]
  have h1 : ∑ z : ↥(Sᶜ), extProjW S z * condA S z =
      𝔼 j : S, 𝔼 i : S, ∑ z : ↥(Sᶜ), extProjW S z * R S i j z.val := by
    simp only [condA, Finset.mul_expect, ← Finset.expect_sum_comm]
  rw [h1]
  simp only [sum_extProjW_mul_R hq hc]
  rw [show moment S 2 = _ from
    (FinalExteriorDischarge.sum_biasSq_pow_mul_extProjW_sq hS 1).symm, Finset.mul_sum]
  simp only [Fintype.expect_eq_sum_div_card, hcard, Finset.mul_sum, Finset.sum_div]
  have hswap (F : S → S → ↥(Sᶜ) → ℝ) : ∑ j, ∑ i, ∑ z, F j i z = ∑ z, ∑ j, ∑ i, F j i z :=
    calc ∑ j, ∑ i, ∑ z, F j i z = ∑ j, ∑ z, ∑ i, F j i z :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ z, ∑ j, ∑ i, F j i z := Finset.sum_comm
  refine (hswap _).trans (Finset.sum_congr rfl fun z _ => ?_)
  have he : ∑ j : S, ∑ i : S, -cliqueCp S * (projConfR K z.val i * projConfR K z.val j *
      extProjW S z ^ 2) / S.card / S.card =
      -cliqueCp S * extProjW S z ^ 2 * ((∑ i : S, projConfR K z.val i) *
        (∑ j : S, projConfR K z.val j)) / S.card / S.card := by
    rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [he, hf, biasSq, pow_one]
  field_simp

theorem gramCStar_condA_W (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hS : S.Nonempty)
    (v : ↥(Sᶜ) → ℝ) :
    gramCStar univ (FinalExteriorDischarge.extBias S) (extProjW S) (condA S) v 1 0 =
      -cliqueCp S * moment S 2 := by
  rw [← gramCStar_W_condA hq hc hS v, FinalExteriorDischarge.gramCStar_apply,
    FinalExteriorDischarge.gramCStar_apply]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

end FiniteField

/-! ## Gram trace limits with the concrete columns -/

section SharpGram

open FinalCliqueChartBridge FinalSlotIdentification FinalAssembly FinalResidualBridge
  FinalExteriorDischarge

/-- `ConcreteGramLimits` with the columns fixed to `a'` and `v'` of `app:projections`.
The `(1, 1)` entry of `D_*` is then the trace `Y₁[1,1]` (`gramDStar_condA`), so its limit
hypothesis is stated as `hY`, the same field as in `LowJensenTraces`. -/
structure SharpGramLimits (a : Replay) (m : Fin 64 → ℝ) (e : ExteriorTraceLimits a m) :
    Prop where
  one : m 0 = 1
  hC : ∀ j k : Fin 4, FreeIdx j k → ¬ (j = 0 ∧ k = 1) → ¬ (j = 1 ∧ k = 0) →
    Tendsto (fun i => gramCStar univ (extBias (e.S i)) (extProjW (e.S i)) (condA (e.S i))
      (condV (e.S i)) j k) e.l
      (𝓝 (gramC a.q.c (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13) j k))
  hD : ∀ j k : Fin 4, FreeIdx j k → ¬ (j = 1 ∧ k = 1) →
    Tendsto (fun i => gramDStar univ (extBias (e.S i)) (extProjW (e.S i)) (condA (e.S i))
      (condV (e.S i)) j k) e.l
      (𝓝 (gramD a.q.c (m 1) (m 9) (m 55) (m 10) (m 11) (m 25) (m 26) (m 27) (m 36) (m 37) j k))
  hY : Tendsto (fun i => Y₁₁ (e.S i)) e.l (𝓝 (m 25))
  hL : Tendsto (fun i => sampleMean (fun j =>
    let L := twoImages (cliqueBMat (e.S i)) (cliqueDMat (e.S i)) (extSample (e.S i) j)
    Lᵀ * L)) e.l (𝓝 !![m 34, m 46; m 46, m 48])
  hM : Tendsto (fun i =>
    let M := sampleMean (fun j =>
      twoImages (cliqueBMat (e.S i)) (cliqueDMat (e.S i)) (extSample (e.S i) j))
    Mᵀ * M) e.l (𝓝 !![m 28, m 30; m 30, m 38])

namespace SharpGramLimits

variable {a : Replay} {m : Fin 64 → ℝ} {e : ExteriorTraceLimits a m}
  (g : SharpGramLimits a m e)
include g

/-- The `ConcreteGramLimits` of `FinalExteriorDischarge`, with `u = a'` and `v = v'`. -/
def toConcreteGramLimits : ConcreteGramLimits a m e where
  u i := condA (e.S i)
  v i := condV (e.S i)
  one := g.one
  hC j k hjk := by
    have h := (e.cliqueCp_tendsto.neg.mul e.hH)
    by_cases h01 : j = 0 ∧ k = 1
    · obtain ⟨rfl, rfl⟩ := h01
      simpa [gramC] using h.congr fun i =>
        (gramCStar_W_condA (e.hq i) (e.hcl i) (e.nonempty i) _).symm
    by_cases h10 : j = 1 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := h10
      simpa [gramC] using h.congr fun i =>
        (gramCStar_condA_W (e.hq i) (e.hcl i) (e.nonempty i) _).symm
    exact g.hC j k hjk h01 h10
  hD j k hjk := by
    by_cases h11 : j = 1 ∧ k = 1
    · obtain ⟨rfl, rfl⟩ := h11
      simpa [gramD] using g.hY.congr fun i => (gramDStar_condA _ _).symm
    · exact g.hD j k hjk h11
  hL := g.hL
  hM := g.hM

/-- `(v', v')` in the limit: the `(2, 2)` entry of `C` is at most `1 - c²`. -/
theorem gramC_two_two_le :
    gramC a.q.c (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13) 2 2 ≤
      1 - (a.q.c : ℝ) ^ 2 :=
  le_of_tendsto_of_tendsto' (g.hC 2 2 (by simp [FreeIdx]) (by decide) (by decide))
    ((e.cliqueCp_tendsto.pow 2).const_sub 1) fun i =>
      gramCStar_condV_le (e.hq i) (e.hcl i) (e.nonempty i) _ _

end SharpGramLimits

end SharpGram

/-! ## `Δ ≤ (2 + |c|)²` from the chart -/

section Delta

open FinalCliqueChartBridge FinalAssembly MeasureTheory

/-- `Δ = 𝔼 (t - c)² ≤ (2 + |c|)²`, since `t ∈ [-2, 2]` almost surely under a probability
measure. -/
theorem ChartCore.delta_le {a : Replay} {p : Mega9OuterParams} {H : ℝ} (u : ChartCore a p H) :
    u.m 56 ≤ (2 + |p.c|) ^ 2 := by
  have _ := u.measI
  have _ := u.prob
  rw [← u.second]
  have hle : ∀ᵐ i ∂u.μ, (u.t i - p.c) ^ 2 ≤ (2 + |p.c|) ^ 2 := u.ht.mono fun i hi => by
    have h1 : |u.t i| ≤ 2 := abs_le.mpr ⟨hi.1, hi.2⟩
    have h2 : |u.t i - p.c| ≤ 2 + |p.c| := (abs_sub _ _).trans (by linarith only [h1])
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  refine (integral_mono_ae u.iSecond (integrable_const _) hle).trans_eq ?_
  simp

end Delta

/-! ## Seven more box bounds -/

section Box

open FinalCliqueChartBridge FinalSlotIdentification FinalAssembly FinalResidualBridge
  FinalExteriorDischarge

/-- The slots of `[7, 56)` outside `boxSlots` whose box bound is derived here: `J₀` and
`L₀` (slots 12, 13), `P₀` and `t₃` (slots 21, 22), and `(Y₁)₁₂`, `(Y₁)₂₂`, `(Y₂)₂₃`
(slots 26, 27, 37). -/
def moreSlots : Finset ℕ := {12, 13, 21, 22, 26, 27, 37}

variable {a : Replay} {m : Fin 64 → ℝ} (e : ExteriorTraceLimits a m)
include e

/-- **More box bounds** from the concrete Gram limits, the exterior Gram block, the Hölder
bound and `Δ ≤ 9`, for `0.59 ≤ c ≤ 0.6` and `b ≤ 8 / 5`. -/
theorem moreBox (g : SharpGramLimits a m e) (x : ExteriorGramLimits a m e)
    (hc0 : 59 / 100 ≤ (a.q.c : ℝ)) (hc1 : (a.q.c : ℝ) ≤ 6 / 10)
    (hb : (m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b m) (hbB : a.b m ≤ 8 / 5) (hΔ : m 56 ≤ 9)
    (i : Fin 64) (hi : i.val ∈ moreSlots) : |m i| ≤ 4 := by
  set c := (a.q.c : ℝ) with hc_def
  have hc : 0 < c := by linarith only [hc0]
  have hc2 : 3481 / 10000 ≤ c ^ 2 := by nlinarith only [hc0]
  have hc2' : c ^ 2 ≤ 36 / 100 := by nlinarith only [hc0, hc1]
  have hne : 1 - c ^ 2 ≠ 0 := by linarith only [hc2']
  have G := g.toConcreteGramLimits.toCliqueGramLimits
  have hG := (G.toGramTraceLimits hc hb).gramBounds hne
  have hX := x.gram hc g.one hb
  -- scalar facts
  have hH0 := e.H_nonneg
  have hH : m 1 ≤ 1 - c ^ 2 := e.H_le
  have h6 := e.h6
  have h6H := e.h6_le_H
  have h80 : 0 ≤ m 55 := ge_of_tendsto' e.h₈ fun i => moment_nonneg (e.hq i) 4
  have h8 := e.h8
  have hM2 := e.M₂_nonneg
  have hM2' : m 8 ≤ 2 := by nlinarith only [e.second, hc2, hH, hM2]
  have h7 := abs_le.mp (abs_M₁_le e hc0)
  have hcr := abs_le.mp (cross_le e hc)
  have hHc : m 1 / c * c = m 1 := div_mul_cancel₀ _ hc.ne'
  have hΔ0 := e.delta hc
  obtain ⟨hP0, hP⟩ := e.holder hc
  rw [← hc_def] at hcr hP
  -- the Gram blocks
  have hD := hG.D
  have hCD := hG.CD
  have hC : (gramC c (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13)).PosSemidef := by
    have h := hD.add hCD
    rwa [gramCSubD, add_sub_cancel] at h
  have hg : m 13 - c ^ 4 - 2 * c ^ 2 * m 1 - c ^ 2 * m 7 - 2 * c * m 11 + c ^ 2 * m 9 ≤
      1 - c ^ 2 := by
    simpa [gramC, g.one] using g.gramC_two_two_le
  have hC11 : 0 ≤ m 9 - c ^ 2 * m 7 := by simpa [gramC] using hC.diag_nonneg (i := 1)
  have hC12 := sq_le_of_posSemidef hC 1 2
  simp only [gramC, g.one, of_apply, cons_val', cons_val_one, cons_val_two, cons_val_zero,
    head_cons, tail_cons, empty_val', cons_val_fin_one] at hC12
  have hC22 : 0 ≤ m 13 - c ^ 4 - 2 * c ^ 2 * m 1 - c ^ 2 * m 7 - 2 * c * m 11 + c ^ 2 * m 9 := by
    simpa [gramC, g.one] using hC.diag_nonneg (i := 2)
  have hCD22 : 0 ≤ m 13 - c ^ 4 - 2 * c ^ 2 * m 1 - c ^ 2 * m 7 - 2 * c * m 11 + c ^ 2 * m 9 -
      m 27 := by
    simpa [gramCSubD, gramC, gramD, g.one] using hCD.diag_nonneg (i := 2)
  have hD11 : 0 ≤ m 25 := by simpa [gramD] using hD.diag_nonneg (i := 1)
  have hD22 : 0 ≤ m 27 := by simpa [gramD] using hD.diag_nonneg (i := 2)
  have hD01 : m 10 ^ 2 ≤ m 1 * m 25 := by simpa [gramD] using sq_le_of_posSemidef hD 0 1
  have hD12 : m 26 ^ 2 ≤ m 25 * m 27 := by simpa [gramD] using sq_le_of_posSemidef hD 1 2
  have hD23 : m 37 ^ 2 ≤ m 27 * m 55 := by simpa [gramD] using sq_le_of_posSemidef hD 2 3
  have hCDd : 0 ≤ m 9 - c ^ 2 * m 7 - m 25 := by
    simpa [gramCSubD, gramC, gramD] using hCD.diag_nonneg (i := 1)
  have h25 : m 25 ≤ 3 := by nlinarith only [hCDd, h6H, hH, h7, hc2', hc2]
  have hL := limit_L_posSemidef e G
  have hL1 : 0 ≤ m 48 := by simpa using hL.diag_nonneg (i := 1)
  have hX16 := sq_le_of_posSemidef hX 1 6
  have hX66 := hX.diag_nonneg (i := 6)
  simp only [readGram, Replay.exterior, map_apply, of_apply, cons_val', cons_val_one,
    cons_val_zero, empty_val', cons_val_fin_one, Matrix.cons_val, dot_unit, val_mul,
    val_sub, Replay.bound_eq, Rat.cast_pow] at hX16 hX66
  rw [← hc_def] at hX16 hX66
  -- auxiliary scalar bounds
  have hH' : m 1 ≤ 6519 / 10000 := by linarith only [hH, hc2]
  have hc4 : c ^ 4 ≤ 13 / 100 := by nlinarith only [hc2', hc2]
  have hcH : c ^ 2 * m 1 ≤ 1 / 4 := by nlinarith only [hc2', hH', hH0, hc2]
  have hcH0 : 0 ≤ c ^ 2 * m 1 := by positivity
  have hc9 : 0 ≤ c ^ 2 * m 9 := by positivity
  have hc9' : c ^ 2 * m 9 ≤ 1 / 4 := by nlinarith only [hc2', h6H, hH', h6, hc2]
  have hc7 : c ^ 2 * m 7 ≤ 3 / 5 := by nlinarith only [hc2', h7, hc2]
  have hc7' : -(3 / 5) ≤ c ^ 2 * m 7 := by nlinarith only [hc2', h7, hc2]
  have hc11 : c * m 11 ≤ c ^ 2 * m 9 + m 1 := by
    have h := mul_le_mul_of_nonneg_left hcr.2 hc.le
    rw [mul_sub, mul_div_cancel₀ _ hc.ne'] at h
    nlinarith only [h]
  have hc11' : c ^ 2 * m 9 - m 1 ≤ c * m 11 := by
    have h := mul_le_mul_of_nonneg_left hcr.1 hc.le
    rw [mul_sub, mul_neg, mul_div_cancel₀ _ hc.ne'] at h
    nlinarith only [h]
  have hG22 : m 13 - c ^ 4 - 2 * c ^ 2 * m 1 - c ^ 2 * m 7 - 2 * c * m 11 + c ^ 2 * m 9 ≤
      2 / 3 := by linarith only [hg, hc2]
  have hC11u : m 9 - c ^ 2 * m 7 ≤ 3 / 2 := by linarith only [h6H, hH', hc7']
  have hm10 : m 10 ^ 2 ≤ (3 / 2) ^ 2 := by nlinarith only [hD01, hH', hH0, h25, hD11]
  have hm10' := abs_le.mp (abs_le_of_sq_le_sq hm10 (by norm_num))
  have hcm10 : c * m 10 ≤ 9 / 10 := by nlinarith only [hm10'.2, hc1, hc]
  have hcm10' : -(9 / 10) ≤ c * m 10 := by nlinarith only [hm10'.1, hc1, hc]
  -- the bounds
  have b27 : |m 27| ≤ 4 := abs_le.mpr ⟨by linarith only [hD22], by linarith only [hCD22, hG22]⟩
  have b13 : |m 13| ≤ 4 := abs_le.mpr
    ⟨by linarith only [hC22, pow_nonneg hc.le 4, hcH0, hc7', hc11', hc9, hH'],
      by linarith only [hG22, hc4, hcH, hc7, hc11, hc9', hH']⟩
  have hf : (m 12 - c ^ 2 * m 1 - c ^ 2 * m 7 - c * m 10) ^ 2 ≤ 1 ^ 2 := by
    have h := mul_le_mul hC11u hG22 hC22 (by norm_num)
    have hc' : c ^ 4 * 1 = c ^ 4 := mul_one _
    rw [hc'] at hC12
    linarith only [hC12, h]
  have hf' := abs_le.mp (abs_le_of_sq_le_sq hf zero_le_one)
  have b12 : |m 12| ≤ 4 := abs_le.mpr
    ⟨by linarith only [hf'.1, hcH0, hc7', hcm10'], by linarith only [hf'.2, hcH, hc7, hcm10]⟩
  have b26 : |m 26| ≤ 4 := abs_le_of_sq_le_sq
    (by nlinarith only [hD12, h25, hD11, hD22, hCD22, hG22]) (by norm_num)
  have b37 : |m 37| ≤ 4 := abs_le_of_sq_le_sq
    (by nlinarith only [hD23, h80, h8, h6H, hH', hD22, hCD22, hG22]) (by norm_num)
  have hY : c ^ 2 * (a.b m - m 48) ≤ 1 := by nlinarith only [hc2', hbB, hL1, hX66, hc2]
  have b22 : |m 22| ≤ 4 := abs_le_of_sq_le_sq
    (by nlinarith only [hX16, mul_le_mul hM2' hY hX66 (by norm_num)]) (by norm_num)
  have hq1 : (1 - c ^ 2) * m 9 ≤ 1 := by nlinarith only [hc2', h6, h6H, hH', hc2]
  have hq2 : (1 - c ^ 2) * m 9 * m 1 ≤ 1 :=
    (mul_le_mul hq1 (by linarith only [hH']) hH0 zero_le_one).trans_eq (one_mul 1)
  have hq3 : (1 - c ^ 2) * m 9 * m 1 * m 56 ≤ 9 :=
    (mul_le_mul hq2 hΔ hΔ0 zero_le_one).trans_eq (one_mul 9)
  have b21 : |m 21| ≤ 4 := by
    refine abs_le.mpr ⟨by linarith only [hP0], le_of_not_gt fun h => ?_⟩
    have h64 : (4 : ℝ) ^ 3 < m 21 ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    linarith only [h64, hP, hq3]
  obtain ⟨v, hv⟩ := i
  simp only [moreSlots, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [b12, b13, b21, b22, b26, b27, b37]

end Box

/-! ## The leaner reduction to `Paley.main` -/

section Reduction

open FinalCliqueChartBridge FinalSlotIdentification FinalAssembly SignedChainBridge
  FinalResidualBridge FinalExteriorDischarge

/-- The first-interval residual once `Y₁[1,1] → m 25` is part of `SharpGramLimits`: only the
trace `t₃ → m 22` remains. -/
def LowT3Trace (a : Replay) (m : Fin 64 → ℝ) (e : ExteriorTraceLimits a m) : Prop :=
  Tendsto (fun i => t₃ (e.S i)) e.l (𝓝 (m 22))

/-- A chart core with one family of cliques whose exterior traces converge to the slots of
`m`, the trace limit `BT → m 2`, the Gram trace limits with the concrete columns `a'`, `v'`
(`SharpGramLimits`), the trace limits of the seven exterior vectors, the box bounds of the
slots outside `boxSlots` and `moreSlots`, the long box bounds, and the interval residual `B`.
Compared with `FinalExteriorDischarge.ConcreteChartState`, the columns `u`, `v` are fixed,
and the box bounds of the seven slots of `moreSlots` are not asked for. -/
structure SharpChartState (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (B : (m : Fin 64 → ℝ) → ExteriorTraceLimits a m → Prop) extends ChartCore a p H where
  ext : ExteriorTraceLimits a m
  hBT : Tendsto (fun i => cubeTrace (ext.S i)) ext.l (𝓝 (m 2))
  grams : SharpGramLimits a m ext
  sevens : ExteriorGramLimits a m ext
  smallRest : ∀ i : Fin 64, 7 ≤ i.val → i.val < 56 → i.val ∉ boxSlots → i.val ∉ moreSlots →
    |m i| ≤ 4
  long : ∀ i, |l i| ≤ 4
  extra : B m ext

namespace SharpChartState

variable {a : Replay} {p : Mega9OuterParams} {H : ℝ}
  {B : (m : Fin 64 → ℝ) → ExteriorTraceLimits a m → Prop}

/-- The `ConcreteChartState` of `FinalExteriorDischarge`, given `0.59 ≤ c ≤ 0.6`, `|p.c| ≤ 1`,
the side condition `(H / c)² ≤ b`, `b ≤ 8 / 5`, and the residual `B'` of the target. -/
def toConcreteChartState {B' : (m : Fin 64 → ℝ) → ExteriorTraceLimits a m → Prop}
    (u : SharpChartState a p H B) (hc0 : 59 / 100 ≤ (a.q.c : ℝ))
    (hc1 : (a.q.c : ℝ) ≤ 6 / 10) (hpc : |p.c| ≤ 1) (hb : (u.m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b u.m)
    (hbB : a.b u.m ≤ 8 / 5) (hB : B' u.m u.ext) : ConcreteChartState a p H B' :=
  have hΔ : u.m 56 ≤ 9 := (ChartCore.delta_le u.toChartCore).trans (by
    nlinarith only [hpc, abs_nonneg p.c])
  { u.toChartCore with
    ext := u.ext
    hBT := u.hBT
    grams := u.grams.toConcreteGramLimits
    sevens := u.sevens
    smallRest := fun i h7 h56 hi => if hj : i.val ∈ moreSlots then
        moreBox u.ext u.grams u.sevens hc0 hc1 hb hbB hΔ i hj
      else u.smallRest i h7 h56 hi hj
    long := u.long
    extra := hB }

end SharpChartState

theorem finalLow_c_abs : |finalLow.c| ≤ 1 := by
  rw [abs_le]; norm_num [finalLow, finalLowScalars]

theorem finalMid_c_abs : |finalMid.c| ≤ 1 := by
  rw [abs_le]; norm_num [finalMid, finalMidScalars]

theorem finalHigh_c_abs : |finalHigh.c| ≤ 1 := by
  rw [abs_le]; norm_num [finalHigh, finalHighScalars]

variable {H : ℝ}

/-- The first-interval concrete state; `LowJensenTraces` is `SharpGramLimits.hY` together with
the residual `t₃ → m 22`. -/
def SharpChartState.toLow (u : SharpChartState low finalLow H (LowT3Trace low))
    (hH : H ∈ Set.Icc 0 (161 / 100000)) :
    ConcreteChartState low finalLow H (LowJensenTraces low) :=
  u.toConcreteChartState low_c_mem.1 low_c_mem.2 finalLow_c_abs
    (sq_div_le_b_of_interval low u.m (by rw [low_hi]; norm_num) u.grams.one low_c_pos
      (by rw [low_lo, u.atH]; exact hH.1) (by rw [low_hi, u.atH]; exact hH.2))
    (b_le_of_interval low u.m (by rw [low_hi]; norm_num) u.grams.one
      (by rw [low_c]; norm_num) (by rw [low_lo]) (by rw [low_hi]; norm_num)
      (by rw [low_lo, low_hi]; norm_num)
      (by linarith only [u.ext.H_le, sq_nonneg (low.q.c : ℝ)]))
    ⟨u.grams.hY, u.extra⟩

/-- The middle-interval concrete state. -/
def SharpChartState.toMid (u : SharpChartState mid finalMid H (NoResidual mid))
    (hH : H ∈ Set.Icc (161 / 100000) (6 / 1000)) :
    ConcreteChartState mid finalMid H (NoResidual mid) :=
  u.toConcreteChartState mid_c_mem.1 mid_c_mem.2 finalMid_c_abs
    (sq_div_le_b_of_interval mid u.m (by rw [mid_hi]; norm_num) u.grams.one mid_c_pos
      (by rw [mid_lo, u.atH]; exact hH.1) (by rw [mid_hi, u.atH]; exact hH.2))
    (b_le_of_interval mid u.m (by rw [mid_hi]; norm_num) u.grams.one
      (by rw [mid_c]; norm_num) (by rw [mid_lo]; norm_num) (by rw [mid_hi]; norm_num)
      (by rw [mid_lo, mid_hi]; norm_num)
      (by linarith only [u.ext.H_le, sq_nonneg (mid.q.c : ℝ)]))
    u.extra

/-- The last-interval concrete state. -/
def SharpChartState.toHigh (u : SharpChartState high finalHigh H (NoResidual high)) :
    ConcreteChartState high finalHigh H (NoResidual high) :=
  u.toConcreteChartState high_c_mem.1 high_c_mem.2 finalHigh_c_abs
    (sq_div_le_b_of_hi_zero high u.m (by rw [high_hi]; norm_num)
      (anovaLevels_of_cubeTrace u.ext high_c_pos u.hBT).jensen)
    (b_le_of_hi_zero u.ext (by rw [high_hi]; norm_num) high_c_mem.1)
    u.extra

/-- The leaner input for the `0.59395` bound: on each interval a `SharpChartState`.
Compared with `FinalExteriorDischarge.FinalConcreteInput`, the columns `a'`, `v'` are the
concrete ones of `app:projections`, the `(1, 1)` limit of `D_*` is the trace `Y₁[1,1] → m 25`
(which on the first interval is no longer asked for separately), and the box bounds of the
seven slots of `moreSlots` are not asked for. -/
structure FinalSharpConcreteInput : Prop where
  low : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (SharpChartState FinalAssembly.low finalLow H (LowT3Trace FinalAssembly.low))
  mid : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty (SharpChartState FinalAssembly.mid finalMid H (NoResidual FinalAssembly.mid))
  high : ∀ {Hr : ℝ}, LimitingCliqueLaw (2969 / 5000) Hr →
    6 / 1000 ≤ Hr →
    Nonempty (SharpChartState FinalAssembly.high finalHigh Hr
      (NoResidual FinalAssembly.high))

/-- The leaner input implies `FinalExteriorDischarge.FinalConcreteInput`. -/
theorem FinalSharpConcreteInput.toConcreteInput (h : FinalSharpConcreteInput) :
    FinalConcreteInput where
  low hlim hH := (h.low hlim hH).map fun u => u.toLow hH
  mid hlim hH := (h.mid hlim hH).map fun u => u.toMid hH
  high hlim hH := (h.high hlim hH).map fun u => u.toHigh

/-- `paleyCliqueConst < 0.59395` from the leaner input. -/
theorem cliqueBound_c59395_of_sharpInput (h : FinalSharpConcreteInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_concreteInput h.toConcreteInput

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from the leaner input. -/
theorem main_of_sharpInput (h : FinalSharpConcreteInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_concreteInput h.toConcreteInput

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from the leaner input. -/
theorem table1_cascade_of_sharpInput (h : FinalSharpConcreteInput) :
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
  table1_cascade_of_concreteInput h.toConcreteInput

/-- Row 12 (`5 / 8`) from the leaner input. -/
theorem row12_of_sharpInput (h : FinalSharpConcreteInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_concreteInput h.toConcreteInput

end Reduction

end Paley.Higher.FinalConcreteBoxes

end
