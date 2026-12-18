/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ResidualAndTreeChartBridge

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exterior Gram block and box bounds of the final `0.59395` input

`FinalResidualBridge.FinalResidualInput` reduces `Paley.main` at `0.59395` to chart cores,
exterior trace limits, Gram trace limits with an abstract weight `f` and abstract columns
`u`, `v` (`CliqueGramLimits`), and an exterior residual: the `7 × 7` exterior Gram block as a
bare positivity hypothesis and the box bounds `small` and `long`.
This file makes the weight and the exterior Gram block concrete, as in Appendix E of the
paper (Lemma `lem:sixgram`, its seventh vector, and `app:projections`), and derives fourteen
of the forty-nine `small` box bounds.

Throughout, `S` is a clique of `ℙ¹(K)` with `p = |K| ≡ 1 (mod 4)`, `n = |S|`, `E = Sᶜ`,
`f = cliqueBias K S`, `d = f²`, `h = cliqueCorrH K S`, `c_p = (n - 1) / √p` and
`H_{2j} = moment S j`.

* The concrete weight (`extBias`, `extW_of_not_mem`): on the exterior the residual
 `W = U b - c_p b` is `(√n / √p) f`, so the pairings of `W` and `F = f² W` with weight `d^k`
 are exterior bias moments (`sum_biasSq_pow_mul_extProjW_sq`).
 With `f` the bias, `hf` holds since `|f| ≤ 1`, and six entries of `C_*` and `D_*` are exact:
 `C_*(W, W) = 1 - c_p²`, `C_*(W, F) = H₄`, `C_*(F, F) = H₆`, `D_*(W, W) = H₄`,
 `D_*(W, F) = H₆` and `D_*(F, F) = H₈`.
 So `ConcreteGramLimits` asks only for the ten entries that involve `a'` or `v'` and the
 normalization `m 0 = 1`, which is equivalent to the `(W, W)` limit (`gramC_zero_iff`).
* The seven vectors (`sevenVec`, `sevenGram`): `A = h² - 1 / n` cut to `Ω_δ`,
 `B = f_z f_u h_{zu}`, `C'`, `D = d_z d_u`, `E'`, `G = (n / √p) C_{zu} f_z f_u` and an
 arbitrary seventh vector `N`, with mass `1 / p` on each ordered exterior pair.
 Their Gram matrix is positive semidefinite at every finite field, and eight of its entries
 are exact finite-field expressions: `AC'` and `AE'` are the cut cross pairings of
 `ExteriorTraceLimits`, `BB = BB`, `BD = BD`, `DD = (H₄ / (n / √p))²`,
 `C'G = (1 - c_p²) H₄ - (n / p) H₄` (from `∑_{u ∉ S} h_{zu} f_u = ((p - (n - 1)²) / n) f_z`
 and `h_{zz} = 1` off the clique), `E'G = H₂ H₄ - (n / p) H₆`, and `GG ≤ H₂² = (1 - c_p²)²`.
* Limits (`posSemidef_of_entry_limits`): a matrix is positive semidefinite when positive
 semidefinite matrices approach it off the diagonal and are eventually at most it plus any
 `ε > 0` on the diagonal.
 So `ExteriorGramLimits` (the remaining thirteen off-diagonal limits and five diagonal
 bounds) gives `ExteriorResidual.gram` (`ExteriorGramLimits.gram`), with the eight entries
 above derived from `ExteriorTraceLimits`, the side condition `(H / c)² ≤ b` and `m 0 = 1`.
* Box bounds (`box`): for `0.59 ≤ c ≤ 0.6` and `b ≤ 8 / 5`, the fourteen slots of
 `boxSlots` satisfy `|m i| ≤ 4`.
 They use `0 ≤ H ≤ 1 - c²`, `0 ≤ H₈ ≤ H₆ ≤ H`, `0 ≤ c² M₂ ≤ H`, `LowBounds.cross`, the
 minor `M₁² ≤ M₂ (H / c)²` of the seven-vector Gram (`M₁_sq_le`), the blocks `D` and `C - D`
 and the Schur block `K` of `GramBounds`, and the limits of the two-matrix Gram matrices
 `Lᵀ L` and `Mᵀ M`.
 On the last interval `b = M₁` and `|M₁| ≤ 8 / 5` (`abs_M₁_le`, from `c⁴ M₁² ≤ H³`).
* Reduction (`FinalConcreteInput`, `main_of_concreteInput`): `Paley.main` at `0.59395`, the
 Table 1 cascade (Rows 6–22) and Row 12 follow from chart cores, exterior trace limits
 (including `BT → m 2`), `ConcreteGramLimits`, `ExteriorGramLimits`, the box bounds outside
 `boxSlots`, the long box bounds and, on the first interval, the two Jensen trace limits.

What is not proved here, and remains as hypotheses of `FinalConcreteInput`:

* `ChartCore` itself and the trace limits of `ExteriorTraceLimits` and `BT → m 2`.
* The normalization `m 0 = 1`, the ten entries of `C_*` and `D_*` that involve the columns
 `a'`, `v'` (whose limits involve slots 4, 10–13, 25–27, 36 and 37), and the two-matrix
 limits `hL`, `hM`.
* The seventh vector `N`, the thirteen off-diagonal limits of the seven-vector Gram that are
 not derived (among them `AB → M₃`, `AD → M₂`, `BC' → J₀'`, `BG → Z`, `DG → Z₀` and the
 pairings with the free slots 58–63), and the diagonal bounds `AA ≤ Δ`, `C'C' ≤ N`,
 `E'E' ≤ (a H₆ + c² b) / 2` and `NN ≤ c² (b - (XX₄)₀₀)`.
* The box bounds of the slots of `[7, 56)` outside `boxSlots` (among them `P₀`, `t₃`, slots
 12, 13, 26, 27, 37 that need an upper bound on `(v', v')`, and the chart slots without a
 finite-field trace), and the long box bounds `|l i| ≤ 4`.
* On the first interval, the Jensen trace limits `Y₁[1,1] → m 25` and `t₃ → m 22`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalExteriorDischarge

open Filter Finset Matrix Topology
open Paley.Spectral Paley.Tree Paley.Higher.Exterior

/-! ## Limits of positive semidefinite matrices -/

section PSD

/-- A `2 × 2` principal minor of a positive semidefinite matrix. -/
theorem sq_le_of_posSemidef {ι : Type*} {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (i j : ι) :
    G i j ^ 2 ≤ G i i * G j j := by
  have h := (hG.submatrix ![i, j]).det_nonneg
  rw [Matrix.det_fin_two] at h
  change 0 ≤ G i i * G j j - G i j * G j i at h
  have hsym : G j i = G i j := by
    simpa only [star_trivial] using hG.isHermitian.apply i j
  rw [hsym, ← sq] at h
  exact sub_nonneg.mp h

/-- A matrix is positive semidefinite when it is approached by positive semidefinite matrices
whose off-diagonal entries converge to its own and whose diagonal entries are eventually at
most its own plus any `ε > 0`. -/
theorem posSemidef_of_entry_limits {ι : Type*} {l : Filter ι} [l.NeBot] {n : ℕ}
    {G : ι → Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i, (G i).PosSemidef)
    (hoff : ∀ j k, j ≠ k → Tendsto (fun i => G i j k) l (𝓝 (R j k)))
    (hdiag : ∀ j, ∀ ε > 0, ∀ᶠ i in l, G i j j ≤ R j j + ε) : R.PosSemidef := by
  have hpos (ε : ℝ) (hε : 0 < ε) : (R + diagonal fun _ => ε).PosSemidef := by
    let G' := fun i => G i + diagonal fun j => R j j + ε - G i j j
    have hev : ∀ᶠ i in l, (G' i).PosSemidef := by
      filter_upwards [eventually_all.mpr fun j => hdiag j ε hε] with i hi
      exact (hG i).add (PosSemidef.diagonal fun j => sub_nonneg.mpr (hi j))
    have ht : Tendsto G' l (𝓝 (R + diagonal fun _ => ε)) := by
      refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
      by_cases hjk : j = k
      · subst hjk
        have he (i : ι) : G' i j j = R j j + ε := by
          simp only [G', Matrix.add_apply, diagonal_apply_eq]
          ring
        rw [Matrix.add_apply, diagonal_apply_eq]
        exact tendsto_const_nhds.congr fun i => (he i).symm
      · have he (i : ι) : G' i j k = G i j k := by
          simp only [G', Matrix.add_apply, diagonal_apply_ne _ hjk, add_zero]
        rw [Matrix.add_apply, diagonal_apply_ne _ hjk, add_zero]
        exact (hoff j k hjk).congr fun i => (he i).symm
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto ht hev
  have hc : Continuous fun ε : ℝ => R + diagonal fun _ => ε :=
    continuous_const.add (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id))
  have ht : Tendsto (fun ε : ℝ => R + diagonal fun _ => ε) (𝓝[>] 0) (𝓝 R) := by
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [diagonal_zero, add_zero] using h
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto ht
    (eventually_nhdsWithin_of_forall fun ε hε => hpos ε hε)

end PSD

/-! ## The exterior residual and the bias on the exterior -/

section FiniteField

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset (Option K)}

/-- The bias `f` restricted to the exterior `Sᶜ`: the weight of `C_*` and `D_*`. -/
def extBias (S : Finset (Option K)) (z : ↥(Sᶜ)) : ℝ := cliqueBias K S z.val

theorem extBias_sq_le (hq : Fintype.card K % 4 = 1) (z : ↥(Sᶜ)) : extBias S z ^ 2 ≤ 1 :=
  (biasSq_mem (S := S) hq z.val).2

/-- On the exterior, `W = U b - c_p b` is `√n / √p` times the bias. -/
theorem extW_of_not_mem (hS : S.Nonempty) {z : Option K} (hz : z ∉ S) :
    extW S z = Real.sqrt S.card / Real.sqrt (Fintype.card K) * cliqueBias K S z := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsn : 0 < Real.sqrt S.card := Real.sqrt_pos.mpr hn
  have hsum : (projU K *ᵥ cliqueVec S) z =
      ∑ a ∈ S, 1 / Real.sqrt (Fintype.card K) * projConfR K z a * (1 / Real.sqrt S.card) := by
    simp only [Matrix.mulVec, dotProduct, projU, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by simp [cliqueVec, hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [cliqueVec, hx]
  simp only [extW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsum, cliqueBias]
  simp only [cliqueVec, hz, ite_false, mul_zero, sub_zero, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsq : Real.sqrt S.card ^ 2 = S.card := Real.sq_sqrt hn.le
  field_simp
  rw [hsq]

theorem extW_sq_of_not_mem (hS : S.Nonempty) {z : Option K} (hz : z ∉ S) :
    extW S z ^ 2 = S.card / Fintype.card K * biasSq S z := by
  rw [extW_of_not_mem hS hz, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), biasSq]

/-- `∑_{z ∉ S} d_z^k W_z² = H_{2(k+1)}`. -/
theorem sum_biasSq_pow_mul_extProjW_sq (hS : S.Nonempty) (k : ℕ) :
    ∑ z : ↥(Sᶜ), biasSq S z.val ^ k * extProjW S z ^ 2 = moment S (k + 1) := by
  rw [moment, Finset.mul_sum, ← Finset.sum_coe_sort (Sᶜ)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [extProjW, extW_sq_of_not_mem hS (mem_compl.mp z.property), pow_succ]
  ring

end FiniteField

/-! ## The concrete columns `W` and `F = f² W` of `C_*` and `D_*` -/

section StarEntries

variable {α : Type*} [Fintype α] (f W a v : α → ℝ)

theorem gramCStar_apply (j k : Fin 4) :
    gramCStar univ f W a v j k =
      ∑ z, exteriorGramRow f W a v z j * exteriorGramRow f W a v z k := by
  simp [gramCStar, Matrix.sum_apply, vecMulVec_apply]

theorem gramDStar_apply (j k : Fin 4) :
    gramDStar univ f W a v j k =
      ∑ z, f z ^ 2 * (exteriorGramRow f W a v z j * exteriorGramRow f W a v z k) := by
  simp [gramDStar, Matrix.sum_apply, vecMulVec_apply]

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset (Option K)}
  (u v : ↥(Sᶜ) → ℝ)

/-- A pairing of the columns `W` and `F` with weight `d^k` is an exterior bias moment. -/
theorem sum_extBias_extProjW (hS : S.Nonempty) (k : ℕ) {F : ↥(Sᶜ) → ℝ}
    (hF : ∀ z, F z = biasSq S z.val ^ k * extProjW S z ^ 2) :
    ∑ z, F z = moment S (k + 1) := by
  rw [← sum_biasSq_pow_mul_extProjW_sq hS k]
  exact Finset.sum_congr rfl fun z _ => hF z

theorem gramCStar_W_W (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hS : S.Nonempty) :
    gramCStar univ (extBias S) (extProjW S) u v 0 0 = 1 - cliqueCp S ^ 2 := by
  rw [← extProjW_norm hq hc hS, gramCStar_apply]
  simp [exteriorGramRow, dotProduct]

theorem gramCStar_W_F (hS : S.Nonempty) :
    gramCStar univ (extBias S) (extProjW S) u v 0 3 = moment S 2 := by
  rw [gramCStar_apply]
  exact sum_extBias_extProjW hS 1 fun z => by
    simp [exteriorGramRow, extBias, biasSq]
    ring

theorem gramCStar_F_W (hS : S.Nonempty) :
    gramCStar univ (extBias S) (extProjW S) u v 3 0 = moment S 2 := by
  rw [gramCStar_apply]
  exact sum_extBias_extProjW hS 1 fun z => by
    simp [exteriorGramRow, extBias, biasSq]
    ring

theorem gramCStar_F_F (hS : S.Nonempty) :
    gramCStar univ (extBias S) (extProjW S) u v 3 3 = moment S 3 := by
  rw [gramCStar_apply]
  exact sum_extBias_extProjW hS 2 fun z => by
    simp [exteriorGramRow, extBias, biasSq]
    ring

theorem gramDStar_W_W (hS : S.Nonempty) :
    gramDStar univ (extBias S) (extProjW S) u v 0 0 = moment S 2 := by
  rw [gramDStar_apply]
  exact sum_extBias_extProjW hS 1 fun z => by
    rw [pow_one, ← sq]
    rfl

theorem gramDStar_W_F (hS : S.Nonempty) :
    gramDStar univ (extBias S) (extProjW S) u v 0 3 = moment S 3 := by
  rw [gramDStar_apply]
  exact sum_extBias_extProjW hS 2 fun z => by
    simp [exteriorGramRow, extBias, biasSq]
    ring

theorem gramDStar_F_W (hS : S.Nonempty) :
    gramDStar univ (extBias S) (extProjW S) u v 3 0 = moment S 3 := by
  rw [gramDStar_apply]
  exact sum_extBias_extProjW hS 2 fun z => by
    simp [exteriorGramRow, extBias, biasSq]
    ring

theorem gramDStar_F_F (hS : S.Nonempty) :
    gramDStar univ (extBias S) (extProjW S) u v 3 3 = moment S 4 := by
  rw [gramDStar_apply]
  exact sum_extBias_extProjW hS 3 fun z => by
    simp [exteriorGramRow, extBias, biasSq]
    ring

end StarEntries

/-! ## Gram trace limits with the concrete bias and residual -/

section ConcreteGram

open FinalCliqueChartBridge FinalSlotIdentification FinalAssembly FinalResidualBridge

/-- The index pairs of `C_*` and `D_*` that involve one of the columns `a'`, `v'`. -/
def FreeIdx (j k : Fin 4) : Prop := j = 1 ∨ j = 2 ∨ k = 1 ∨ k = 2

/-- `CliqueGramLimits` with the weight fixed to the bias `f = cliqueBias K S` on the exterior.
The six entries of `C_*` and `D_*` that pair only the columns `W` and `F = f² W` are derived
(`ConcreteGramLimits.toCliqueGramLimits`), and so is `hf`.
The `(0, 0)` entry of `C_*` is `1 - c_p²` at every finite field, so its limit hypothesis is
the normalization `one`. -/
structure ConcreteGramLimits (a : Replay) (m : Fin 64 → ℝ) (e : ExteriorTraceLimits a m) where
  u : ∀ i, ↥((e.S i)ᶜ) → ℝ
  v : ∀ i, ↥((e.S i)ᶜ) → ℝ
  one : m 0 = 1
  hC : ∀ j k : Fin 4, FreeIdx j k →
    Tendsto (fun i => gramCStar univ (extBias (e.S i)) (extProjW (e.S i)) (u i) (v i) j k) e.l
      (𝓝 (gramC a.q.c (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13) j k))
  hD : ∀ j k : Fin 4, FreeIdx j k →
    Tendsto (fun i => gramDStar univ (extBias (e.S i)) (extProjW (e.S i)) (u i) (v i) j k) e.l
      (𝓝 (gramD a.q.c (m 1) (m 9) (m 55) (m 10) (m 11) (m 25) (m 26) (m 27) (m 36) (m 37) j k))
  hL : Tendsto (fun i => sampleMean (fun j =>
    let L := twoImages (cliqueBMat (e.S i)) (cliqueDMat (e.S i)) (extSample (e.S i) j)
    Lᵀ * L)) e.l (𝓝 !![m 34, m 46; m 46, m 48])
  hM : Tendsto (fun i =>
    let M := sampleMean (fun j =>
      twoImages (cliqueBMat (e.S i)) (cliqueDMat (e.S i)) (extSample (e.S i) j))
    Mᵀ * M) e.l (𝓝 !![m 28, m 30; m 30, m 38])

namespace ConcreteGramLimits

variable {a : Replay} {m : Fin 64 → ℝ} {e : ExteriorTraceLimits a m}

/-- The `(0, 0)` entry hypothesis of `CliqueGramLimits.hC` holds exactly when `m 0 = 1`. -/
theorem gramC_zero_iff (hc1 : 1 - (a.q.c : ℝ) ^ 2 ≠ 0) (u v : ∀ i, ↥((e.S i)ᶜ) → ℝ) :
    Tendsto (fun i => gramCStar univ (extBias (e.S i)) (extProjW (e.S i)) (u i) (v i) 0 0) e.l
      (𝓝 ((1 - (a.q.c : ℝ) ^ 2) * m 0)) ↔ m 0 = 1 := by
  have h : Tendsto (fun i => gramCStar univ (extBias (e.S i)) (extProjW (e.S i)) (u i) (v i)
      0 0) e.l (𝓝 (1 - (a.q.c : ℝ) ^ 2)) :=
    ((e.cliqueCp_tendsto.pow 2).const_sub 1).congr fun i =>
      (gramCStar_W_W (u i) (v i) (e.hq i) (e.hcl i) (e.nonempty i)).symm
  constructor
  · intro h'
    exact mul_left_cancel₀ hc1 ((tendsto_nhds_unique h' h).trans (mul_one _).symm)
  · intro h1
    rwa [h1, mul_one]

variable (g : ConcreteGramLimits a m e)
include g

theorem tendsto_C (j k : Fin 4) :
    Tendsto (fun i => gramCStar univ (extBias (e.S i)) (extProjW (e.S i)) (g.u i) (g.v i) j k)
      e.l (𝓝 (gramC a.q.c (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13) j k)) := by
  have h00 := ((e.cliqueCp_tendsto.pow 2).const_sub 1).congr fun i =>
    (gramCStar_W_W (g.u i) (g.v i) (e.hq i) (e.hcl i) (e.nonempty i)).symm
  have h03 := e.hH.congr fun i => (gramCStar_W_F (g.u i) (g.v i) (e.nonempty i)).symm
  have h30 := e.hH.congr fun i => (gramCStar_F_W (g.u i) (g.v i) (e.nonempty i)).symm
  have h33 := e.h₆.congr fun i => (gramCStar_F_F (g.u i) (g.v i) (e.nonempty i)).symm
  fin_cases j <;> fin_cases k <;>
    first
    | simpa [gramC, g.one] using h00
    | simpa [gramC] using h03
    | simpa [gramC] using h30
    | simpa [gramC] using h33
    | (refine g.hC _ _ ?_; simp [FreeIdx])

theorem tendsto_D (j k : Fin 4) :
    Tendsto (fun i => gramDStar univ (extBias (e.S i)) (extProjW (e.S i)) (g.u i) (g.v i) j k)
      e.l (𝓝 (gramD a.q.c (m 1) (m 9) (m 55) (m 10) (m 11) (m 25) (m 26) (m 27) (m 36) (m 37)
        j k)) := by
  have h00 := e.hH.congr fun i => (gramDStar_W_W (g.u i) (g.v i) (e.nonempty i)).symm
  have h03 := e.h₆.congr fun i => (gramDStar_W_F (g.u i) (g.v i) (e.nonempty i)).symm
  have h30 := e.h₆.congr fun i => (gramDStar_F_W (g.u i) (g.v i) (e.nonempty i)).symm
  have h33 := e.h₈.congr fun i => (gramDStar_F_F (g.u i) (g.v i) (e.nonempty i)).symm
  fin_cases j <;> fin_cases k <;>
    first
    | simpa [gramD] using h00
    | simpa [gramD] using h03
    | simpa [gramD] using h30
    | simpa [gramD] using h33
    | (refine g.hD _ _ ?_; simp [FreeIdx])

/-- The `CliqueGramLimits` of `FinalResidualBridge`, with `f = cliqueBias`, `hf` derived from
`|f| ≤ 1`, and the six `W`, `F` entries of `C_*` and `D_*` derived from `e`. -/
def toCliqueGramLimits : CliqueGramLimits a m e where
  f i := extBias (e.S i)
  u := g.u
  v := g.v
  hf i z := extBias_sq_le (e.hq i) z
  hC := tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => g.tendsto_C j k
  hD := tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => g.tendsto_D j k
  hL := g.hL
  hM := g.hM

end ConcreteGramLimits

end ConcreteGram

/-! ## The seven exterior vectors at a finite field -/

section SevenVectors

open FinalResidualBridge

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] (S : Finset (Option K)) (δ : ℝ)
  (N : Option K × Option K → ℝ)

local notation "p" => (Fintype.card K : ℝ)
local notation "n" => (S.card : ℝ)
local notation "f" => cliqueBias K S
local notation "h" => cliqueCorrH K S
local notation "C" => projConfR K
local notation "E" => (Sᶜ : Finset (Option K))
local notation "d" => biasSq S

/-- The vector `A = h² - 1 / n` of Lemma `lem:sixgram`, cut to the square `Ω_δ`. -/
def cutA (t : Option K × Option K) : ℝ := if t ∈ omega S δ then overlap S t.1 t.2 else 0

/-- The vector `D = f_z² f_u²` of Lemma `lem:sixgram`. -/
def pairD (t : Option K × Option K) : ℝ := d t.1 * d t.2

/-- The vector `G = (n / √p) C_{zu} f_z f_u` of Lemma `lem:sixgram`. -/
def pairG (t : Option K × Option K) : ℝ := n / Real.sqrt p * C t.1 t.2 * (f t.1 * f t.2)

/-- The seven vectors `A, B, C', D, E', G, N` of Lemma `lem:sixgram` and its seventh vector, on
ordered exterior pairs; `A` is cut to `Ω_δ` and `N` is arbitrary. -/
def sevenVec : Fin 7 → Option K × Option K → ℝ :=
  ![cutA S δ, pairB S, pairC' S, pairD S, pairE' S, pairG S, N]

/-- Their Gram matrix on the exterior square, with mass `1 / p` on each ordered pair. -/
def sevenGram : Matrix (Fin 7) (Fin 7) ℝ :=
  of fun j k => (∑ t ∈ E ×ˢ E, sevenVec S δ N j t * sevenVec S δ N k t) / p

theorem sevenGram_posSemidef : (sevenGram S δ N).PosSemidef := by
  have he : sevenGram S δ N = p⁻¹ • ∑ t ∈ E ×ˢ E,
      vecMulVec (fun j => sevenVec S δ N j t) (fun j => sevenVec S δ N j t) := by
    ext j k
    simp [sevenGram, Matrix.sum_apply, vecMulVec_apply, div_eq_inv_mul]
  rw [he]
  refine (posSemidef_sum _ fun t _ => ?_).smul (inv_nonneg.mpr (Nat.cast_nonneg _))
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star
    (fun j => sevenVec S δ N j t)

theorem sevenGram_symm (j k : Fin 7) : sevenGram S δ N j k = sevenGram S δ N k j := by
  simp only [sevenGram, of_apply, mul_comm]

variable {S}

/-- A sum over the exterior square of a vector cut to `Ω_δ` is a sum over `Ω_δ`. -/
theorem sum_cutA_mul (x : Option K × Option K → ℝ) :
    ∑ t ∈ E ×ˢ E, cutA S δ t * x t = ∑ t ∈ omega S δ, overlap S t.1 t.2 * x t := by
  simp only [cutA, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (omega_subset δ)]

/-- `A C'` is the cut cross pairing with `h`. -/
theorem sevenGram_A_C' : sevenGram S δ N 0 2 = cross S δ h := by
  simp only [sevenGram, of_apply, sevenVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [sum_cutA_mul, cross]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [pairC']
  ring

/-- `A E'` is the cut cross pairing with the bias product. -/
theorem sevenGram_A_E' : sevenGram S δ N 0 4 = cross S δ (fun z u => f z * f u) := by
  simp only [sevenGram, of_apply, sevenVec]
  simp only [Fin.isValue, cons_val', cons_val_fin_one, cons_val_zero, Matrix.cons_val, cons_val_one]
  rw [sum_cutA_mul, cross]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [pairE']
  ring

theorem sevenGram_B_B (hp : 0 < p) : sevenGram S δ N 1 1 = BB S := by
  simp only [sevenGram, of_apply, sevenVec]
  simp only [Fin.isValue, cons_val', cons_val_fin_one, cons_val_zero, cons_val_one, ← sq]
  rw [sum_pairB_sq hp, mul_div_cancel_left₀ _ hp.ne']

theorem sevenGram_B_D : sevenGram S δ N 1 3 = BD S := by
  simp only [sevenGram, of_apply, sevenVec]
  simp only [Fin.isValue, cons_val', cons_val_fin_one, cons_val_zero, Matrix.cons_val, cons_val_one]
  rw [BD, sum_product]
  rfl

theorem sevenGram_D_D (hs : S.Nonempty) :
    sevenGram S δ N 3 3 = (moment S 2 / (n / Real.sqrt p)) ^ 2 := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  have hsq : ∑ t ∈ E ×ˢ E, pairD S t * pairD S t = (∑ z ∈ E, d z ^ 2) ^ 2 := by
    rw [sum_product, sq (Finset.sum _ _), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [pairD]
    ring
  simp only [sevenGram, of_apply, sevenVec]
  simp only [Fin.isValue, cons_val', cons_val_fin_one, cons_val_zero, Matrix.cons_val, cons_val_one]
  rw [hsq, moment, div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt hp.le]
  field_simp

/-- The squared conference entry is `0` on the diagonal and `1` off it. -/
theorem conf_sq (hq : Fintype.card K % 4 = 1) (z u : Option K) :
    C z u ^ 2 = if z = u then 0 else 1 := by
  by_cases hzu : z = u
  · simp [hzu, projConfR_diag hq]
  · simp [hzu, projConfR_sq_eq_one_of_ne hq hzu]

/-- Weighting an exterior double sum by `C²` deletes its diagonal. -/
theorem sum_conf_sq_mul (hq : Fintype.card K % 4 = 1) (X : Option K → Option K → ℝ) :
    ∑ z ∈ E, ∑ u ∈ E, C z u ^ 2 * X z u = ∑ z ∈ E, ∑ u ∈ E, X z u - ∑ z ∈ E, X z z := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have e (u : Option K) : C z u ^ 2 * X z u = X z u - if z = u then X z u else 0 := by
    rw [conf_sq hq]
    split_ifs <;> ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left hz]

/-- `GG ≤ H₂² = (1 - c_p²)²`, bounding the squared signs by one. -/
theorem sevenGram_G_G_le (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    sevenGram S δ N 5 5 ≤ moment S 1 ^ 2 := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  have hr : (n / Real.sqrt p) ^ 2 = n ^ 2 / p := by rw [div_pow, Real.sq_sqrt hp.le]
  simp only [sevenGram, of_apply, sevenVec]
  simp only [Fin.isValue, cons_val', cons_val_fin_one, cons_val_zero, Matrix.cons_val, cons_val_one]
  have hterm (t : Option K × Option K) : pairG S t * pairG S t ≤ n ^ 2 / p * (d t.1 * d t.2) := by
    have hC : C t.1 t.2 ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (conf_abs_le hq _ _) 2
    have he : pairG S t * pairG S t = n ^ 2 / p * (C t.1 t.2 ^ 2 * (d t.1 * d t.2)) := by
      simp only [pairG, biasSq, ← hr]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hC) (by positivity)
  calc (∑ t ∈ E ×ˢ E, pairG S t * pairG S t) / p
      ≤ (∑ t ∈ E ×ˢ E, n ^ 2 / p * (d t.1 * d t.2)) / p :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => hterm t) hp.le
    _ = moment S 1 ^ 2 := by
        rw [← Finset.mul_sum, sum_product, ← Finset.sum_mul_sum, moment]
        simp only [pow_one]
        field_simp

/-- `E'G = H₂ H₄ - (n / p) H₆`, exactly. -/
theorem sevenGram_E'_G (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty) :
    sevenGram S δ N 4 5 = moment S 1 * moment S 2 - n / p * moment S 3 := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  have hr : (n / Real.sqrt p) ^ 2 = n ^ 2 / p := by rw [div_pow, Real.sq_sqrt hp.le]
  simp only [sevenGram, of_apply, sevenVec]
  simp only [Fin.isValue, cons_val', cons_val_fin_one, cons_val_zero, Matrix.cons_val, cons_val_one]
  have hterm (z u : Option K) : pairE' S (z, u) * pairG S (z, u) =
      n ^ 2 / p * (C z u ^ 2 * (d z * d u * ((d z + d u) / 2))) := by
    simp only [pairE', pairG, biasSq, ← hr]
    ring
  have hsym : ∑ z ∈ E, ∑ u ∈ E, d z * d u * ((d z + d u) / 2) =
      (∑ z ∈ E, d z) * ∑ z ∈ E, d z ^ 2 := by
    have h1 (z u : Option K) : d z * d u * ((d z + d u) / 2) =
        (d z ^ 2 * d u + d z * d u ^ 2) / 2 := by ring
    simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
    ring
  rw [sum_product]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_conf_sq_mul hq (fun z u => d z * d u * ((d z + d u) / 2)), hsym]
  simp only [moment, pow_one]
  have h3 : ∑ z ∈ E, d z * d z * ((d z + d z) / 2) = ∑ z ∈ E, d z ^ 3 :=
    Finset.sum_congr rfl fun z _ => by ring
  rw [h3]
  field_simp

/-- `C'G = (1 - c_p²) H₄ - (n / p) H₄`, exactly, from the eigenvector identity
`∑_{u ∉ S} h_{zu} f_u = ((p - (n - 1)²) / n) f_z` and `h_{zz} = 1` off the clique. -/
theorem sevenGram_C'_G (hq : Fintype.card K % 4 = 1) (hs : S.Nonempty)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) :
    sevenGram S δ N 2 5 = (1 - cliqueCp S ^ 2) * moment S 2 - n / p * moment S 2 := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < p := by positivity
  have hr : (n / Real.sqrt p) ^ 2 = n ^ 2 / p := by rw [div_pow, Real.sq_sqrt hp.le]
  simp only [sevenGram, of_apply, sevenVec]
  simp only [Fin.isValue, cons_val', cons_val_fin_one, cons_val_zero, Matrix.cons_val, cons_val_one]
  have hterm (z u : Option K) : pairC' S (z, u) * pairG S (z, u) =
      n ^ 2 / p * (C z u ^ 2 * (h z u * (f z * f u) * ((d z + d u) / 2))) := by
    simp only [pairC', pairG, ← hr]
    ring
  have hrow (z : Option K) : ∑ u ∈ E, h z u * f u = (p - (n - 1) ^ 2) / n * f z := by
    rw [compl_eq_univ_sdiff]
    exact sum_ext_h_mul_f hq hs hc z
  have hhalf : ∑ z ∈ E, ∑ u ∈ E, h z u * (f z * f u) * ((d z + d u) / 2) =
      ∑ z ∈ E, ∑ u ∈ E, h z u * (f z * f u) * d z := by
    have h1 (z u : Option K) : h z u * (f z * f u) * ((d z + d u) / 2) =
        (h z u * (f z * f u) * d z + h u z * (f u * f z) * d u) / 2 := by
      rw [corr_symm (S := S) u z]
      ring
    have hswap : ∑ z ∈ E, ∑ u ∈ E, h u z * (f u * f z) * d u =
        ∑ z ∈ E, ∑ u ∈ E, h z u * (f z * f u) * d z := Finset.sum_comm
    simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, hswap]
    ring
  have hfull : ∑ z ∈ E, ∑ u ∈ E, h z u * (f z * f u) * d z =
      (p - (n - 1) ^ 2) / n * ∑ z ∈ E, d z ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have he : ∑ u ∈ E, h z u * (f z * f u) * d z = f z * d z * ∑ u ∈ E, h z u * f u := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [he, hrow, biasSq]
    ring
  have hdiag : ∑ z ∈ E, h z z * (f z * f z) * ((d z + d z) / 2) = ∑ z ∈ E, d z ^ 2 :=
    Finset.sum_congr rfl fun z hz => by
      rw [corr_self_of_not_mem hq hs (mem_compl.mp hz), biasSq]
      ring
  rw [sum_product]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_conf_sq_mul hq (fun z u => h z u * (f z * f u) * ((d z + d u) / 2)), hhalf, hfull,
    hdiag, moment, cliqueCp, div_pow, Real.sq_sqrt hp.le]
  field_simp

end SevenVectors

/-! ## The `7 × 7` exterior Gram block in the limit -/

section ExteriorGram

open FinalCliqueChartBridge FinalSlotIdentification FinalAssembly FinalResidualBridge

variable {a : Replay} {m : Fin 64 → ℝ}

theorem exterior_symm (j k : Fin 7) :
    readGram a.exterior m j k = readGram a.exterior m k j := by
  fin_cases j <;> fin_cases k <;> rfl

theorem exterior_A_C' : readGram a.exterior m 0 2 =
    4 * m 57 - 3 * ((a.q.c : ℝ) * m 1 + m 3) - a.q.c * m 9 := by
  simp [readGram, Replay.exterior, dot_unit, val_sub, val_mul, val_add]

theorem exterior_A_E' : readGram a.exterior m 0 4 = m 11 - a.q.c * m 9 := by
  simp [readGram, Replay.exterior, dot_unit, val_sub, val_mul]

theorem exterior_B_B : readGram a.exterior m 1 1 = m 8 := by
  simp [readGram, Replay.exterior, dot_unit]

theorem exterior_B_D : readGram a.exterior m 1 3 = m 7 := by
  simp [readGram, Replay.exterior, dot_unit]

theorem exterior_D_D : readGram a.exterior m 3 3 = a.b m := by
  simp [readGram, Replay.exterior, Replay.bound_eq]

theorem exterior_C'_G : readGram a.exterior m 2 5 = (1 - (a.q.c : ℝ) ^ 2) * m 1 := by
  simp [readGram, Replay.exterior, dot_unit, val_mul]

theorem exterior_E'_G : readGram a.exterior m 4 5 = (1 - (a.q.c : ℝ) ^ 2) * m 1 := by
  simp [readGram, Replay.exterior, dot_unit, val_mul]

theorem exterior_G_G : readGram a.exterior m 5 5 = (1 - (a.q.c : ℝ) ^ 2) ^ 2 * m 0 := by
  simp [readGram, Replay.exterior, dot_unit, val_mul]

/-- `n / p → 0` along the family. -/
theorem card_div_tendsto (e : ExteriorTraceLimits a m) :
    Tendsto (fun i => ((e.S i).card : ℝ) / Fintype.card (e.K i)) e.l (𝓝 0) := by
  have h := (e.hr.pow 2).mul e.hx
  rw [mul_zero] at h
  refine h.congr fun i => ?_
  have hn : 0 < ((e.S i).card : ℝ) := Nat.cast_pos.mpr (e.nonempty i).card_pos
  have hp : (0 : ℝ) ≤ Fintype.card (e.K i) := Nat.cast_nonneg _
  rw [div_pow, Real.sq_sqrt hp]
  field_simp

/-- `H₂ = 1 - c_p² → 1 - c²`. -/
theorem moment_one_tendsto' (e : ExteriorTraceLimits a m) :
    Tendsto (fun i => moment (e.S i) 1) e.l (𝓝 (1 - (a.q.c : ℝ) ^ 2)) :=
  ((e.cliqueCp_tendsto.pow 2).const_sub 1).congr fun i =>
    (moment_one (e.hq i) (e.nonempty i) (e.hcl i)).symm

/-- The entries of the exterior Gram block that `ExteriorTraceLimits` identifies:
`AC'`, `AE'`, `BB`, `BD`, `C'G`, `E'G`, and (as upper bounds) `DD` and `GG`. -/
def SevenDerived (j k : Fin 7) : Prop :=
  (j = 0 ∧ k = 2) ∨ (j = 0 ∧ k = 4) ∨ (j = 1 ∧ k = 1) ∨ (j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 3) ∨
    (j = 2 ∧ k = 5) ∨ (j = 4 ∧ k = 5) ∨ (j = 5 ∧ k = 5)

/-- Trace limits for the `7 × 7` exterior Gram block (Lemma `lem:sixgram` with the seventh
vector `N`), along the family of `e`: the concrete vectors `A` (cut to `Ω_δ`), `B`, `C'`, `D`,
`E'`, `G` and a seventh vector `N`.
The off-diagonal entries of their Gram matrix converge to the slots of `readGram a.exterior m`
and its diagonal entries are eventually at most the slots plus any `ε > 0`, as in the paper,
where the diagonals of `A`, `C'`, `D`, `E'`, `N` are increased.
Only the entries outside `SevenDerived` are asked for. -/
structure ExteriorGramLimits (a : Replay) (m : Fin 64 → ℝ) (e : ExteriorTraceLimits a m) where
  N : ∀ i, Option (e.K i) × Option (e.K i) → ℝ
  hoff : ∀ j k : Fin 7, j < k → ¬ SevenDerived j k →
    Tendsto (fun i => sevenGram (e.S i) (e.δ i) (N i) j k) e.l (𝓝 (readGram a.exterior m j k))
  hdiag : ∀ j : Fin 7, ¬ SevenDerived j j → ∀ ε > 0,
    ∀ᶠ i in e.l, sevenGram (e.S i) (e.δ i) (N i) j j ≤ readGram a.exterior m j j + ε

namespace ExteriorGramLimits

variable {e : ExteriorTraceLimits a m} (x : ExteriorGramLimits a m e)
include x

theorem tendsto_lt (j k : Fin 7) (hjk : j < k) :
    Tendsto (fun i => sevenGram (e.S i) (e.δ i) (x.N i) j k) e.l
      (𝓝 (readGram a.exterior m j k)) := by
  by_cases hd : SevenDerived j k
  · rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [exterior_A_C']
      exact e.hac.congr fun i => (sevenGram_A_C' _ _).symm
    · rw [exterior_A_E']
      exact e.hae.congr fun i => (sevenGram_A_E' _ _).symm
    · exact absurd hjk (lt_irrefl _)
    · rw [exterior_B_D]
      exact e.h₁.congr fun i => (sevenGram_B_D _ _).symm
    · exact absurd hjk (lt_irrefl _)
    · rw [exterior_C'_G]
      have h := (((e.cliqueCp_tendsto.pow 2).const_sub 1).mul e.hH).sub
        ((card_div_tendsto e).mul e.hH)
      rw [zero_mul, sub_zero] at h
      exact h.congr fun i => (sevenGram_C'_G _ _ (e.hq i) (e.nonempty i) (e.hcl i)).symm
    · rw [exterior_E'_G]
      have h := ((moment_one_tendsto' e).mul e.hH).sub ((card_div_tendsto e).mul e.h₆)
      rw [zero_mul, sub_zero] at h
      exact h.congr fun i => (sevenGram_E'_G _ _ (e.hq i) (e.nonempty i)).symm
    · exact absurd hjk (lt_irrefl _)
  · exact x.hoff j k hjk hd

theorem diag_le (hc : 0 < (a.q.c : ℝ)) (hone : m 0 = 1)
    (hb : (m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b m) (j : Fin 7) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in e.l, sevenGram (e.S i) (e.δ i) (x.N i) j j ≤ readGram a.exterior m j j + ε := by
  by_cases hd : SevenDerived j j
  · rcases hd with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, -⟩ | ⟨rfl, h⟩ | ⟨rfl, -⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · have ht : Tendsto (fun i => sevenGram (e.S i) (e.δ i) (x.N i) 1 1) e.l (𝓝 (m 8)) :=
        e.h₂.congr fun i => (sevenGram_B_B _ _ (by positivity)).symm
      rw [exterior_B_B]
      exact ((tendsto_order.1 ht).2 _ (lt_add_of_pos_right _ hε)).mono fun i hi => hi.le
    · exact absurd h (by decide)
    · have ht : Tendsto (fun i => sevenGram (e.S i) (e.δ i) (x.N i) 3 3) e.l
          (𝓝 ((m 1 / (a.q.c : ℝ)) ^ 2)) :=
        ((e.hH.div e.hr hc.ne').pow 2).congr fun i => (sevenGram_D_D _ _ (e.nonempty i)).symm
      rw [exterior_D_D]
      exact ((tendsto_order.1 ht).2 _ (lt_add_of_pos_right _ hε)).mono fun i hi =>
        hi.le.trans (by linarith only [hb])
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · have ht := (moment_one_tendsto' e).pow 2
      rw [exterior_G_G, hone, mul_one]
      exact ((tendsto_order.1 ht).2 _ (lt_add_of_pos_right _ hε)).mono fun i hi =>
        (sevenGram_G_G_le _ _ (e.hq i) (e.nonempty i)).trans hi.le
  · exact x.hdiag j hd ε hε

/-- **The `7 × 7` exterior Gram block** (`ExteriorResidual.gram`) from its trace limits: a limit
of the finite Gram matrices `sevenGram`, with the diagonal increased. -/
theorem gram (hc : 0 < (a.q.c : ℝ)) (hone : m 0 = 1) (hb : (m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b m) :
    (readGram a.exterior m).PosSemidef := by
  refine posSemidef_of_entry_limits (G := fun i => sevenGram (e.S i) (e.δ i) (x.N i))
    (fun i => sevenGram_posSemidef _ _ _) (fun j k hjk => ?_) (x.diag_le hc hone hb)
  rcases lt_or_gt_of_ne hjk with h | h
  · exact x.tendsto_lt j k h
  · rw [exterior_symm]
    exact (x.tendsto_lt k j h).congr fun i => sevenGram_symm _ _ _ _ _

end ExteriorGramLimits

end ExteriorGram

/-! ## Box bounds from the trace limits and the Gram blocks -/

section Box

open FinalCliqueChartBridge FinalSlotIdentification FinalAssembly FinalResidualBridge

variable {a : Replay} {m : Fin 64 → ℝ} (e : ExteriorTraceLimits a m)
include e

/-- `M₁² ≤ M₂ (H / c)²`: the Cauchy–Schwarz minor `BD² ≤ BB · DD` of `sevenGram` in the
limit. -/
theorem M₁_sq_le (hc : 0 < (a.q.c : ℝ)) : m 7 ^ 2 ≤ m 8 * (m 1 / (a.q.c : ℝ)) ^ 2 := by
  refine le_of_tendsto_of_tendsto' (e.h₁.pow 2) (e.h₂.mul ((e.hH.div e.hr hc.ne').pow 2))
    fun i => ?_
  have hp : (0 : ℝ) < Fintype.card (e.K i) := by positivity
  have h := sq_le_of_posSemidef (sevenGram_posSemidef (e.S i) (e.δ i) fun _ => 0) 1 3
  rwa [sevenGram_B_D, sevenGram_B_B _ _ hp, sevenGram_D_D _ _ (e.nonempty i)] at h

/-- `c⁴ M₁² ≤ H³`. -/
theorem M₁_sq_mul_le (hc : 0 < (a.q.c : ℝ)) : (a.q.c : ℝ) ^ 4 * m 7 ^ 2 ≤ m 1 ^ 3 := by
  have h1 := M₁_sq_le e hc
  have h2 := e.second
  have hH := e.H_nonneg
  have hcc : (a.q.c : ℝ) ^ 4 * (m 8 * (m 1 / (a.q.c : ℝ)) ^ 2) =
      (a.q.c : ℝ) ^ 2 * m 8 * m 1 ^ 2 := by
    field_simp
  calc (a.q.c : ℝ) ^ 4 * m 7 ^ 2 ≤ (a.q.c : ℝ) ^ 4 * (m 8 * (m 1 / (a.q.c : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (a.q.c : ℝ) ^ 2 * m 8 * m 1 ^ 2 := hcc
    _ ≤ m 1 * m 1 ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = m 1 ^ 3 := by ring

/-- `|M₁| ≤ 8 / 5` once `0.59 ≤ c`; on the last interval this bounds `b = M₁`. -/
theorem abs_M₁_le (hc0 : 59 / 100 ≤ (a.q.c : ℝ)) : |m 7| ≤ 8 / 5 := by
  have hc : 0 < (a.q.c : ℝ) := by linarith only [hc0]
  have h := M₁_sq_mul_le e hc
  have hH0 := e.H_nonneg
  have hH1 := e.H_le
  have hc2 : 3481 / 10000 ≤ (a.q.c : ℝ) ^ 2 := by nlinarith only [hc0]
  have hc4 : 12117 / 100000 ≤ (a.q.c : ℝ) ^ 4 := by nlinarith only [hc2]
  have hH : m 1 ≤ 6519 / 10000 := by linarith only [hH1, hc2]
  have hH3 : m 1 ^ 3 ≤ 2771 / 10000 := by
    calc m 1 ^ 3 ≤ (6519 / 10000) ^ 3 := pow_le_pow_left₀ hH0 hH 3
      _ ≤ 2771 / 10000 := by norm_num
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  nlinarith only [h, hH3, hc4, sq_nonneg (m 7)]

/-- The slots of `[7, 56)` whose box bound `|m i| ≤ 4` is derived here: `M₁`, `M₂`, `H₆`, `Z₀`,
`T₀`, `(Y₁)₁₁`, the two-matrix slots `28, 30, 34, 38, 46, 48`, `r` (slot 36) and `H₈`. -/
def boxSlots : Finset ℕ := {7, 8, 9, 10, 11, 25, 28, 30, 34, 36, 38, 46, 48, 55}

theorem limit_L_posSemidef (g : CliqueGramLimits a m e) :
    (!![m 34, m 46; m 46, m 48]).PosSemidef := by
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto g.hL (Eventually.of_forall fun i => ?_)
  refine (posSemidef_sum _ fun j _ => ?_).smul (by positivity)
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self
      (twoImages (cliqueBMat (e.S i)) (cliqueDMat (e.S i)) (extSample (e.S i) j))

theorem limit_M_posSemidef (g : CliqueGramLimits a m e) :
    (!![m 28, m 30; m 30, m 38]).PosSemidef := by
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto g.hM (Eventually.of_forall fun i => ?_)
  simp only [Set.mem_ofPred_eq]
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self _

/-- **Box bounds** (`ExteriorResidual.small` on the slots of `boxSlots`) from the exterior
trace limits and the Gram trace limits, for `0.59 ≤ c ≤ 0.6` and `b ≤ 8 / 5`. -/
theorem box (g : CliqueGramLimits a m e) (hc0 : 59 / 100 ≤ (a.q.c : ℝ))
    (hc1 : (a.q.c : ℝ) ≤ 6 / 10) (hb : (m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b m)
    (hbB : a.b m ≤ 8 / 5) (i : Fin 64) (hi : i.val ∈ boxSlots) : |m i| ≤ 4 := by
  set c := (a.q.c : ℝ) with hc_def
  have hc : 0 < c := by linarith only [hc0]
  have hc2 : 3481 / 10000 ≤ c ^ 2 := by nlinarith only [hc0]
  have hc2' : c ^ 2 ≤ 36 / 100 := by nlinarith only [hc0, hc1]
  have hne : 1 - c ^ 2 ≠ 0 := by linarith only [hc2']
  have hG := (g.toGramTraceLimits hc hb).gramBounds hne
  -- scalar facts from the exterior trace limits
  have hH0 := e.H_nonneg
  have hH : m 1 ≤ 2 / 3 := by linarith only [e.H_le, hc2]
  have h6 := e.h6
  have h6H := e.h6_le_H
  have h80 : 0 ≤ m 55 := ge_of_tendsto' e.h₈ fun i => moment_nonneg (e.hq i) 4
  have h8 := e.h8
  have hM2 := e.M₂_nonneg
  have hM2' : m 8 ≤ 2 := by nlinarith only [e.second, hc2, hH, hM2]
  have hcr := cross_le e hc
  have hHc : m 1 / c ≤ 2 := by rw [div_le_iff₀ hc]; linarith only [hH, hc0]
  have hHc0 : 0 ≤ m 1 / c := div_nonneg hH0 hc.le
  have h7 : |m 7| ≤ 8 / 5 := abs_M₁_le e hc0
  -- the Gram blocks
  have hD11 : 0 ≤ m 25 := by simpa [gramD] using hG.D.diag_nonneg (i := 1)
  have hD01 : m 10 ^ 2 ≤ m 1 * m 25 := by simpa [gramD] using sq_le_of_posSemidef hG.D 0 1
  have hD13 : m 36 ^ 2 ≤ m 25 * m 55 := by simpa [gramD] using sq_le_of_posSemidef hG.D 1 3
  have hCD : 0 ≤ m 9 - c ^ 2 * m 7 - m 25 := by
    simpa [gramCSubD, gramC, gramD] using hG.CD.diag_nonneg (i := 1)
  have hK0 : 0 ≤ m 8 - m 34 - c ^ 2 / (1 - c ^ 2) * m 28 := by
    simpa [schurK] using hG.K.diag_nonneg (i := 0)
  have hK1 : 0 ≤ a.b m - m 48 - c ^ 2 / (1 - c ^ 2) * m 38 := by
    simpa [schurK] using hG.K.diag_nonneg (i := 1)
  have hL := limit_L_posSemidef e g
  have hL0 : 0 ≤ m 34 := by simpa using hL.diag_nonneg (i := 0)
  have hL1 : 0 ≤ m 48 := by simpa using hL.diag_nonneg (i := 1)
  have hL01 : m 46 ^ 2 ≤ m 34 * m 48 := by simpa using sq_le_of_posSemidef hL 0 1
  have hM := limit_M_posSemidef e g
  have hM0 : 0 ≤ m 28 := by simpa using hM.diag_nonneg (i := 0)
  have hM1 : 0 ≤ m 38 := by simpa using hM.diag_nonneg (i := 1)
  have hM01 : m 30 ^ 2 ≤ m 28 * m 38 := by simpa using sq_le_of_posSemidef hM 0 1
  have hk : 1 / 2 ≤ c ^ 2 / (1 - c ^ 2) := by
    rw [le_div_iff₀ (by linarith only [hc2'])]
    linarith only [hc2]
  have h7' := abs_le.mp h7
  -- the bounds
  have b7 : |m 7| ≤ 4 := by linarith only [h7]
  have b8 : |m 8| ≤ 4 := abs_le.mpr ⟨by linarith only [hM2], by linarith only [hM2']⟩
  have b9 : |m 9| ≤ 4 := abs_le.mpr ⟨by linarith only [h6], by linarith only [h6H, hH]⟩
  have b55 : |m 55| ≤ 4 := abs_le.mpr ⟨by linarith only [h80], by linarith only [h8, h6H, hH]⟩
  have b11 : |m 11| ≤ 4 := by
    have h := abs_le.mp hcr
    have hcm : c * m 9 ≤ 1 := by nlinarith only [hc1, hc, h6, h6H, hH]
    have hcm0 : 0 ≤ c * m 9 := mul_nonneg hc.le h6
    exact abs_le.mpr ⟨by linarith only [h.1, hHc, hcm0], by linarith only [h.2, hHc, hcm]⟩
  have h25 : m 25 ≤ 3 := by nlinarith only [hCD, h6H, hH, h7', hc2', hc2]
  have b25 : |m 25| ≤ 4 := abs_le.mpr ⟨by linarith only [hD11], by linarith only [h25]⟩
  have b10 : |m 10| ≤ 4 := abs_le_of_sq_le_sq (by nlinarith only [hD01, hH, hH0, h25, hD11])
    (by norm_num)
  have b36 : |m 36| ≤ 4 := abs_le_of_sq_le_sq
    (by nlinarith only [hD13, h8, h6H, hH, h80, h25, hD11]) (by norm_num)
  have h28 : m 28 ≤ 4 := by nlinarith only [hK0, hL0, hM2', hk, hM0]
  have h38 : m 38 ≤ 16 / 5 := by nlinarith only [hK1, hL1, hbB, hk, hM1]
  have h48 : m 48 ≤ 8 / 5 := by nlinarith only [hK1, hbB, hk, hM1]
  have h34 : m 34 ≤ 2 := by nlinarith only [hK0, hM2', hk, hM0]
  have b28 : |m 28| ≤ 4 := abs_le.mpr ⟨by linarith only [hM0], h28⟩
  have b38 : |m 38| ≤ 4 := abs_le.mpr ⟨by linarith only [hM1], by linarith only [h38]⟩
  have b48 : |m 48| ≤ 4 := abs_le.mpr ⟨by linarith only [hL1], by linarith only [h48]⟩
  have b34 : |m 34| ≤ 4 := abs_le.mpr ⟨by linarith only [hL0], by linarith only [h34]⟩
  have b46 : |m 46| ≤ 4 := abs_le_of_sq_le_sq (by nlinarith only [hL01, hL0, hL1, h34, h48])
    (by norm_num)
  have b30 : |m 30| ≤ 4 := abs_le_of_sq_le_sq (by nlinarith only [hM01, hM0, hM1, h28, h38])
    (by norm_num)
  obtain ⟨v, hv⟩ := i
  simp only [boxSlots, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [b7, b8, b9, b10, b11, b25, b28, b30, b34, b36, b38, b46, b48, b55]

end Box

/-! ## The leaner reduction to `Paley.main` -/

section Reduction

open FinalCliqueChartBridge FinalSlotIdentification FinalAssembly SignedChainBridge
  FinalResidualBridge

/-- `b ≤ 8 / 5` on a bounded interval with `m 0 = 1`, `H ≤ 1` and `c² ≥ 1 / 3`. -/
theorem b_le_of_interval (a : Replay) (m : Fin 64 → ℝ) (hhi : (a.hi : ℝ) ≠ 0) (hone : m 0 = 1)
    (hc2 : 1 / 3 ≤ (a.q.c : ℝ) ^ 2) (hlo : 0 ≤ (a.lo : ℝ)) (hhi0 : 0 ≤ (a.hi : ℝ))
    (hs : (a.lo : ℝ) + a.hi ≤ 1 / 2) (hH1 : m 1 ≤ 1) : a.b m ≤ 8 / 5 := by
  rw [Replay.b, intervalBound, ite_eq_right hhi, hone, div_le_iff₀ (by linarith only [hc2])]
  nlinarith only [hc2, hlo, hhi0, hs, hH1, mul_nonneg hlo hhi0]

/-- `b ≤ 8 / 5` on the last interval, where `b = M₁`. -/
theorem b_le_of_hi_zero {a : Replay} {m : Fin 64 → ℝ} (e : ExteriorTraceLimits a m)
    (hhi : (a.hi : ℝ) = 0) (hc0 : 59 / 100 ≤ (a.q.c : ℝ)) : a.b m ≤ 8 / 5 := by
  rw [Replay.b, intervalBound, ite_eq_left_of_eq_true _ _ (eq_true hhi)]
  exact (abs_le.mp (abs_M₁_le e hc0)).2

/-- A chart core together with one family of cliques whose exterior traces converge to the
slots of `m`, the cubic-overlap trace limit `BT → m 2`, the Gram trace limits with the concrete
bias (`ConcreteGramLimits`), the trace limits of the seven exterior vectors
(`ExteriorGramLimits`), the box bounds of the slots outside `boxSlots`, the long box bounds,
and the interval-specific residual `B`.
Compared with `FinalResidualBridge.ResidualChartState`, the weight `f` and `hf`, the six `W`,
`F` entries of `C_*` and `D_*`, the `7 × 7` exterior Gram block (now a consequence of trace
limits for the concrete vectors `A, B, C', D, E', G`, eight of whose entries are derived), and
the box bounds of the fourteen slots of `boxSlots` are not asked for. -/
structure ConcreteChartState (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (B : (m : Fin 64 → ℝ) → ExteriorTraceLimits a m → Prop) extends ChartCore a p H where
  ext : ExteriorTraceLimits a m
  hBT : Tendsto (fun i => cubeTrace (ext.S i)) ext.l (𝓝 (m 2))
  grams : ConcreteGramLimits a m ext
  sevens : ExteriorGramLimits a m ext
  smallRest : ∀ i : Fin 64, 7 ≤ i.val → i.val < 56 → i.val ∉ boxSlots → |m i| ≤ 4
  long : ∀ i, |l i| ≤ 4
  extra : B m ext

namespace ConcreteChartState

variable {a : Replay} {p : Mega9OuterParams} {H : ℝ}
  {B : (m : Fin 64 → ℝ) → ExteriorTraceLimits a m → Prop}

/-- The `ResidualChartState` of `FinalResidualBridge`, given `0.59 ≤ c ≤ 0.6`, the side
condition `(H / c)² ≤ b` and `b ≤ 8 / 5`. -/
def toResidualChartState (u : ConcreteChartState a p H B) (hc0 : 59 / 100 ≤ (a.q.c : ℝ))
    (hc1 : (a.q.c : ℝ) ≤ 6 / 10) (hb : (u.m 1 / (a.q.c : ℝ)) ^ 2 ≤ a.b u.m)
    (hbB : a.b u.m ≤ 8 / 5) : ResidualChartState a p H B :=
  { u.toChartCore with
    ext := u.ext
    hBT := u.hBT
    grams := u.grams.toCliqueGramLimits
    residual :=
      ⟨u.sevens.gram (by linarith only [hc0]) u.grams.one hb,
        fun i h7 h56 => if hi : i.val ∈ boxSlots then
          box u.ext u.grams.toCliqueGramLimits hc0 hc1 hb hbB i hi
        else u.smallRest i h7 h56 hi,
        u.long⟩
    extra := u.extra }

end ConcreteChartState

theorem low_c_mem : 59 / 100 ≤ (low.q.c : ℝ) ∧ (low.q.c : ℝ) ≤ 6 / 10 := by
  rw [low_c]; norm_num

theorem mid_c_mem : 59 / 100 ≤ (mid.q.c : ℝ) ∧ (mid.q.c : ℝ) ≤ 6 / 10 := by
  rw [mid_c]; norm_num

theorem high_c_mem : 59 / 100 ≤ (high.q.c : ℝ) ∧ (high.q.c : ℝ) ≤ 6 / 10 := by
  rw [high_c]; norm_num

variable {H : ℝ}

/-- The first-interval residual state. -/
def ConcreteChartState.toLow
    (u : ConcreteChartState low finalLow H (LowJensenTraces low))
    (hH : H ∈ Set.Icc 0 (161 / 100000)) :
    ResidualChartState low finalLow H (LowJensenTraces low) :=
  u.toResidualChartState low_c_mem.1 low_c_mem.2
    (sq_div_le_b_of_interval low u.m (by rw [low_hi]; norm_num) u.grams.one low_c_pos
      (by rw [low_lo, u.atH]; exact hH.1) (by rw [low_hi, u.atH]; exact hH.2))
    (b_le_of_interval low u.m (by rw [low_hi]; norm_num) u.grams.one
      (by rw [low_c]; norm_num) (by rw [low_lo]) (by rw [low_hi]; norm_num)
      (by rw [low_lo, low_hi]; norm_num)
      (by linarith only [u.ext.H_le, sq_nonneg (low.q.c : ℝ)]))

/-- The middle-interval residual state. -/
def ConcreteChartState.toMid
    (u : ConcreteChartState mid finalMid H (NoResidual mid))
    (hH : H ∈ Set.Icc (161 / 100000) (6 / 1000)) :
    ResidualChartState mid finalMid H (NoResidual mid) :=
  u.toResidualChartState mid_c_mem.1 mid_c_mem.2
    (sq_div_le_b_of_interval mid u.m (by rw [mid_hi]; norm_num) u.grams.one mid_c_pos
      (by rw [mid_lo, u.atH]; exact hH.1) (by rw [mid_hi, u.atH]; exact hH.2))
    (b_le_of_interval mid u.m (by rw [mid_hi]; norm_num) u.grams.one
      (by rw [mid_c]; norm_num) (by rw [mid_lo]; norm_num) (by rw [mid_hi]; norm_num)
      (by rw [mid_lo, mid_hi]; norm_num)
      (by linarith only [u.ext.H_le, sq_nonneg (mid.q.c : ℝ)]))

/-- The last-interval residual state; the side condition comes from the ANOVA levels and
`b = M₁ ≤ 8 / 5` from `abs_M₁_le`. -/
def ConcreteChartState.toHigh
    (u : ConcreteChartState high finalHigh H (NoResidual high)) :
    ResidualChartState high finalHigh H (NoResidual high) :=
  u.toResidualChartState high_c_mem.1 high_c_mem.2
    (sq_div_le_b_of_hi_zero high u.m (by rw [high_hi]; norm_num)
      (anovaLevels_of_cubeTrace u.ext high_c_pos u.hBT).jensen)
    (b_le_of_hi_zero u.ext (by rw [high_hi]; norm_num) high_c_mem.1)

/-- The leaner input for the `0.59395` bound.
On each interval it asks for a `ConcreteChartState`: the chart core, one family of
finite-field cliques whose exterior traces (including `BT → m 2`) converge to the slots of
`m`, the Gram trace limits with the concrete bias and clique matrices, the trace limits of
the seven exterior vectors, the box bounds outside `boxSlots`, the long box bounds, and on the
first interval the two Jensen traces.
Compared with `FinalResidualInput`, the weight `f` of `C_*`, `D_*` and its bound `hf`, six of
their sixteen entries, the `7 × 7` exterior Gram block as a bare positivity hypothesis, and
fourteen of the forty-nine `small` box bounds are not asked for. -/
structure FinalConcreteInput : Prop where
  low : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (ConcreteChartState FinalAssembly.low finalLow H
      (LowJensenTraces FinalAssembly.low))
  mid : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty (ConcreteChartState FinalAssembly.mid finalMid H (NoResidual FinalAssembly.mid))
  high : ∀ {Hr : ℝ}, LimitingCliqueLaw (2969 / 5000) Hr →
    6 / 1000 ≤ Hr →
    Nonempty (ConcreteChartState FinalAssembly.high finalHigh Hr
      (NoResidual FinalAssembly.high))

/-- The leaner input implies the residual input of `FinalResidualBridge`. -/
theorem FinalConcreteInput.toResidualInput (h : FinalConcreteInput) : FinalResidualInput where
  low hlim hH := (h.low hlim hH).map fun u => u.toLow hH
  mid hlim hH := (h.mid hlim hH).map fun u => u.toMid hH
  high hlim hH := (h.high hlim hH).map fun u => u.toHigh

/-- `paleyCliqueConst < 0.59395` from the leaner input. -/
theorem cliqueBound_c59395_of_concreteInput (h : FinalConcreteInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_residualInput h.toResidualInput

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from the leaner input. -/
theorem main_of_concreteInput (h : FinalConcreteInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_residualInput h.toResidualInput

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from the leaner input. -/
theorem table1_cascade_of_concreteInput (h : FinalConcreteInput) :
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
  table1_cascade_of_residualInput h.toResidualInput

/-- Row 12 (`5 / 8`) from the leaner input. -/
theorem row12_of_concreteInput (h : FinalConcreteInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_residualInput h.toResidualInput

end Reduction

end Paley.Higher.FinalExteriorDischarge

end
