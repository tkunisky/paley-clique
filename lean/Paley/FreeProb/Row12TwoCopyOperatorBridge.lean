/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.TwoCopiesRowLimitBridge
public import Paley.FreeProb.CliqueFrameArithmeticBridge
public import Paley.FreeProb.CliqueFrameSecondMoment

import Mathlib.Tactic

/-!
# Row 12 (`5 / 8`): the two-copy chart operator

Finite-field, operator-level half of `lem:copies` and `eq:twocol` (`paper.tex`, Section 14).
On the local chart `D = localSet K` of an ordered anchor triple `T` of a projective clique `S`,
with `v = v_T` the normalized clique indicator and `D(t)` any vertex shift (in the paper
`D(t) = t - c`), the two columns `v₂ = (v, D(V) v)` live on `D × Fin 2` and the stacked rows are
`u = (v, D(V) v, X v, X D(V) v)`.

* `LowerEdge`: the lower-edge arithmetic of `lem:copies`. The branch value `u = (4√7 - 8) / 3`
 solves `u = 1 / (1 + 3u / 16)`, the root is `r = 1 + u / 4 = (1 + √7) / 3`, the inverse moment
 of `A_- = I + X²` is `diag(1 / r, 1 - 1 / r)` with inverse `diag(r, 3 + √7)`, and the rounded
 `R_- = diag(1.21525, 5.6457)` is strictly below it (`lowerEdgeMoment_inv_sub_posDef`).
* `Amplified`: for any symmetric `X` on a finite index type, the frame map `𝓕 = (I₂, X I₂)`,
 the block-diagonal `G(V)`, and the exact identities
 `⟨v₂, 𝓕 G 𝓕* v₂⟩ = ∑ₓ ⟨u(x), G_x u(x)⟩` (`pairVec_twoCopyLHS`) and
 `⟨v₂, (A_+ ⊗ P₀ + A_- ⊗ N₀) v₂⟩ = ∑ᵢⱼ P₀ᵢⱼ ⟨vᵢ, A_+ vⱼ⟩ + N₀ᵢⱼ ⟨vᵢ, A_- vⱼ⟩`
 (`pairVec_twoCopyRHS`); the tree energy `∑ₓ ⟨u(x), H₀ u(x)⟩` equals the latter plus the
 `P₀`-weighted form of `I / 4 + B - X²` for any pair operator `B` (`treeForm_stackVec`).
* `CliqueSupport`: two distinct points in the support of `v_T` are adjacent, so every `B_b`
 has the form of `B₀` on the two columns (`dotProduct_opBb_eq_opB0`); and `eq:bzero` gives
 `I / 4 + B₀ - X² = (3 / 4q) I + (3 / 2q) J` exactly (`quarter_add_opB0_sub_localX_sq`).
* `ChartOperator`: the concrete `T_p = A_+ ⊗ P₀ + A_- ⊗ N₀ - 𝓕 G(V) 𝓕*` (`chartTp`) with the
 certified `z', λ', P₀, N₀, R, Q` of `FiveEighthsCert` and `A_+ = z' I - B_b - λ' X`. Exactly,
 `⟨v₂, 𝓕 G(V) 𝓕* v₂⟩ = ⟨u, G(V) u⟩` (`chartLHS_form`) and
 `⟨v₂, (A_+ ⊗ P₀ + A_- ⊗ N₀) v₂⟩ = ⟨u, H₀ u⟩ - δ_T` with an explicit defect
 `δ_T = (3 / 4q) Σ P₀ᵢⱼ ⟨vᵢ, vⱼ⟩ + (3 / 2q) Σ P₀ᵢⱼ (Σ vᵢ)(Σ vⱼ) ≥ 0` (`chartRHS_form`,
 `chartDefect_nonneg`). Hence `⟨u, (G(V) - H₀) u⟩ = -⟨v₂, T_p v₂⟩ - δ_T ≤ -⟨v₂, T_p v₂⟩`
 for every anchor triple (`chartRowEnergy_eq`), with no error term in the unfavorable
 direction, and on average over triples (`chartTwoCopyEnergy_le`). The `J` part of `δ_T` is of
 order `n / q`, not `1 / q`; its sign is what makes the inequality exact.
* `FrameTrace`, `FrameExpansion`, `Compressed`: `τ(F A) = E_T ⟨v_T, A v_T⟩` for the normalized
 clique frame (`normTrace_cliqueFrame_mul`), the lift `𝓓 v = (v, D(V) v)` with
 `E_T ⟨v₂, T_p v₂⟩ = τ(F 𝓓* T_p 𝓓)` (`chartOperatorForm_eq_normTrace`), and the tail bound
 `E_T ⟨v₂, T_p v₂⟩ ≥ -√(τ(F²) τ(E²))` whenever `E` is symmetric and `𝓓* T_p 𝓓 + E ⪰ 0`
 (`neg_sqrt_le_chartOperatorForm`).
* `RowTwelve`: the Hasse discharge of the quartet hypothesis, and two conditional forms of
 `paleyCliqueConst < 5 / 8`: `paleyCliqueConst_lt_fiveEighths_of_twoCopy_operator_lower`
 (from `liminf E_T ⟨v₂, T_p v₂⟩ ≥ 0`) and `paleyCliqueConst_lt_fiveEighths_of_twoCopy_moments`
 (from a tail majorant `E` with `log p · τ(E²) → 0`, using `τ(F²) ≤ C log p` from
 `CliqueFrameSecondMoment`).

## What remains open

Both Row 12 theorems keep the hypothesis `hcomp`: the finite independent-mark energy
`finiteInteriorEnergy + finiteExteriorEnergy` of `TwoCopiesRowLimitBridge` exceeds the chart
energy `E_T ⟨u_T, (G(V) - H₀) u_T⟩` by at most `o(1)`. The two are different finite objects:
the row energies average over independent marks `(i, j, k)` on `ℙ¹` with the full conference
matrix and the agreement mask, while the chart energy uses the compressed `X = P U P` on one
chart per ordered triple. Their comparison is the paper's passage "on the clique `u` has rows
`v(x) W(t) (1, m)` up to vanishing norm error" together with the anchor resampling in
`lem:exmean`, and is not proved here. The operator input (`hop`, or the tail majorant in the
moments form) is also open: positivity of `T_p` in the free-product model by `lem:copies` does
not by itself control the negative spectral mass of the finite chart operator, and the step
from a moment bound on `(M - T_p)^k` to a tail majorant needs the spectral theorem and is not
done here.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12TwoCopyOperatorBridge

open Finset Filter Matrix Topology
open Paley.Tree Paley.FreeProb.FiveFaceCliqueBridge Paley.FreeProb.TwoCopiesRowLimitBridge
open scoped BigOperators Kronecker

/-! ## The lower-edge resolvent of `lem:copies` -/

section LowerEdge

/-- The lower-edge root `r = (1 + √7) / 3` of `lem:copies`. -/
def lowerEdgeRoot : ℝ := (1 + Real.sqrt 7) / 3

/-- The lower-edge branch value `u = (4 √7 - 8) / 3`, so that the branch at `i` is `-i u`. -/
def lowerEdgeBranch : ℝ := (4 * Real.sqrt 7 - 8) / 3

theorem sqrt_seven_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)

theorem lt_sqrt_seven : (264575 / 100000 : ℝ) < Real.sqrt 7 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem lowerEdgeBranch_pos : 0 < lowerEdgeBranch := by
  unfold lowerEdgeBranch
  linarith [lt_sqrt_seven]

/-- The branch equation `u = 1 / (1 + 3 u / 16)` of the tree resolvent of `A_- = I + X²`. -/
theorem lowerEdgeBranch_fixed :
    lowerEdgeBranch = 1 / (1 + 3 * lowerEdgeBranch / 16) := by
  have hpos := lowerEdgeBranch_pos
  rw [eq_div_iff (by positivity)]
  unfold lowerEdgeBranch
  nlinarith [sqrt_seven_sq]

/-- The root equation `1 / r = 1 / (1 + u / 4)`. -/
theorem lowerEdgeRoot_eq : lowerEdgeRoot = 1 + lowerEdgeBranch / 4 := by
  unfold lowerEdgeRoot lowerEdgeBranch
  ring

theorem lowerEdgeRoot_pos : 0 < lowerEdgeRoot := by
  unfold lowerEdgeRoot
  positivity

/-- The second entry of the inverse moment: `1 / (1 - 1 / r) = 3 + √7`. -/
theorem inv_one_sub_inv_lowerEdgeRoot : 1 / (1 - 1 / lowerEdgeRoot) = 3 + Real.sqrt 7 := by
  have h7 := lt_sqrt_seven
  have hs : Real.sqrt 7 - 2 ≠ 0 := by linarith
  have h1 : 1 + Real.sqrt 7 ≠ 0 := by linarith
  have he : 1 - 1 / lowerEdgeRoot = (Real.sqrt 7 - 2) / (1 + Real.sqrt 7) := by
    unfold lowerEdgeRoot
    field_simp
    ring
  rw [he, one_div_div, div_eq_iff hs]
  nlinarith [sqrt_seven_sq]

/-- The first rounded entry of `R_-` is below `r`. -/
theorem twoCopiesRminus_zero_lt : twoCopiesRminus 0 0 < lowerEdgeRoot := by
  simp only [twoCopiesRminus, of_apply, cons_val', cons_val_zero, empty_val',
    cons_val_fin_one, lowerEdgeRoot]
  linarith [lt_sqrt_seven]

/-- The second rounded entry of `R_-` is below `1 / (1 - 1 / r)`. -/
theorem twoCopiesRminus_one_lt : twoCopiesRminus 1 1 < 1 / (1 - 1 / lowerEdgeRoot) := by
  rw [inv_one_sub_inv_lowerEdgeRoot]
  simp only [twoCopiesRminus, of_apply, cons_val', cons_val_one, empty_val', cons_val_fin_one]
  linarith [lt_sqrt_seven]

/-- The lower-edge inverse moment `diag(1 / r, 1 - 1 / r)` of `lem:copies`. -/
def lowerEdgeMoment : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![1 / lowerEdgeRoot, 1 - 1 / lowerEdgeRoot]

theorem lowerEdgeMoment_inv :
    lowerEdgeMoment⁻¹ = diagonal ![lowerEdgeRoot, 3 + Real.sqrt 7] := by
  have hr := lowerEdgeRoot_pos
  have h7 := lt_sqrt_seven
  have hne : 1 - 1 / lowerEdgeRoot ≠ 0 := by
    intro h
    have := inv_one_sub_inv_lowerEdgeRoot
    rw [h, div_zero] at this
    linarith
  refine Matrix.inv_eq_left_inv ?_
  rw [lowerEdgeMoment, diagonal_mul_diagonal, ← inv_one_sub_inv_lowerEdgeRoot]
  ext i j
  have hne' : 1 - lowerEdgeRoot⁻¹ ≠ 0 := by simpa only [one_div] using hne
  fin_cases i <;> fin_cases j <;> simp [hr.ne', inv_mul_cancel₀ hne']

/-- `lem:copies`, lower edge: the rounded `R_-` is strictly below the exact inverse moment. -/
theorem lowerEdgeMoment_inv_sub_posDef : (lowerEdgeMoment⁻¹ - twoCopiesRminus).PosDef := by
  have h0 := twoCopiesRminus_zero_lt
  have h1 := twoCopiesRminus_one_lt
  rw [inv_one_sub_inv_lowerEdgeRoot] at h1
  have he : lowerEdgeMoment⁻¹ - twoCopiesRminus =
      diagonal ![lowerEdgeRoot - twoCopiesRminus 0 0, 3 + Real.sqrt 7 - twoCopiesRminus 1 1] := by
    rw [lowerEdgeMoment_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoCopiesRminus]
  rw [he, posDef_diagonal_iff]
  intro i
  fin_cases i <;> simp <;> linarith

end LowerEdge

/-! ## The amplified operators on `ι × Fin 2` -/

section Amplified

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The stacked pair `v₂ = (v₀, v₁)` on `ι × Fin 2`. -/
def pairVec (v : Fin 2 → ι → ℝ) : ι × Fin 2 → ℝ := fun p => v p.2 p.1

/-- First selector of `𝓕 = (I₂, X I₂)`: the source coordinates of a row in `Fin 4`. -/
def frameSel₀ : Matrix (Fin 2) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0]

/-- Second selector of `𝓕 = (I₂, X I₂)`: the `X`-image coordinates of a row in `Fin 4`. -/
def frameSel₁ : Matrix (Fin 2) (Fin 4) ℝ := !![0, 0, 1, 0; 0, 0, 0, 1]

/-- The frame map `𝓕 = (I₂, X I₂) = I ⊗ sel₀ + X ⊗ sel₁` from `ι × Fin 4` to `ι × Fin 2`. -/
def frameMat (X : Matrix ι ι ℝ) : Matrix (ι × Fin 2) (ι × Fin 4) ℝ :=
  of fun p q => (if p.1 = q.1 then frameSel₀ p.2 q.2 else 0) + X p.1 q.1 * frameSel₁ p.2 q.2

/-- The block-diagonal operator `G(V) = diag_x G_x` on `ι × Fin 4`. -/
def blockDiag (G : ι → Matrix (Fin 4) (Fin 4) ℝ) : Matrix (ι × Fin 4) (ι × Fin 4) ℝ :=
  fun p q => if p.1 = q.1 then G p.1 p.2 q.2 else 0

/-- The left side `𝓕 G(V) 𝓕*` of `lem:copies`. -/
def twoCopyLHS (X : Matrix ι ι ℝ) (G : ι → Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  frameMat X * blockDiag G * (frameMat X)ᵀ

/-- The right side `A_+ ⊗ P₀ + A_- ⊗ N₀` of `lem:copies`. -/
def twoCopyRHS (Ap Am : Matrix ι ι ℝ) (P N : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  Ap ⊗ₖ P + Am ⊗ₖ N

/-- The stacked row `u(s) = (v₀, v₁, X v₀, X v₁)(s)` of `eq:twocol`. -/
def stackVec (X : Matrix ι ι ℝ) (v : Fin 2 → ι → ℝ) (s : ι) : Fin 4 → ℝ :=
  twoCopiesRow (fun i => v i s) (fun i => (X *ᵥ v i) s)

theorem frameMat_transpose_mulVec (X : Matrix ι ι ℝ) (hX : Xᵀ = X) (v : Fin 2 → ι → ℝ) :
    (frameMat X)ᵀ *ᵥ pairVec v = fun q => stackVec X v q.1 q.2 := by
  ext ⟨y, a⟩
  have hXs : ∀ x, X x y = X y x := fun x => by
    rw [← transpose_apply X y x, hX]
  fin_cases a <;>
    simp [mulVec, dotProduct, frameMat, Fintype.sum_prod_type, Fin.sum_univ_two, pairVec,
      stackVec, twoCopiesRow, frameSel₀, frameSel₁, hXs]

theorem dotProduct_blockDiag (G : ι → Matrix (Fin 4) (Fin 4) ℝ) (w : ι × Fin 4 → ℝ) :
    w ⬝ᵥ blockDiag G *ᵥ w = ∑ s, (fun a => w (s, a)) ⬝ᵥ G s *ᵥ (fun a => w (s, a)) := by
  simp [dotProduct, mulVec, blockDiag, Fintype.sum_prod_type]

/-- `eq:twocol`, left side: `⟨v₂, 𝓕 G(V) 𝓕* v₂⟩ = ∑ₛ ⟨u(s), G_s u(s)⟩` identically. -/
theorem pairVec_twoCopyLHS (X : Matrix ι ι ℝ) (hX : Xᵀ = X)
    (G : ι → Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 2 → ι → ℝ) :
    pairVec v ⬝ᵥ twoCopyLHS X G *ᵥ pairVec v =
      ∑ s, stackVec X v s ⬝ᵥ G s *ᵥ stackVec X v s := by
  rw [twoCopyLHS, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    frameMat_transpose_mulVec X hX, dotProduct_blockDiag]

omit [DecidableEq ι] in
/-- `eq:twocol`, right side: the amplified form is the weighted sum of the scalar forms. -/
theorem pairVec_twoCopyRHS (Ap Am : Matrix ι ι ℝ) (P N : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin 2 → ι → ℝ) :
    pairVec v ⬝ᵥ twoCopyRHS Ap Am P N *ᵥ pairVec v =
      ∑ i, ∑ j, (P i j * (v i ⬝ᵥ Ap *ᵥ v j) + N i j * (v i ⬝ᵥ Am *ᵥ v j)) := by
  simp only [dotProduct, mulVec, twoCopyRHS, Matrix.add_apply, kroneckerMap_apply, pairVec,
    Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The tree energy of the stacked rows, against an arbitrary pair operator `B` in
`A_+ = z I - B - λ X`. The defect is the form of `I / 4 + B - X²` weighted by `P₀`. -/
theorem treeForm_stackVec (X B : Matrix ι ι ℝ) (hX : Xᵀ = X) (v : Fin 2 → ι → ℝ)
    (P N : Matrix (Fin 2) (Fin 2) ℝ) (z lam : ℝ) :
    ∑ s, stackVec X v s ⬝ᵥ twoCopiesH z lam P N *ᵥ stackVec X v s =
      ∑ i, ∑ j, (P i j * (v i ⬝ᵥ (z • 1 - B - lam • X) *ᵥ v j) +
        N i j * (v i ⬝ᵥ (1 + X * X) *ᵥ v j)) +
      ∑ i, ∑ j, P i j * (v i ⬝ᵥ ((1 / 4 : ℝ) • 1 + B - X * X) *ᵥ v j) := by
  have h := twoCopiesH_quad X (X * X - (1 / 4 : ℝ) • 1) (X * X - (1 / 4 : ℝ) • 1) hX
    (by abel) v (fun _ _ => rfl) P N 0 z lam
  simp only at h
  simp only [stackVec]
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, smul_eq_mul, sub_zero, zero_smul, add_zero, one_smul]
  ring

end Amplified

/-! ## Clique-chart supports and the two pair kernels -/

section CliqueSupport

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Two distinct points in the support of a clique chart vector are adjacent in the chart. -/
theorem projConfR_eq_one_of_cliqueChartVec (hq : Fintype.card K % 4 = 1)
    {S : Finset (Option K)} (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1)
    {T : Option K × Option K × Option K} (hT : T ∈ Spectral.orderedTriples S)
    {x y : Spectral.localSet K} (hx : Spectral.cliqueChartVec S T x ≠ 0)
    (hy : Spectral.cliqueChartVec S T y ≠ 0) (hxy : x ≠ y) :
    Spectral.projConfR K (some x.val) (some y.val) = 1 := by
  have hm := Finset.mem_filter.mp hT
  obtain ⟨ht0, ht1, ht2⟩ : T.1 ∈ S ∧ T.2.1 ∈ S ∧ T.2.2 ∈ S := by
    simpa only [Finset.mem_product] using hm.1
  obtain ⟨h01, h02, h12⟩ := hm.2
  have hspec := Spectral.tripleChart_spec h01 h02 h12
  set g := Spectral.tripleChart h01 h02 h12 with hg
  have hmem : ∀ z : Spectral.localSet K, Spectral.cliqueChartVec S T z ≠ 0 →
      Spectral.pgl2Act g⁻¹ (some z.val) ∈ S \ {T.1, T.2.1, T.2.2} := by
    intro z hz
    by_contra hn
    apply hz
    simp only [Spectral.cliqueChartVec, hT, ↓reduceDIte]
    exact ite_eq_right hn
  have hback : ∀ z : Spectral.localSet K,
      Spectral.pgl2Act g (Spectral.pgl2Act g⁻¹ (some z.val)) = some z.val := fun z => by
    simp [← Spectral.pgl2Act_mul, Spectral.pgl2Act_one]
  have hu := hmem x hx
  have hv := hmem y hy
  set u := Spectral.pgl2Act g⁻¹ (some x.val)
  set v := Spectral.pgl2Act g⁻¹ (some y.val)
  rcases Finset.mem_sdiff.mp hu with ⟨huS, hun⟩
  rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvn⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hun hvn
  have huv : u ≠ v := fun h => hxy (Subtype.ext (Option.some_injective _
    ((hback x).symm.trans ((congrArg (Spectral.pgl2Act g) h).trans (hback y)))))
  rw [← hback x, ← hback y, Spectral.projConfR_chart_switching hq hspec.1 hspec.2.1 hspec.2.2
    (hS _ ht0 _ ht1 h01) (hS _ ht0 _ ht2 h02) (hS _ ht1 _ ht2 h12) hun.1 hvn.1,
    hS _ ht0 _ huS (Ne.symm hun.1), hS _ ht0 _ hvS (Ne.symm hvn.1), hS _ huS _ hvS huv]
  norm_num

/-- On vectors whose supports are pairwise adjacent, every interpolated pair kernel `B_b`
has the same form as `B₀`. -/
theorem dotProduct_opBb_eq_opB0 (b : ℝ) {f g : Spectral.localSet K → ℝ}
    (hC : ∀ x y, f x ≠ 0 → g y ≠ 0 → x ≠ y →
      Spectral.projConfR K (some x.val) (some y.val) = 1) :
    f ⬝ᵥ Quartet.opBb K b *ᵥ g = f ⬝ᵥ Quartet.opB0 K *ᵥ g := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hf : f x = 0
  · simp [hf]
  by_cases hg : g y = 0
  · simp [hg]
  by_cases hxy : x = y
  · subst hxy
    simp [Quartet.opBb, Quartet.opB0, Quartet.opB1]
  · simp only [Quartet.opBb, Quartet.opB1, Matrix.add_apply, Matrix.smul_apply, of_apply,
      hC x y hf hg hxy, one_mul, smul_eq_mul]
    ring

/-- The all-ones matrix `J` on the chart. -/
def chartOnes : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ := of fun _ _ => 1

/-- The exact defect of `eq:bzero` on the chart: `I / 4 + B₀ - X² = (3 / 4q) I + (3 / 2q) J`. -/
theorem quarter_add_opB0_sub_localX_sq (hq : Fintype.card K % 4 = 1) :
    (1 / 4 : ℝ) • (1 : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ) + Quartet.opB0 K -
        Spectral.localX K * Spectral.localX K =
      (3 / (4 * (Fintype.card K : ℝ))) • 1 + (3 / (2 * (Fintype.card K : ℝ))) • chartOnes := by
  have h4 := Spectral.four_mul_card_localSet hq
  have h5 : 5 ≤ Fintype.card K := Basic.card_ge_five_of_card_mod_four hq
  have hN : (4 : ℝ) * ((Spectral.localSet K).card : ℝ) = (Fintype.card K : ℝ) - 5 := by
    have : 4 * (Spectral.localSet K).card + 5 = Fintype.card K := by omega
    have hc : ((4 * (Spectral.localSet K).card + 5 : ℕ) : ℝ) = (Fintype.card K : ℝ) := by
      exact_mod_cast this
    push_cast at hc
    linarith
  have hqpos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  rw [Quartet.localX_sq_eq_bzero hq]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, of_apply,
    chartOnes, smul_eq_mul]
  have hN' : ((Spectral.localSet K).card : ℝ) = ((Fintype.card K : ℝ) - 5) / 4 := by
    linarith
  rw [hN']
  split_ifs <;> field_simp <;> ring

theorem dotProduct_defect (f g : Spectral.localSet K → ℝ) (a c : ℝ) :
    f ⬝ᵥ (a • (1 : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ) + c • chartOnes) *ᵥ g =
      a * (f ⬝ᵥ g) + c * ((∑ x, f x) * ∑ y, g y) := by
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  congr 2
  simp only [dotProduct, mulVec, chartOnes, of_apply, one_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

end CliqueSupport

/-! ## Weighted Gram forms -/

section Gram

variable {ι : Type*} [Fintype ι]

theorem sum_weight_mul_nonneg {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosSemidef)
    (s : Fin 2 → ℝ) : 0 ≤ ∑ i, ∑ j, P i j * (s i * s j) := by
  have h := hP.dotProduct_mulVec_nonneg s
  simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum] at h
  refine le_of_le_of_eq h ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sum_weight_dotProduct_nonneg {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosSemidef)
    (v : Fin 2 → ι → ℝ) : 0 ≤ ∑ i, ∑ j, P i j * (v i ⬝ᵥ v j) := by
  have he : ∑ x : ι, ∑ i, ∑ j, P i j * (v i x * v j x) =
      ∑ i, ∑ j, P i j * (v i ⬝ᵥ v j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [dotProduct, Finset.mul_sum]
  rw [← he]
  exact Finset.sum_nonneg fun x _ => sum_weight_mul_nonneg hP fun i => v i x

end Gram

/-! ## The concrete two-copy chart operator `T_p` -/

section ChartOperator

open CliqueFrameArithmeticBridge

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

/-- `A_+ = z' I - B_{b'} - λ' X` on the chart `D = localSet K`, with the certified `z', λ'`. -/
def chartAplus (b : ℝ) : ChartMat K :=
  fiveCertZ • (1 : ChartMat K) - Quartet.opBb K b - fiveCertLam • Spectral.localX K

/-- `A_- = I + X²` on the chart. -/
def chartAminus : ChartMat K := 1 + Spectral.localX K * Spectral.localX K

/-- The resolvent part `G(V) = R - R Q(V)⁻¹ R` at each chart point, with the certified `R`
and `Q`, and the vertex clamped to the Hasse interval as in the finite row energies. -/
def chartG (x : Spectral.localSet K) : Matrix (Fin 4) (Fin 4) ℝ :=
  twoCopiesG fiveCertR (fiveCertQ (clamp2 (Quartet.vertexV K x)))⁻¹

/-- The right side `A_+ ⊗ P₀ + A_- ⊗ N₀` of `lem:copies` on `D × Fin 2`. -/
def chartRHS (b : ℝ) : Matrix (Spectral.localSet K × Fin 2) (Spectral.localSet K × Fin 2) ℝ :=
  twoCopyRHS (chartAplus K b) (chartAminus K) fiveCertP fiveCertN

/-- The left side `𝓕 G(V) 𝓕*` of `lem:copies` on `D × Fin 2`. -/
def chartLHS : Matrix (Spectral.localSet K × Fin 2) (Spectral.localSet K × Fin 2) ℝ :=
  twoCopyLHS (Spectral.localX K) (chartG K)

/-- The two-copy chart operator `T_p = A_+ ⊗ P₀ + A_- ⊗ N₀ - 𝓕 G(V) 𝓕*`. In the free-product
model its analogue is positive semidefinite by `lem:copies`. -/
def chartTp (b : ℝ) : Matrix (Spectral.localSet K × Fin 2) (Spectral.localSet K × Fin 2) ℝ :=
  chartRHS K b - chartLHS K

variable {K}

/-- The two columns `(v_T, D(V) v_T)` on the chart of an ordered anchor triple `T`. -/
def chartPair (d : ℝ → ℝ) (S : Finset (Option K)) (T : Option K × Option K × Option K) :
    Fin 2 → Spectral.localSet K → ℝ :=
  ![Spectral.cliqueChartVec S T, diagF K d *ᵥ Spectral.cliqueChartVec S T]

/-- The two-copy energy `∑ₓ ⟨u(x), (G(V) - H₀) u(x)⟩` of `eq:twocol` for one anchor triple,
`u = (v, D(V) v, X v, X D(V) v)`. -/
def chartRowEnergy (d : ℝ → ℝ) (S : Finset (Option K)) (T : Option K × Option K × Option K) :
    ℝ :=
  ∑ x, stackVec (Spectral.localX K) (chartPair d S T) x ⬝ᵥ (chartG K x - fiveCertH) *ᵥ
    stackVec (Spectral.localX K) (chartPair d S T) x

/-- The chart operator form `⟨v₂, T_p v₂⟩` for one anchor triple, `v₂ = (v_T, D(V) v_T)`. -/
def chartOperatorRow (d : ℝ → ℝ) (b : ℝ) (S : Finset (Option K))
    (T : Option K × Option K × Option K) : ℝ :=
  pairVec (chartPair d S T) ⬝ᵥ chartTp K b *ᵥ pairVec (chartPair d S T)

/-- The nonnegative defect of `eq:bzero` weighted by `P₀`. -/
def chartDefect (d : ℝ → ℝ) (S : Finset (Option K)) (T : Option K × Option K × Option K) : ℝ :=
  ∑ i, ∑ j, fiveCertP i j * (chartPair d S T i ⬝ᵥ
    ((3 / (4 * (Fintype.card K : ℝ))) • (1 : ChartMat K) +
      (3 / (2 * (Fintype.card K : ℝ))) • chartOnes) *ᵥ chartPair d S T j)

/-- The chart row energy is the sum of the certified row energies `fiveCertEnergy`. -/
theorem chartRowEnergy_eq_sum_fiveCertEnergy (d : ℝ → ℝ) (S : Finset (Option K))
    (T : Option K × Option K × Option K) :
    chartRowEnergy d S T = ∑ x, fiveCertEnergy (clamp2 (Quartet.vertexV K x))
      (stackVec (Spectral.localX K) (chartPair d S T) x) := rfl

theorem chartPair_ne_zero {d : ℝ → ℝ} {S : Finset (Option K)}
    {T : Option K × Option K × Option K} {i : Fin 2} {x : Spectral.localSet K}
    (h : chartPair d S T i x ≠ 0) : Spectral.cliqueChartVec S T x ≠ 0 := by
  fin_cases i
  · simpa [chartPair] using h
  · intro h0
    apply h
    simp [chartPair, diagF, mulVec_diagonal, h0]

theorem chartDefect_nonneg (d : ℝ → ℝ) (S : Finset (Option K))
    (T : Option K × Option K × Option K) : 0 ≤ chartDefect d S T := by
  have hP := fiveCert_weights_posDef.1.posSemidef
  have he : chartDefect d S T =
      3 / (4 * (Fintype.card K : ℝ)) * ∑ i, ∑ j, fiveCertP i j *
          (chartPair d S T i ⬝ᵥ chartPair d S T j) +
        3 / (2 * (Fintype.card K : ℝ)) * ∑ i, ∑ j, fiveCertP i j *
          ((∑ x, chartPair d S T i x) * ∑ x, chartPair d S T j x) := by
    simp only [chartDefect, dotProduct_defect]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he]
  exact add_nonneg (mul_nonneg (by positivity) (sum_weight_dotProduct_nonneg hP _))
    (mul_nonneg (by positivity) (sum_weight_mul_nonneg hP _))

/-- `eq:twocol`, left side, on the chart: `⟨v₂, 𝓕 G(V) 𝓕* v₂⟩ = ∑ₓ ⟨u(x), G(V(x)) u(x)⟩`
identically, with `u = (v, D(V) v, X v, X D(V) v)`. -/
theorem chartLHS_form (hq : Fintype.card K % 4 = 1) (d : ℝ → ℝ) (S : Finset (Option K))
    (T : Option K × Option K × Option K) :
    pairVec (chartPair d S T) ⬝ᵥ chartLHS K *ᵥ pairVec (chartPair d S T) =
      ∑ x, stackVec (Spectral.localX K) (chartPair d S T) x ⬝ᵥ chartG K x *ᵥ
        stackVec (Spectral.localX K) (chartPair d S T) x :=
  pairVec_twoCopyLHS _ (Spectral.localX_isSymm hq) _ _

/-- The `P₀`-weighted form of `I / 4 + B_b - X²` on the two columns is the `eq:bzero` defect:
`B_b = B₀` on the clique support, and `I / 4 + B₀ - X² = (3 / 4q) I + (3 / 2q) J`. -/
theorem sum_quarter_add_opBb_sub_sq (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1)
    {T : Option K × Option K × Option K} (hT : T ∈ Spectral.orderedTriples S)
    (d : ℝ → ℝ) (b : ℝ) :
    ∑ i, ∑ j, fiveCertP i j * (chartPair d S T i ⬝ᵥ ((1 / 4 : ℝ) • 1 +
      Quartet.opBb K b - Spectral.localX K * Spectral.localX K) *ᵥ chartPair d S T j) =
      chartDefect d S T := by
  have hpair : ∀ i j, chartPair d S T i ⬝ᵥ Quartet.opBb K b *ᵥ chartPair d S T j =
      chartPair d S T i ⬝ᵥ Quartet.opB0 K *ᵥ chartPair d S T j :=
    fun i j => dotProduct_opBb_eq_opB0 b fun x y hx hy hxy =>
      projConfR_eq_one_of_cliqueChartVec hq hS hT (chartPair_ne_zero hx)
        (chartPair_ne_zero hy) hxy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← quarter_add_opB0_sub_localX_sq hq]
  simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, hpair]

/-- `eq:twocol`, right side, on the chart: `⟨v₂, (A_+ ⊗ P₀ + A_- ⊗ N₀) v₂⟩` is the tree
energy `∑ₓ ⟨u(x), H₀ u(x)⟩` minus the nonnegative `eq:bzero` defect, exactly. -/
theorem chartRHS_form (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1)
    {T : Option K × Option K × Option K} (hT : T ∈ Spectral.orderedTriples S)
    (d : ℝ → ℝ) (b : ℝ) :
    pairVec (chartPair d S T) ⬝ᵥ chartRHS K b *ᵥ pairVec (chartPair d S T) =
      ∑ x, stackVec (Spectral.localX K) (chartPair d S T) x ⬝ᵥ fiveCertH *ᵥ
        stackVec (Spectral.localX K) (chartPair d S T) x - chartDefect d S T := by
  rw [chartRHS, pairVec_twoCopyRHS,
    show fiveCertH = twoCopiesH fiveCertZ fiveCertLam fiveCertP fiveCertN from rfl,
    treeForm_stackVec (Spectral.localX K) (Quartet.opBb K b) (Spectral.localX_isSymm hq),
    sum_quarter_add_opBb_sub_sq hq hS hT d b]
  simp only [chartAplus, chartAminus]
  ring

/-- `eq:twocol` on the finite chart, exactly: for every anchor triple of a projective clique,
the two-copy energy of `u = (v, D(V) v, X v, X D(V) v)` equals `-⟨v₂, T_p v₂⟩` minus the
nonnegative `eq:bzero` defect. -/
theorem chartRowEnergy_eq (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1)
    {T : Option K × Option K × Option K} (hT : T ∈ Spectral.orderedTriples S)
    (d : ℝ → ℝ) (b : ℝ) :
    chartRowEnergy d S T = -chartOperatorRow d b S T - chartDefect d S T := by
  have hsplit : chartRowEnergy d S T =
      ∑ s, stackVec (Spectral.localX K) (chartPair d S T) s ⬝ᵥ chartG K s *ᵥ
        stackVec (Spectral.localX K) (chartPair d S T) s -
      ∑ s, stackVec (Spectral.localX K) (chartPair d S T) s ⬝ᵥ fiveCertH *ᵥ
        stackVec (Spectral.localX K) (chartPair d S T) s := by
    simp only [chartRowEnergy, sub_mulVec, dotProduct_sub, Finset.sum_sub_distrib]
  have hR := chartRHS_form hq hS hT d b
  have hL := chartLHS_form hq d S T
  rw [hsplit, chartOperatorRow, chartTp, sub_mulVec, dotProduct_sub]
  linarith

/-- The one-sided form of `eq:twocol` on the chart, with no error term. -/
theorem chartRowEnergy_le (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1)
    {T : Option K × Option K × Option K} (hT : T ∈ Spectral.orderedTriples S)
    (d : ℝ → ℝ) (b : ℝ) :
    chartRowEnergy d S T ≤ -chartOperatorRow d b S T := by
  rw [chartRowEnergy_eq hq hS hT d b]
  linarith [chartDefect_nonneg d S T]

/-- The chart two-copy energy `E_T ⟨u_T, (G(V) - H₀) u_T⟩`, averaged over ordered anchor
triples of `S`. -/
def chartTwoCopyEnergy (d : ℝ → ℝ) (S : Finset (Option K)) : ℝ :=
  𝔼 T ∈ Spectral.orderedTriples S, chartRowEnergy d S T

/-- The chart operator form `E_T ⟨v₂, T_p v₂⟩`, averaged over ordered anchor triples of `S`. -/
def chartOperatorForm (d : ℝ → ℝ) (b : ℝ) (S : Finset (Option K)) : ℝ :=
  𝔼 T ∈ Spectral.orderedTriples S, chartOperatorRow d b S T

/-- Averaged chart form of `eq:twocol`: `E_T ⟨u, (G(V) - H₀) u⟩ ≤ -E_T ⟨v₂, T_p v₂⟩`. -/
theorem chartTwoCopyEnergy_le (hq : Fintype.card K % 4 = 1) {S : Finset (Option K)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Spectral.projConfR K x y = 1) (d : ℝ → ℝ) (b : ℝ) :
    chartTwoCopyEnergy d S ≤ -chartOperatorForm d b S := by
  rw [chartOperatorForm, ← Finset.expect_neg_distrib]
  exact Finset.expect_le_expect fun T hT => chartRowEnergy_le hq hS hT d b

end ChartOperator

/-! ## The clique frame as the average over anchor triples -/

section FrameTrace

variable {ι : Type*} [Fintype ι]

/-- Cauchy–Schwarz for the normalized trace of two symmetric matrices. -/
theorem normTrace_mul_sq_le {F E : Matrix ι ι ℝ} (hF : F.IsSymm) (hE : E.IsSymm) :
    normTrace (F * E) ^ 2 ≤ normTrace (F * F) * normTrace (E * E) := by
  have hFs : ∀ x y, F y x = F x y := fun x y => by rw [← transpose_apply F x y, hF.eq]
  have hEs : ∀ x y, E y x = E x y := fun x y => by rw [← transpose_apply E x y, hE.eq]
  have htr : ∀ A B : Matrix ι ι ℝ, (∀ x y, B y x = B x y) →
      (A * B).trace = ∑ q : ι × ι, A q.1 q.2 * B q.1 q.2 := fun A B hB => by
    simp only [trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, hB]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q : ι × ι => F q.1 q.2)
    (fun q => E q.1 q.2)
  simp only [normTrace, htr F E hEs, htr F F hFs, htr E E hEs, div_pow, ← sq]
  rw [div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (by positivity)

theorem normTrace_mul_self_nonneg {E : Matrix ι ι ℝ} (hE : E.IsSymm) :
    0 ≤ normTrace (E * E) := by
  have hEs : ∀ x y, E y x = E x y := fun x y => by rw [← transpose_apply E x y, hE.eq]
  simp only [normTrace, trace, Matrix.diag, Matrix.mul_apply, hEs]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_self_nonneg _) (by positivity)

theorem normTrace_add (A B : Matrix ι ι ℝ) :
    normTrace (A + B) = normTrace A + normTrace B := by
  simp only [normTrace, trace_add, add_div]

end FrameTrace

section FrameExpansion

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- `τ(F A) = E_T ⟨v_T, A v_T⟩` for the normalized clique frame `F` of `lem:frame`. -/
theorem normTrace_cliqueFrame_mul (S : Finset (Option K))
    (A : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ) :
    normTrace (Spectral.cliqueFrame S * A) =
      𝔼 T ∈ Spectral.orderedTriples S,
        Spectral.cliqueChartVec S T ⬝ᵥ A *ᵥ Spectral.cliqueChartVec S T := by
  rw [Finset.expect_eq_sum_div_card, normTrace, Fintype.card_coe]
  by_cases hN : (Spectral.localSet K).card = 0
  · have he : IsEmpty (Spectral.localSet K) := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_coe]
      exact hN
    simp [hN, dotProduct]
  have hNR : ((Spectral.localSet K).card : ℝ) ≠ 0 := by exact_mod_cast hN
  simp only [trace, Matrix.diag, Matrix.mul_apply, Spectral.cliqueFrame, dotProduct, mulVec,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun c _ => ?_
  field_simp

end FrameExpansion

/-! ## The compressed chart operator and its frame trace -/

section Compressed

open CliqueFrameArithmeticBridge

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The lift `𝓓 v = (v, D(V) v)` from the chart `D` to `D × Fin 2`. -/
def chartLift (d : ℝ → ℝ) : Matrix (Spectral.localSet K × Fin 2) (Spectral.localSet K) ℝ :=
  of fun p y => if p.1 = y then ![1, d (Quartet.vertexV K p.1)] p.2 else 0

theorem chartLift_mulVec (d : ℝ → ℝ) (S : Finset (Option K))
    (T : Option K × Option K × Option K) :
    chartLift d *ᵥ Spectral.cliqueChartVec S T = pairVec (chartPair d S T) := by
  ext ⟨x, i⟩
  fin_cases i
  · simp [chartLift, mulVec, dotProduct, pairVec, chartPair]
  · simp only [pairVec]
    change _ = (diagF K d *ᵥ Spectral.cliqueChartVec S T) x
    rw [diagF, mulVec_diagonal]
    simp [chartLift, mulVec, dotProduct]

/-- The compressed two-copy operator `𝓓* T_p 𝓓` on the chart. -/
def chartCompressed (d : ℝ → ℝ) (b : ℝ) : ChartMat K :=
  (chartLift d)ᵀ * chartTp K b * chartLift d

theorem chartOperatorRow_eq (d : ℝ → ℝ) (b : ℝ) (S : Finset (Option K))
    (T : Option K × Option K × Option K) :
    chartOperatorRow d b S T =
      Spectral.cliqueChartVec S T ⬝ᵥ chartCompressed d b *ᵥ Spectral.cliqueChartVec S T := by
  rw [chartOperatorRow, ← chartLift_mulVec, chartCompressed, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec (Spectral.cliqueChartVec S T) (chartLift d)ᵀ, vecMul_transpose]

/-- The averaged operator form is the frame trace `τ(F 𝓓* T_p 𝓓)` of `lem:frame`. -/
theorem chartOperatorForm_eq_normTrace (d : ℝ → ℝ) (b : ℝ) (S : Finset (Option K)) :
    chartOperatorForm d b S = normTrace (Spectral.cliqueFrame S * chartCompressed d b) := by
  rw [normTrace_cliqueFrame_mul, chartOperatorForm]
  exact Finset.expect_congr rfl fun T _ => chartOperatorRow_eq d b S T

/-- Spectral-tail bound. If a symmetric `E` makes `𝓓* T_p 𝓓 + E` positive semidefinite, then
`E_T ⟨v₂, T_p v₂⟩ ≥ -√(τ(F²) τ(E²))`. -/
theorem neg_sqrt_le_chartOperatorForm {d : ℝ → ℝ} {b : ℝ} (S : Finset (Option K))
    {E : ChartMat K} (hE : E.IsSymm) (hpos : (chartCompressed d b + E).PosSemidef) :
    -Real.sqrt (normTrace (Spectral.cliqueFrame S * Spectral.cliqueFrame S) *
      normTrace (E * E)) ≤ chartOperatorForm d b S := by
  have hsum : 0 ≤ normTrace (Spectral.cliqueFrame S * (chartCompressed d b + E)) := by
    rw [normTrace_cliqueFrame_mul]
    exact Finset.expect_nonneg fun T _ => by
      simpa only [star_trivial] using hpos.dotProduct_mulVec_nonneg (Spectral.cliqueChartVec S T)
  rw [Matrix.mul_add, normTrace_add, ← chartOperatorForm_eq_normTrace] at hsum
  have hcs := Real.abs_le_sqrt
    (normTrace_mul_sq_le (Spectral.cliqueFrame_isSymm S) hE)
  have := le_abs_self (normTrace (Spectral.cliqueFrame S * E))
  linarith

end Compressed

/-! ## Row 12 from the two-copy chart operator -/

section RowTwelve

/-- Hasse bound on the square of the quartet statistic at a distinct ordered quadruple. -/
theorem quartetV_sq_le_four {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {S : Finset (Option (ZMod p))} {t : Option (ZMod p) × Option (ZMod p) ×
      Option (ZMod p) × Option (ZMod p)} (ht : t ∈ Quartet.orderedQuadruples S) :
    Quartet.quartetV (ZMod p) t.1 t.2.1 t.2.2.1 t.2.2.2 ^ 2 ≤ 4 := by
  obtain ⟨-, h12, h13, h14, h23, h24, h34⟩ := Finset.mem_filter.mp ht
  have h := abs_quartetV_le_two_of_distinct hp4 h12 h13 h23 h14 h24 h34
  have h0 := abs_nonneg (Quartet.quartetV (ZMod p) t.1 t.2.1 t.2.2.1 t.2.2.2)
  nlinarith [sq_abs (Quartet.quartetV (ZMod p) t.1 t.2.1 t.2.2.1 t.2.2.2)]

/-- `quartetMeanSq S ≤ 4` over every prime field `p ≡ 1 (mod 4)`, by Hasse. -/
theorem quartetMeanSq_le_four {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (S : Finset (Option (ZMod p))) : Higher.quartetMeanSq S ≤ 4 := by
  unfold Higher.quartetMeanSq
  by_cases hS : (Quartet.orderedQuadruples S).Nonempty
  · calc _ ≤ 𝔼 _t ∈ Quartet.orderedQuadruples S, (4 : ℝ) :=
          Finset.expect_le_expect fun t ht => quartetV_sq_le_four hp4 ht
      _ = 4 := Finset.expect_const hS 4
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.expect_empty]
    norm_num

/-- The quartet hypothesis of the Row 12 bridge holds along every prime clique sequence. -/
theorem tendsto_quartetExcess (seq : PrimeCliqueSeq) :
    Tendsto (fun k =>
      have : Fact (seq.p k).Prime := seq.prime k
      max (Higher.quartetMeanSq (seq.S k) - 4) 0) atTop (𝓝 0) := by
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  have h : ∀ k, max (Higher.quartetMeanSq (seq.S k) - 4) 0 = 0 := fun k =>
    max_eq_right (by linarith [quartetMeanSq_le_four (seq.mod_four k) (seq.S k)])
  simp only [h]
  exact tendsto_const_nhds

/-- `max (a k) 0 → 0` says exactly that `a` has nonpositive limit superior. -/
theorem tendsto_max_zero_iff {a : ℕ → ℝ} :
    Tendsto (fun k => max (a k) 0) atTop (𝓝 0) ↔ ∀ ε > 0, ∀ᶠ k in atTop, a k ≤ ε := by
  constructor
  · intro h ε hε
    filter_upwards [h.eventually (gt_mem_nhds hε)] with k hk
    exact (le_max_left _ _).trans hk.le
  · intro h
    refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun k =>
      lt_of_lt_of_le hb (le_max_right _ _), fun b hb => ?_⟩
    filter_upwards [h (b / 2) (by linarith)] with k hk
    exact max_lt (by linarith) hb

/-- Row 12 (`5 / 8`) from the two-copy chart operator. Along every prime clique sequence at
ratio `5 / 8` it suffices that

* (`hcomp`) the finite independent-mark energy `finiteInteriorEnergy + finiteExteriorEnergy`
 exceeds the chart energy `E_T ⟨u_T, (G(V) - H₀) u_T⟩` by at most `o(1)`, and
* (`hop`) `liminf E_T ⟨v₂, T_p v₂⟩ ≥ 0` for `T_p = A_+ ⊗ P₀ + A_- ⊗ N₀ - 𝓕 G(V) 𝓕*`.

The chart step `E_T ⟨u, (G(V) - H₀) u⟩ ≤ -E_T ⟨v₂, T_p v₂⟩` is proved exactly
(`chartTwoCopyEnergy_le`) and the quartet hypothesis is discharged by Hasse. -/
theorem paleyCliqueConst_lt_fiveEighths_of_twoCopy_operator_lower (d : ℝ → ℝ) (b : ℝ)
    (h : ∀ seq : PrimeCliqueSeq,
      StrictMono seq.p →
      Tendsto seq.p atTop atTop →
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 (5 / 8)) →
      (∀ ε > 0, ∀ᶠ k in atTop,
        have : Fact (seq.p k).Prime := seq.prime k
        finiteInteriorEnergy (seq.S k) + finiteExteriorEnergy (seq.S k) ≤
          chartTwoCopyEnergy d (seq.S k) + ε) ∧
      (∀ ε > 0, ∀ᶠ k in atTop,
        have : Fact (seq.p k).Prime := seq.prime k
        chartOperatorForm d b (seq.S k) ≥ -ε)) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  refine paleyCliqueConst_lt_fiveEighths_of_quartet_and_energy
    fun seq hmono hp_top hratio => ⟨tendsto_quartetExcess seq, ?_⟩
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  obtain ⟨hcomp, hop⟩ := h seq hmono hp_top hratio
  refine tendsto_max_zero_iff.2 fun ε hε => ?_
  filter_upwards [hcomp (ε / 2) (by positivity), hop (ε / 2) (by positivity)] with k hk1 hk2
  have hq : Fintype.card (ZMod (seq.p k)) % 4 = 1 := by
    rw [ZMod.card]
    exact seq.mod_four k
  have hle := chartTwoCopyEnergy_le hq (seq.clique k) d b
  simp only at hk1 hk2 ⊢
  linarith

/-- Row 12 (`5 / 8`) from a spectral-tail majorant of the compressed chart operator. Along
every prime clique sequence at ratio `5 / 8` it suffices that

* (`hcomp`) the finite independent-mark energy exceeds the chart energy by at most `o(1)`, and
* (`htail`) for every `ε > 0`, eventually some symmetric `E` with `𝓓* T_p 𝓓 + E ⪰ 0` has
 `log p · τ(E²) ≤ ε`.

The frame bound `τ(F²) ≤ C log p` of `lem:frame` (`tau_cliqueFrame_sq_le_unconditional`) and
Cauchy–Schwarz then give `liminf E_T ⟨v₂, T_p v₂⟩ ≥ 0`. -/
theorem paleyCliqueConst_lt_fiveEighths_of_twoCopy_moments (d : ℝ → ℝ) (b : ℝ)
    (h : ∀ seq : PrimeCliqueSeq,
      StrictMono seq.p →
      Tendsto seq.p atTop atTop →
      Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 (5 / 8)) →
      (∀ ε > 0, ∀ᶠ k in atTop,
        have : Fact (seq.p k).Prime := seq.prime k
        finiteInteriorEnergy (seq.S k) + finiteExteriorEnergy (seq.S k) ≤
          chartTwoCopyEnergy d (seq.S k) + ε) ∧
      (∀ ε > 0, ∀ᶠ k in atTop,
        have : Fact (seq.p k).Prime := seq.prime k
        ∃ E : CliqueFrameArithmeticBridge.ChartMat (ZMod (seq.p k)), E.IsSymm ∧
          (chartCompressed d b + E).PosSemidef ∧
          Real.log (seq.p k : ℝ) * normTrace (E * E) ≤ ε)) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) := by
  obtain ⟨C, hC, hF⟩ :=
    CliqueFrameSecondMoment.tau_cliqueFrame_sq_le_unconditional (1 / 2) (by norm_num)
  refine paleyCliqueConst_lt_fiveEighths_of_twoCopy_operator_lower d b
    fun seq hmono hp_top hratio => ⟨(h seq hmono hp_top hratio).1, fun ε hε => ?_⟩
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  have htail := (h seq hmono hp_top hratio).2 (ε ^ 2 / C) (by positivity)
  have hsix : ∀ᶠ k in atTop, 6 ≤ (seq.S k).card :=
    seq.card_tendsto.eventually (eventually_ge_atTop 6)
  have hhalf : ∀ᶠ k in atTop, (1 / 2 : ℝ) < ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ) :=
    hratio.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [htail, hsix, hhalf] with k hk hk6 hkh
  obtain ⟨E, hEs, hEpos, hElog⟩ := hk
  simp only at hEpos hElog ⊢
  have hsqrt : 0 < Real.sqrt (seq.p k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (seq.prime k).out.pos)
  have hcard : (1 / 2 : ℝ) * Real.sqrt (seq.p k : ℝ) ≤ (seq.S k).card := by
    rw [lt_div_iff₀ hsqrt] at hkh
    exact hkh.le
  have hFk := hF (seq.p k) (seq.mod_four k) (seq.S k) (seq.clique k) hk6 hcard
  rw [sq] at hFk
  have hlow := neg_sqrt_le_chartOperatorForm (d := d) (b := b) (seq.S k) hEs hEpos
  have hE0 := normTrace_mul_self_nonneg hEs
  have hbound : normTrace (Spectral.cliqueFrame (seq.S k) * Spectral.cliqueFrame (seq.S k)) *
      normTrace (E * E) ≤ ε ^ 2 := by
    calc _ ≤ C * Real.log (seq.p k : ℝ) * normTrace (E * E) :=
          mul_le_mul_of_nonneg_right hFk hE0
      _ = C * (Real.log (seq.p k : ℝ) * normTrace (E * E)) := by ring
      _ ≤ C * (ε ^ 2 / C) := mul_le_mul_of_nonneg_left hElog hC.le
      _ = ε ^ 2 := by field_simp
  have hroot : Real.sqrt (normTrace (Spectral.cliqueFrame (seq.S k) *
      Spectral.cliqueFrame (seq.S k)) * normTrace (E * E)) ≤ ε := by
    rw [Real.sqrt_le_left hε.le]
    exact hbound
  linarith

end RowTwelve

end Paley.FreeProb.Row12TwoCopyOperatorBridge

end
