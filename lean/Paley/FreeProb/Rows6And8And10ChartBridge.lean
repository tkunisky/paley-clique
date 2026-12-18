/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.CliqueFrameArithmeticBridge
public import Paley.Tree.VertexFiberCert
import Mathlib.Tactic

/-!
# Finite-field chart bridges for Rows 6, 8 and 10

This module reduces the three intermediate Table 1 rows `0.68030` (Row 6, `thm:linear`),
`0.66195` (Row 8, `thm:refined`) and `0.64180` (Row 10, `thm:semi`) to moment bounds on the
finite chart `D = localSet (ZMod p)`. Every arithmetic and finite-field ingredient that is
already proved is discharged here: the Mellin bound (`MellinUniformBound` and
`NontrivialMellinBound`, through `QuartetUnconditionalMellin`), the Hasse bound
`LegendreHasseBound`, the operator-norm bound `ForcingNormBound`, the mixed-form decay
`MixedFormVanishes` of `lem:mixed`, and the lower spectral bound of the sign operator.

* Section 1 (`SignChart`): `SignChartMoments b lam gam eta M e` is the shifted moment bound
 `τ_p((M + signOp)^k) ≤ (M + e)^k + C^k / √p` at `k = ⌈K log log p⌉` of `prop:transfer`.
 With `M = signRadius` (the prime-independent radius from the Hasse and Mellin bounds) the
 lower spectral bound is unconditional (`signOp_lower_unconditional`), and
 `paleyCliqueConst_lt_of_signChartMoments_enlarged` concludes `c_* < c` from the moment
 bounds at every enlargement `z + δ` of an edge `z` below the forcing value at `c`.
* Section 2 (`ChartRealization`): every sign operator is realized as a self-adjoint operator
 on `LocalH p` with a prime-independent norm bound, and its normalized shifted trace powers
 are those of the realization (`tau_shift_pow_eq`). The bilinear realization
 `a ↦ P (B_b + λ X) P`, `b ↦ P (κ η X + κ γ / 2) P`, `B = V` with `κ = Degree8.scale`
 reproduces `signOp b lam gam eta` exactly (`bilin_hsign`), for all parameters; this is
 `CliqueFrameArithmeticBridge.row7_hsign` with arbitrary coefficients.
* Section 3 (`BocaStage`): `paleyCliqueConst_lt_of_bilin_boca_stage` is the analogue of
 `CliqueBocaFrameBridge.row7_bound_of_boca_dilated_moments_of_lt_forcing` for arbitrary
 parameters, with `hsign`, `hB_sa`, `hB_norm`, `hπb`, `hlow` and the Mellin hypothesis
 discharged. Only the stage-`m` dilated moments `BilinStageBounds` (`eq:dilationmoment`)
 remain.
* Section 4: Row 6 (`paleyCliqueConst_lt_68030_of_chart_moments`).
* Section 5: Row 10 from the chart moments (`paleyCliqueConst_lt_64180_of_chart_moments`), from
 the moments of the bilinear chart realization
 (`paleyCliqueConst_lt_64180_of_bilinear_chart_moments`), and from the semicircle model
 certificate of `Tree.Degree8.edge_le` together with moments at the model edge
 (`paleyCliqueConst_lt_64180_of_semicircle_model`).
* Section 6: Row 8 from the chart moments (`paleyCliqueConst_lt_66195_of_chart_moments`) and
 from the Boca-dilated stage moments of the concrete chart realization
 (`paleyCliqueConst_lt_66195_of_dilated_moments`).

## What the hypotheses say, and what they do not

The remaining hypotheses are the content of `lem:chart`, `thm:mellin`, `thm:open` and
`lem:lift`: moment comparison of the finite chart with the free model, and the model edge.
For each row the hypothesis is the one the paper's proof supplies, and none is known to fail.

* Rows 6 and 10 compare `signOp` itself with the free model (for Row 10, with the vertex
 potential `V` a free standard semicircle, `thm:open`). The hypothesis asks for moment
 bounds only at every enlargement `z + δ` of the certified edge, so it is weaker than the
 bound at the edge itself.
* Row 8 is a dilation row: the paper compares `signOp` with `A + ZD + DZ` for `Z` of the
 outer-root law `ν` (`lem:lift`), only after replacing `V` by `V' = Σ s_i p_i(V)`, so the
 arithmetic moments hold at `z + δ` and not at `z`. `Row8ChartMomentHypothesis` is stated
 with this enlargement, and `Row8ChartStageBounds` is stated on the Boca stage of
 `CliqueDilationBridge`, which is the dilation itself. The stage coordinate is `Z / 1.497`,
 and the rescaling `κ = 1.4862` of `thm:refined` is absorbed into the second letter, so the
 stage operator is exactly `A + Z D₁ + D₁ Z` with `D₁ = (γ/κ)/2 + (η/κ) X` compressed by `P`.
* Row 10 is not routed through the Boca stage: that stage dilates `V` to the cubic law `ν`,
 whose variance exceeds one, while the Row 10 certificate is for the unscaled semicircle,
 so the stage hypothesis at the Row 10 parameters would ask for more than the paper claims.

None of these rows uses the clique frame `F` of `lem:frame` or the state of `thm:faces`:
`prop:transfer` is a statement about the whole sign space. So `CliqueFrameMatching`,
`tau_cliqueFrame_sq_le_unconditional` and the obstruction to undilated cubic matching in
`CliqueFrameSecondMoment` do not enter, and the Row 8 bridge does not touch them.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Rows6And8And10ChartBridge

open Filter Topology
open scoped Matrix
open Paley.FreeProb.CliqueBocaFrameBridge Paley.FreeProb.CliqueDilationBridge
  Paley.FreeProb.CliqueFrameArithmeticBridge

/-! ## Section 1: shifted sign-chart moments -/

section SignChart

/-- The shifted sign-chart moment bound of `prop:transfer` at shift `M` and edge `e`: for some
`C > 0` and every `K > 0`, the normalized trace of `(M + signOp)^k` at `k = ⌈K log log p⌉`
exceeds `(M + e)^k` by at most `C^k / √p` for all large primes `p ≡ 1 (mod 4)`. -/
def SignChartMoments (b lam gam eta M e : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 < K → ∃ N : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
      let k := ⌈K * Real.log (Real.log p)⌉₊
      ((M • 1 + Quartet.signOp b lam gam eta p) ^ k).trace /
          (Spectral.localSet (ZMod p)).card ≤
        (M + e) ^ k + C ^ k / Real.sqrt p

/-- The prime-independent radius of `signOp b lam gam eta`, from the Hasse and Mellin bounds. -/
abbrev signRadius (b lam gam eta : ℝ) : ℝ := QuartetFreeMoments.signOpRadius b lam gam eta

theorem signRadius_nonneg (b lam gam eta : ℝ) : 0 ≤ signRadius b lam gam eta :=
  QuartetFreeMoments.signOpRadius_nonneg b lam gam eta

/-- The lower spectral bound `-signRadius ≤ λ_i(signOp)`, unconditionally. -/
theorem signOp_lower_unconditional (b lam gam eta : ℝ) (p : ℕ) [Fact p.Prime]
    (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)) :
    -signRadius b lam gam eta ≤
      (Quartet.signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta)
        hp4).eigenvalues i :=
  (abs_le.mp
    (QuartetUnconditionalMellin.abs_eigenvalue_signOp_le_unconditional b lam gam eta p hp4
      i)).1

/-- A moment bound at an edge `e` gives one at every larger edge. -/
theorem SignChartMoments.mono {b lam gam eta M e e' : ℝ} (hMe : 0 ≤ M + e) (hee : e ≤ e')
    (h : SignChartMoments b lam gam eta M e) : SignChartMoments b lam gam eta M e' := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun K hK => ?_⟩
  obtain ⟨N, hN⟩ := h K hK
  refine ⟨N, fun p _ hNp hp4 => ?_⟩
  have h1 := hN p hNp hp4
  dsimp only at h1 ⊢
  exact h1.trans (add_le_add_left (pow_le_pow_left₀ hMe (by linarith) _) _)

/-- `prop:transfer`: shifted moments give the doubly logarithmic edge `SignSpaceEdgeAt`. -/
theorem signSpaceEdgeAt_of_signChartMoments {b lam gam eta M e : ℝ} (hMe : 0 < M + e)
    (hlow : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)),
      -M ≤ (Quartet.signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta)
        hp4).eigenvalues i)
    (h : SignChartMoments b lam gam eta M e) : Quartet.SignSpaceEdgeAt b lam gam eta e := by
  obtain ⟨C, hC, h⟩ := h
  exact Quartet.signSpaceEdgeAt_of_shifted_upper_bound hMe hC hlow h

/-- `c_* < c` from shifted sign-chart moments at an edge below the forcing value at `c`, for
any lower spectral bound `M`. `ForcingNormBound` and `MixedFormVanishes` are discharged
unconditionally. -/
theorem paleyCliqueConst_lt_of_signChartMoments_of_lower {b lam gam eta M e c : ℝ}
    (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (heta : 0 ≤ eta) (hc : 0 < c)
    (he : e < (3 / 4 + 2 * eta) * c ^ 2 + (lam + gam) * c) (hMe : 0 < M + e)
    (hlow : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)),
      -M ≤ (Quartet.signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta)
        hp4).eigenvalues i)
    (h : SignChartMoments b lam gam eta M e) :
    paleyCliqueConst < ((c : ℝ) : EReal) :=
  Quartet.paleyCliqueConst_lt_of_forcing_threshold hlam hgam heta hc he
    (QuartetUnconditionalMellin.forcingNormBound_unconditional b lam gam eta)
    (QuartetUnconditionalMellin.mixedFormVanishes_unconditional (by positivity))
    (signSpaceEdgeAt_of_signChartMoments hMe hlow h)

/-- `c_* < c` from shifted sign-chart moments with the unconditional shift `signRadius`. -/
theorem paleyCliqueConst_lt_of_signChartMoments {b lam gam eta e c : ℝ}
    (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (heta : 0 ≤ eta) (hc : 0 < c)
    (he : e < (3 / 4 + 2 * eta) * c ^ 2 + (lam + gam) * c)
    (hMe : 0 < signRadius b lam gam eta + e)
    (h : SignChartMoments b lam gam eta (signRadius b lam gam eta) e) :
    paleyCliqueConst < ((c : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_signChartMoments_of_lower hlam hgam heta hc he hMe
    (signOp_lower_unconditional b lam gam eta) h

/-- `c_* < c` from shifted sign-chart moments at every enlargement `z + δ` of an edge
`0 ≤ z` below the forcing value at `c`, with the unconditional shift `signRadius`. -/
theorem paleyCliqueConst_lt_of_signChartMoments_enlarged {b lam gam eta z c : ℝ}
    (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (heta : 0 ≤ eta) (hc : 0 < c) (hz : 0 ≤ z)
    (hzc : z < (3 / 4 + 2 * eta) * c ^ 2 + (lam + gam) * c)
    (h : ∀ δ : ℝ, 0 < δ → SignChartMoments b lam gam eta (signRadius b lam gam eta) (z + δ)) :
    paleyCliqueConst < ((c : ℝ) : EReal) := by
  set Δ : ℝ := (3 / 4 + 2 * eta) * c ^ 2 + (lam + gam) * c - z with hΔdef
  have hΔ : 0 < Δ := by rw [hΔdef]; linarith
  have hR := signRadius_nonneg b lam gam eta
  exact paleyCliqueConst_lt_of_signChartMoments hlam hgam heta hc (by linarith)
    (by linarith) (h (Δ / 2) (by positivity))

end SignChart

/-! ## Section 2: concrete chart realizations -/

section ChartRealization

variable (p : ℕ) [Fact p.Prime]

/-- The sign operator as a chart operator on `LocalH p`. -/
def signChartOp (b lam gam eta : ℝ) : LocalH p →L[ℝ] LocalH p :=
  chartCLM p (Quartet.signOp b lam gam eta p)

variable {p}

theorem signOp_isSymm (hp4 : p % 4 = 1) (b lam gam eta : ℝ) :
    (Quartet.signOp b lam gam eta p).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (Quartet.signOp_isHermitian hp4)

theorem signChartOp_isSelfAdjoint (hp4 : p % 4 = 1) (b lam gam eta : ℝ) :
    IsSelfAdjoint (signChartOp p b lam gam eta) :=
  isSelfAdjoint_chartCLM (signOp_isSymm hp4 b lam gam eta)

/-- The chart realization of `signOp` has norm at most `signRadius`, uniformly in `p`. -/
theorem norm_signChartOp_le (hp4 : p % 4 = 1) (b lam gam eta : ℝ) :
    ‖signChartOp p b lam gam eta‖ ≤ signRadius b lam gam eta :=
  norm_chartCLM_le
    (QuartetUnconditionalMellin.matOpNormLe_signOp_unconditional b lam gam eta p hp4)

theorem coords_signChartOp (b lam gam eta : ℝ) :
    coords (Spectral.localSet (ZMod p)).card (signChartOp p b lam gam eta) =
      reindexLocal p (Quartet.signOp b lam gam eta p) :=
  coords_chartCLM p _

/-- Normalized traces are invariant under the reindexing of the chart. -/
theorem tau_reindexLocal (A : ChartMat (ZMod p)) :
    Tree.Frame.τ (reindexLocal p A) =
      A.trace / (Spectral.localSet (ZMod p)).card := by
  unfold Tree.Frame.τ
  congr 1
  simp only [Matrix.trace, Matrix.diag, reindexLocal, Matrix.submatrix_apply]
  exact Equiv.sum_comp (localEquiv p).symm (fun x => A x x)

/-- Shifted trace powers of a chart matrix are those of any operator realizing it. -/
theorem tau_shift_pow_eq {A : ChartMat (ZMod p)} {Y : LocalH p →L[ℝ] LocalH p}
    (hY : coords (Spectral.localSet (ZMod p)).card Y = reindexLocal p A) (M : ℝ) (k : ℕ) :
    Tree.Frame.τ ((M • (1 : Tree.Frame.Mat (Spectral.localSet (ZMod p)).card) +
        coords (Spectral.localSet (ZMod p)).card Y) ^ k) =
      ((M • (1 : ChartMat (ZMod p)) + A) ^ k).trace / (Spectral.localSet (ZMod p)).card := by
  rw [← tau_reindexLocal, hY, reindexLocal_eq, reindexLocal_eq, map_pow, map_add, map_smul,
    map_one]

/-- A chart operator realizing a sign-type matrix whose eigenvalues are at least `-M` is
bounded below by `-M`. -/
theorem isPositive_shift_of_lower {A : ChartMat (ZMod p)} (hA : A.IsHermitian) {M : ℝ}
    (hlow : ∀ i, -M ≤ hA.eigenvalues i) {Y : LocalH p →L[ℝ] LocalH p}
    (hY : coords (Spectral.localSet (ZMod p)).card Y = reindexLocal p A) :
    (M • (1 : LocalH p →L[ℝ] LocalH p) + Y).IsPositive := by
  let U : ChartMat (ZMod p) := hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using h
  have hUU : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hMA : M • (1 : ChartMat (ZMod p)) + A =
      U * Matrix.diagonal (fun i => M + hA.eigenvalues i) * Uᴴ := by
    have hdiag : Matrix.diagonal (fun i => M + hA.eigenvalues i) =
        M • (1 : ChartMat (ZMod p)) + Matrix.diagonal hA.eigenvalues := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      hUU, ← hspec]
  have hpsd : (M • (1 : ChartMat (ZMod p)) + A).PosSemidef := by
    rw [hMA]
    have hd : (Matrix.diagonal (fun i => M + hA.eigenvalues i)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i => by linarith [hlow i]
    exact hd.mul_mul_conjTranspose_same U
  have hcoords : coords (Spectral.localSet (ZMod p)).card
      (M • (1 : LocalH p →L[ℝ] LocalH p) + Y) = reindexLocal p (M • 1 + A) := by
    rw [map_add, map_smul, map_one, hY, reindexLocal_eq, reindexLocal_eq, map_add, map_smul,
      map_one]
  refine (coords_positive _).mp ?_
  rw [hcoords]
  exact hpsd.submatrix _

variable (p)

/-- The first bilinear letter `a ↦ P (B_b + λ X) P`. -/
def bilinAMat (b lam : ℝ) : ChartMat (ZMod p) := Quartet.signOp b lam 0 0 p

/-- The second bilinear letter `b ↦ P (κ η X + (κ γ / 2) I) P`, `κ = Degree8.scale`, so that
the Boca bilinear form with `B = V` restores `γ V + η (X V + V X)` inside the compression. -/
def bilinBMat (gam eta : ℝ) : ChartMat (ZMod p) :=
  Quartet.signProj (ZMod p) *
    ((Tree.Degree8.scale * eta) • Spectral.localX (ZMod p) +
      (Tree.Degree8.scale * gam / 2) • 1) * Quartet.signProj (ZMod p)

/-- The bound `|κ η| + |κ γ / 2|` on the norm of the second letter. -/
def bilinRadius (gam eta : ℝ) : ℝ := |Tree.Degree8.scale * eta| + |Tree.Degree8.scale * gam / 2|

variable {p}

theorem bilinAMat_isSymm (hp4 : p % 4 = 1) (b lam : ℝ) : (bilinAMat p b lam).IsSymm :=
  signOp_isSymm hp4 b lam 0 0

theorem bilinBMat_isSymm (hp4 : p % 4 = 1) (gam eta : ℝ) : (bilinBMat p gam eta).IsSymm := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hP := (Quartet.signProj_isSymm (K := ZMod p)).eq
  have hX := (Spectral.localX_isSymm hq).eq
  unfold bilinBMat Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hP, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, hX, Matrix.transpose_one, Matrix.mul_assoc]

theorem matOpNormLe_bilinBMat (hp4 : p % 4 = 1) (gam eta : ℝ) :
    Quartet.matOpNormLe (bilinBMat p gam eta) (bilinRadius gam eta) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hP : Quartet.matOpNormLe (Quartet.signProj (ZMod p)) 1 :=
    QuartetFreeMoments.matOpNormLe_of_isSymm_idempotent Quartet.signProj_isSymm
      (Quartet.signProj_mul_self hq)
  have hY := Quartet.matOpNormLe_add
    (Quartet.matOpNormLe_smul (matOpNormLe_localX_chart hp4) (Tree.Degree8.scale * eta))
    (Quartet.matOpNormLe_smul (Quartet.matOpNormLe_one (α := Spectral.localSet (ZMod p)))
      (Tree.Degree8.scale * gam / 2))
  have h := Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul hP hY) hP
  have hc : (1 * (|Tree.Degree8.scale * eta| * 1 + |Tree.Degree8.scale * gam / 2| * 1) * 1 :
      ℝ) = bilinRadius gam eta := by
    unfold bilinRadius
    ring
  rw [hc] at h
  exact h

/-- The matrix identity behind `hsign`: with `B = V`, the Boca bilinear form of the two letters
is exactly `signOp b lam gam eta`. It uses only that the sign projection commutes with `V`. -/
theorem bilin_matrix_eq (hp4 : p % 4 = 1) (b lam gam eta : ℝ) :
    bilinAMat p b lam + ((1 / Tree.Degree8.scale) • Quartet.opV (ZMod p)) * bilinBMat p gam eta +
        bilinBMat p gam eta * ((1 / Tree.Degree8.scale) • Quartet.opV (ZMod p)) =
      Quartet.signOp b lam gam eta p := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  set P := Quartet.signProj (ZMod p)
  set V := Quartet.opV (ZMod p)
  set X := Spectral.localX (ZMod p)
  set Y : ChartMat (ZMod p) :=
    (Tree.Degree8.scale * eta) • X + (Tree.Degree8.scale * gam / 2) • 1
  have hVP : V * P = P * V := (Quartet.commute_signProj_opV hq).symm
  have h1 : V * (P * Y * P) = P * (V * Y) * P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVP, Matrix.mul_assoc P V Y]
  have h2 : P * Y * P * V = P * (Y * V) * P := by
    rw [Matrix.mul_assoc (P * Y) P V, ← hVP, ← Matrix.mul_assoc, Matrix.mul_assoc P Y V]
  have hB : bilinBMat p gam eta = P * Y * P := rfl
  unfold bilinAMat Quartet.signOp
  rw [hB, smul_mul_assoc, mul_smul_comm, h1, h2]
  simp only [Quartet.forcingY, Y, Tree.Degree8.scale, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  module

variable (p)

/-- The bilinear letters as chart operators. -/
def bilinLetter (b lam gam eta : ℝ) : Bool → (LocalH p →L[ℝ] LocalH p)
  | true => chartCLM p (bilinAMat p b lam)
  | false => chartCLM p (bilinBMat p gam eta)

/-- The concrete chart representation of the two-letter alphabet. -/
def bilinChartRep (b lam gam eta : ℝ) (hp4 : p % 4 = 1) :
    Row7Alg →⋆ₐ[ℝ] (LocalH p →L[ℝ] LocalH p) :=
  row7StarLift (bilinLetter p b lam gam eta) fun i => by
    cases i
    · exact isSelfAdjoint_chartCLM (bilinBMat_isSymm hp4 gam eta)
    · exact isSelfAdjoint_chartCLM (bilinAMat_isSymm hp4 b lam)

variable {p}

theorem bilinChartRep_a (b lam gam eta : ℝ) (hp4 : p % 4 = 1) :
    bilinChartRep p b lam gam eta hp4 row7a = chartCLM p (bilinAMat p b lam) :=
  row7StarLift_ι (bilinLetter p b lam gam eta) _ true

theorem bilinChartRep_b (b lam gam eta : ℝ) (hp4 : p % 4 = 1) :
    bilinChartRep p b lam gam eta hp4 row7b = chartCLM p (bilinBMat p gam eta) :=
  row7StarLift_ι (bilinLetter p b lam gam eta) _ false

/-- `hπb`: the norm of the second letter is bounded independently of `p`. -/
theorem norm_bilinChartRep_b_le (b lam gam eta : ℝ) (hp4 : p % 4 = 1) :
    ‖bilinChartRep p b lam gam eta hp4 row7b‖ ≤ bilinRadius gam eta := by
  rw [bilinChartRep_b]
  exact norm_chartCLM_le (matOpNormLe_bilinBMat hp4 gam eta)

/-- `hsign`: the concrete bilinear realization reproduces `signOp b lam gam eta`. -/
theorem bilin_hsign (b lam gam eta : ℝ) (hp4 : p % 4 = 1) :
    coords (Spectral.localSet (ZMod p)).card
        (bilinearOp (bilinChartRep p b lam gam eta hp4) (row7Vertex p) row7a row7b) =
      reindexLocal p (Quartet.signOp b lam gam eta p) := by
  rw [← bilin_matrix_eq hp4, bilinearOp, bilinChartRep_a, bilinChartRep_b, row7Vertex]
  simp only [map_add, map_mul, map_smul, coords_chartCLM, reindexLocal_eq]

/-- The shifted trace powers of the bilinear chart realization are those of `signOp`. -/
theorem tau_bilin_shift_pow_eq (b lam gam eta : ℝ) (hp4 : p % 4 = 1) (M : ℝ) (k : ℕ) :
    Tree.Frame.τ ((M • (1 : Tree.Frame.Mat (Spectral.localSet (ZMod p)).card) +
        coords (Spectral.localSet (ZMod p)).card
          (bilinearOp (bilinChartRep p b lam gam eta hp4) (row7Vertex p) row7a row7b)) ^ k) =
      ((M • 1 + Quartet.signOp b lam gam eta p) ^ k).trace /
        (Spectral.localSet (ZMod p)).card :=
  tau_shift_pow_eq (bilin_hsign b lam gam eta hp4) M k

end ChartRealization

/-! ## Section 3: the Boca-dilated stage for arbitrary parameters -/

section BocaStage

/-- The stage-`m` Boca-dilated shifted moments of the concrete bilinear chart realization at
parameters `(b, λ, γ, η)`: the dilation part of `lem:lift` (`eq:dilationmoment`). -/
def BilinStageBounds (b lam gam eta : ℝ) {D : Type} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [CompleteSpace D] (ρ : Row7Alg →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D)
    (hv_norm : ‖v‖ = 1) (M : ℝ) (e_seq : ℕ → ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, 0 < C ∧
    (∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
      ((M + 2 * bilinRadius gam eta * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale))) •
          (1 : stageBocaH m (LocalH p) ρ v hv_norm →L[ℝ] stageBocaH m (LocalH p) ρ v hv_norm) +
        stageBocaBilinearOp m (row7Vertex_isSelfAdjoint p) (norm_row7Vertex_le p hp4)
          (bilinChartRep p b lam gam eta hp4) ρ v hv_norm row7a row7b).IsPositive) ∧
    (∀ K : ℝ, 0 < K → ∃ N : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp4 : p % 4 = 1),
        let k := ⌈K * Real.log (Real.log p)⌉₊
        Tree.Frame.τ ((stageBocaUCP m (bilinChartRep p b lam gam eta hp4) ρ v hv_norm).matrix
            (((M + 2 * bilinRadius gam eta * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale))) •
                (1 : stageBocaH m (LocalH p) ρ v hv_norm →L[ℝ]
                  stageBocaH m (LocalH p) ρ v hv_norm) +
              stageBocaBilinearOp m (row7Vertex_isSelfAdjoint p) (norm_row7Vertex_le p hp4)
                (bilinChartRep p b lam gam eta hp4) ρ v hv_norm row7a row7b) ^ k)) ≤
          (M + (e_seq m +
              2 * bilinRadius gam eta * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale)))) ^ k +
            C ^ k / Real.sqrt p)

/-- One dilated stage gives the shifted sign-chart moments at the perturbed stage edge. -/
theorem signChartMoments_of_bilin_stage (b lam gam eta : ℝ) {D : Type} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [CompleteSpace D] (ρ : Row7Alg →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D)
    (hv_norm : ‖v‖ = 1) {M : ℝ}
    (hlow : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)),
      -M ≤ (Quartet.signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta)
        hp4).eigenvalues i)
    (m : ℕ) {e_m C : ℝ} (hC : 0 < C)
    (hYmpos : ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
      ((M + 2 * bilinRadius gam eta * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale))) •
          (1 : stageBocaH m (LocalH p) ρ v hv_norm →L[ℝ] stageBocaH m (LocalH p) ρ v hv_norm) +
        stageBocaBilinearOp m (row7Vertex_isSelfAdjoint p) (norm_row7Vertex_le p hp4)
          (bilinChartRep p b lam gam eta hp4) ρ v hv_norm row7a row7b).IsPositive)
    (hupper : ∀ K : ℝ, 0 < K → ∃ N : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp4 : p % 4 = 1),
        let k := ⌈K * Real.log (Real.log p)⌉₊
        Tree.Frame.τ ((stageBocaUCP m (bilinChartRep p b lam gam eta hp4) ρ v hv_norm).matrix
            (((M + 2 * bilinRadius gam eta * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale))) •
                (1 : stageBocaH m (LocalH p) ρ v hv_norm →L[ℝ]
                  stageBocaH m (LocalH p) ρ v hv_norm) +
              stageBocaBilinearOp m (row7Vertex_isSelfAdjoint p) (norm_row7Vertex_le p hp4)
                (bilinChartRep p b lam gam eta hp4) ρ v hv_norm row7a row7b) ^ k)) ≤
          (M + (e_m + 2 * bilinRadius gam eta * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale)))) ^ k +
            C ^ k / Real.sqrt p) :
    SignChartMoments b lam gam eta M
      (e_m + 2 * bilinRadius gam eta * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale))) := by
  refine ⟨C, hC, fun K hK => ?_⟩
  obtain ⟨N, hN⟩ := hupper K hK
  refine ⟨N, fun p _ hNp hp4 => ?_⟩
  let k := ⌈K * Real.log (Real.log p)⌉₊
  have hposY : (M • (1 : LocalH p →L[ℝ] LocalH p) +
      bilinearOp (bilinChartRep p b lam gam eta hp4) (row7Vertex p) row7a row7b).IsPositive :=
    isPositive_shift_of_lower (Quartet.signOp_isHermitian hp4) (hlow p hp4)
      (bilin_hsign b lam gam eta hp4)
  have hε : 2 * ‖bilinChartRep p b lam gam eta hp4 row7b‖ *
        (6 / ((m + 1 : ℝ) * Tree.Degree8.scale)) ≤
      2 * bilinRadius gam eta * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale)) := by
    have hscale : 0 ≤ 6 / ((m + 1 : ℝ) * Tree.Degree8.scale) := by
      have hs := scale_pos
      positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_bilinChartRep_b_le b lam gam eta hp4) (by norm_num))
      hscale
  have hlift := stageBoca_shifted_trace_pow_le_of_le m (row7Vertex_isSelfAdjoint p)
    (norm_row7Vertex_le p hp4) (bilinChartRep p b lam gam eta hp4) ρ v hv_norm
    row7a_isSelfAdjoint row7b_isSelfAdjoint hε hposY (hYmpos p hp4) k
  change ((M • (1 : ChartMat (ZMod p)) + Quartet.signOp b lam gam eta p) ^ k).trace /
      (Spectral.localSet (ZMod p)).card ≤ _
  rw [← tau_bilin_shift_pow_eq b lam gam eta hp4 M k]
  exact hlift.trans (hN p hNp hp4)

/-- `c_* < c` from the Boca-dilated stage moments of the concrete bilinear chart realization,
for arbitrary parameters with `λ, γ, η ≥ 0` and a limiting stage edge below the forcing value
at `c`. The shift is the unconditional `signRadius`. The sign identity, `B = V` with
`‖V‖ ≤ 2` (Hasse), the bound on the second letter, the lower spectral bound and the Mellin
hypothesis are all discharged. -/
theorem paleyCliqueConst_lt_of_bilin_boca_stage {b lam gam eta c : ℝ}
    (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (heta : 0 ≤ eta) (hc : 0 < c)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (ρ : Row7Alg →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {e : ℝ} {e_seq : ℕ → ℝ} (he_lim : Tendsto e_seq atTop (𝓝 e))
    (he_lt : e < (3 / 4 + 2 * eta) * c ^ 2 + (lam + gam) * c)
    (hMe : 0 < signRadius b lam gam eta + e)
    (hstage : BilinStageBounds b lam gam eta ρ v hv_norm (signRadius b lam gam eta) e_seq) :
    paleyCliqueConst < ((c : ℝ) : EReal) := by
  have hsum_lim : Tendsto (fun m : ℕ =>
      e_seq m + 2 * bilinRadius gam eta * (6 / ((m + 1 : ℝ) * Tree.Degree8.scale))) atTop
      (𝓝 e) := by
    simpa only [add_zero] using he_lim.add (stageBoca_error_tendsto (bilinRadius gam eta))
  have hlt1 := hsum_lim.eventually (gt_mem_nhds he_lt)
  have hlt2 := hsum_lim.eventually
    (lt_mem_nhds (by linarith : -signRadius b lam gam eta < e))
  obtain ⟨m, ⟨C, hC, hYmpos, hupper⟩, hm1, hm2⟩ := (hstage.and (hlt1.and hlt2)).exists
  exact paleyCliqueConst_lt_of_signChartMoments hlam hgam heta hc hm1 (by linarith)
    (signChartMoments_of_bilin_stage b lam gam eta ρ v hv_norm
      (signOp_lower_unconditional b lam gam eta) m hC hYmpos hupper)

end BocaStage

/-! ## Section 4: Row 6 (`0.68030`, `thm:linear`) -/

section Row6

/-- The Row 6 marked-letter parameter `b`. -/
abbrev row6B : ℝ := 572792982099 / 1000000000000

/-- The Row 6 coefficient `λ` of `X`. -/
abbrev row6Lam : ℝ := 7389505918 / 1000000000000

/-- The Row 6 certified edge `z` of `lem:edge`. -/
abbrev row6Edge : ℝ := 35211 / 100000

/-- The Row 6 sign-space forcing operator `P (B_b + λ X) P`. -/
def row6SignOp (p : ℕ) [Fact p.Prime] : ChartMat (ZMod p) :=
  Quartet.signOp row6B row6Lam 0 0 p

/-- The prime-independent spectral radius of `row6SignOp`. -/
abbrev row6Radius : ℝ := signRadius row6B row6Lam 0 0

/-- The concrete chart realization of `row6SignOp`. -/
def row6ChartOp (p : ℕ) [Fact p.Prime] : LocalH p →L[ℝ] LocalH p :=
  signChartOp p row6B row6Lam 0 0

theorem row6ChartOp_isSelfAdjoint (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    IsSelfAdjoint (row6ChartOp p) :=
  signChartOp_isSelfAdjoint hp4 _ _ _ _

theorem norm_row6ChartOp_le (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    ‖row6ChartOp p‖ ≤ row6Radius :=
  norm_signChartOp_le hp4 _ _ _ _

/-- `hlow` for Row 6 with `M = row6Radius`, unconditionally. -/
theorem row6_hlow (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)) :
    -row6Radius ≤ (Quartet.signOp_isHermitian (b := row6B) (lam := row6Lam) (gam := 0)
      (eta := 0) hp4).eigenvalues i :=
  signOp_lower_unconditional _ _ _ _ p hp4 i

/-- The shifted trace powers of the chart realization are those of `row6SignOp`. -/
theorem row6_chart_trace_eq (p : ℕ) [Fact p.Prime] (M : ℝ) (k : ℕ) :
    Tree.Frame.τ ((M • (1 : Tree.Frame.Mat (Spectral.localSet (ZMod p)).card) +
        coords (Spectral.localSet (ZMod p)).card (row6ChartOp p)) ^ k) =
      ((M • 1 + row6SignOp p) ^ k).trace / (Spectral.localSet (ZMod p)).card :=
  tau_shift_pow_eq (coords_signChartOp _ _ _ _) M k

/-- The Row 6 forcing value `3 c² / 4 + λ c` at `c = 0.68030`. -/
abbrev row6ForcingValue : ℝ :=
  (3 / 4 + 2 * 0) * (68030 / 100000) ^ 2 + (row6Lam + 0) * (68030 / 100000)

/-- `thm:linear`: the certified edge lies below the forcing value at `0.68030`. -/
theorem row6Edge_lt_forcingValue : row6Edge < row6ForcingValue := by
  norm_num

/-- Row 6 input: the shifted sign-chart moments of the linear forcing operator at every
enlargement of the certified edge `0.35211` (`lem:edge`, `lem:chart`, `thm:mellin`). -/
def Row6ChartMomentHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ → SignChartMoments row6B row6Lam 0 0 row6Radius (row6Edge + δ)

/-- Row 6 (`0.68030`) from the shifted chart moments alone. -/
theorem paleyCliqueConst_lt_68030_of_chart_moments (h : Row6ChartMomentHypothesis) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_signChartMoments_enlarged (b := row6B) (lam := row6Lam) (gam := 0)
    (eta := 0) (z := row6Edge) (c := 68030 / 100000) (by norm_num) le_rfl le_rfl (by norm_num)
    (by norm_num) row6Edge_lt_forcingValue h

/-- Row 6 (`0.68030`) from the shifted chart moments at any single edge below the forcing
value. -/
theorem paleyCliqueConst_lt_68030_of_chart_moments_at {e : ℝ} (he : e < row6ForcingValue)
    (hMe : 0 < row6Radius + e) (h : SignChartMoments row6B row6Lam 0 0 row6Radius e) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_signChartMoments (b := row6B) (lam := row6Lam) (gam := 0) (eta := 0)
    (c := 68030 / 100000) (by norm_num) le_rfl le_rfl (by norm_num) he hMe h

end Row6

/-! ## Section 5: Row 10 (`0.64180`, `thm:semi`) -/

section Row10

/-- The Row 10 marked-letter parameter `b` of the degree-eight witness `eq:witness`. -/
abbrev row10B : ℝ := 608788268242 / 1000000000000

/-- The Row 10 coefficient `λ` of `X`. -/
abbrev row10Lam : ℝ := 18185 / 1000000000000

/-- The Row 10 coefficient `γ` of `V`, not rescaled. -/
abbrev row10Gam : ℝ := 13878429826 / 1000000000000

/-- The Row 10 bilinear coefficient `η`, not rescaled. -/
abbrev row10Eta : ℝ := 92075206593 / 1000000000000

/-- The Row 10 certified edge `u` of `cor:matrix`. -/
abbrev row10Edge : ℝ := 393460531394 / 1000000000000

/-- The Row 10 sign-space forcing operator `P (B_b + λ X + γ V + η (X V + V X)) P`. -/
def row10SignOp (p : ℕ) [Fact p.Prime] : ChartMat (ZMod p) :=
  Quartet.signOp row10B row10Lam row10Gam row10Eta p

/-- The prime-independent spectral radius of `row10SignOp`. -/
abbrev row10Radius : ℝ := signRadius row10B row10Lam row10Gam row10Eta

/-- `hlow` for Row 10 with `M = row10Radius`, unconditionally. -/
theorem row10_hlow (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)) :
    -row10Radius ≤ (Quartet.signOp_isHermitian (b := row10B) (lam := row10Lam)
      (gam := row10Gam) (eta := row10Eta) hp4).eigenvalues i :=
  signOp_lower_unconditional _ _ _ _ p hp4 i

/-- The concrete Row 10 chart representation: `a ↦ P (B_b + λ X) P`,
`b ↦ P (κ η X + κ γ / 2) P`. -/
def row10ChartRep (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    Row7Alg →⋆ₐ[ℝ] (LocalH p →L[ℝ] LocalH p) :=
  bilinChartRep p row10B row10Lam row10Gam row10Eta hp4

/-- `hsign` for Row 10: with `B = V` the bilinear form of the chart letters is `row10SignOp`. -/
theorem row10_hsign (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    coords (Spectral.localSet (ZMod p)).card
        (bilinearOp (row10ChartRep p hp4) (row7Vertex p) row7a row7b) =
      reindexLocal p (row10SignOp p) :=
  bilin_hsign _ _ _ _ hp4

/-- `hπb` for Row 10. -/
theorem norm_row10ChartRep_b_le (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    ‖row10ChartRep p hp4 row7b‖ ≤ bilinRadius row10Gam row10Eta :=
  norm_bilinChartRep_b_le _ _ _ _ hp4

/-- The Row 10 forcing value `(3/4 + 2 η) c² + (λ + γ) c` at `c = 0.64180`. -/
abbrev row10ForcingValue : ℝ :=
  (3 / 4 + 2 * row10Eta) * (64180 / 100000) ^ 2 + (row10Lam + row10Gam) * (64180 / 100000)

/-- `thm:semi`: the certified edge lies below the forcing value at `0.64180`. -/
theorem row10Edge_lt_forcingValue : row10Edge < row10ForcingValue := by
  norm_num

/-- Row 10 input: the shifted sign-chart moments of the unscaled degree-eight forcing operator
at every enlargement of the certified edge `u` (`thm:open` with `cor:matrix`). -/
def Row10ChartMomentHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ →
    SignChartMoments row10B row10Lam row10Gam row10Eta row10Radius (row10Edge + δ)

/-- Row 10 (`0.64180`) from the shifted chart moments alone. -/
theorem paleyCliqueConst_lt_64180_of_chart_moments (h : Row10ChartMomentHypothesis) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_signChartMoments_enlarged (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) row10Edge_lt_forcingValue h

/-- Row 10 (`0.64180`) from the shifted chart moments at any single edge below the forcing
value. -/
theorem paleyCliqueConst_lt_64180_of_chart_moments_at {e : ℝ} (he : e < row10ForcingValue)
    (hMe : 0 < row10Radius + e)
    (h : SignChartMoments row10B row10Lam row10Gam row10Eta row10Radius e) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_signChartMoments (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) he hMe h

/-- Row 10 input stated on the concrete bilinear chart realization: its normalized shifted
trace powers, with the unconditional shift, at every enlargement of the certified edge. -/
def Row10BilinearChartMomentHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 < K → ∃ N : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp4 : p % 4 = 1),
      let k := ⌈K * Real.log (Real.log p)⌉₊
      Tree.Frame.τ ((row10Radius • (1 : Tree.Frame.Mat (Spectral.localSet (ZMod p)).card) +
          coords (Spectral.localSet (ZMod p)).card
            (bilinearOp (row10ChartRep p hp4) (row7Vertex p) row7a row7b)) ^ k) ≤
        (row10Radius + (row10Edge + δ)) ^ k + C ^ k / Real.sqrt p

/-- The two Row 10 inputs are the same statement. -/
theorem row10BilinearChartMomentHypothesis_iff :
    Row10BilinearChartMomentHypothesis ↔ Row10ChartMomentHypothesis := by
  unfold Row10BilinearChartMomentHypothesis Row10ChartMomentHypothesis SignChartMoments
  refine forall₂_congr fun δ _ => exists_congr fun C => and_congr Iff.rfl ?_
  refine forall₂_congr fun K _ => exists_congr fun N => ?_
  refine forall_congr' fun p => forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor
  · intro h hp4
    have h1 := h hp4
    dsimp only at h1 ⊢
    rw [row10ChartRep, tau_bilin_shift_pow_eq] at h1
    exact h1
  · intro h hp4
    have h1 := h hp4
    dsimp only at h1 ⊢
    rw [row10ChartRep, tau_bilin_shift_pow_eq]
    exact h1

/-- Row 10 (`0.64180`) from the shifted trace powers of the concrete bilinear chart
realization. -/
theorem paleyCliqueConst_lt_64180_of_bilinear_chart_moments
    (h : Row10BilinearChartMomentHypothesis) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_64180_of_chart_moments (row10BilinearChartMomentHypothesis_iff.mp h)

open Paley.Tree Paley.Tree.Degree8 Paley.Spectral Paley.Quartet in
open scoped RealInnerProductSpace Matrix.Norms.Elementwise in
/-- Row 10 (`0.64180`) from the semicircle model certificate and the chart moments at the
model edge. The certificate hypotheses are those of `Tree.Degree8.edge_le` for a free standard
semicircle compression; they bound the model edge `e` by `Degree8.z`. The shift is the
unconditional `row10Radius`, and the Mellin and Hasse bounds are discharged. -/
theorem paleyCliqueConst_lt_64180_of_semicircle_model {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P₁ P₂ D₀ D₁ : H →L[ℝ] H} {Ainv : H → H}
    {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)}
    (h₁ : OrthoProj P₁) (h₂ : OrthoProj P₂)
    (hcover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫)
    (h₀ : SymOp D₀) (hd : SymOp D₁)
    (hp : PosOp (matrixPrecision z D₀ D₁ outerMatrix))
    (ha : ∀ x, matrixPrecision z D₀ D₁ outerMatrix (Ainv x) = x)
    (hinner : ∀ v : Column 2 H, let w := diagAct P₁ v
      ⟪sourceRow D₁ w, Ainv (sourceRow D₁ w)⟫ ≤
        ⟪w, matrixLift ((4 / Real.pi) • (∫ t in (0 : ℝ)..1, density t • outerInterp t)) w⟫)
    {e : ℝ}
    (hedge : IsLUB {r : ℝ | ∃ x : H, ⟪x, x⟫ = 1 ∧
      r = ⟪x, D₀ x + Z vertexCoord (D₁ x) + D₁ (Z vertexCoord x)⟫} e)
    (hlaw : ScalarCompression Z P₂ (fun f => ∫ x in (-2 : ℝ)..2, semicircleDensity x * f x))
    (hMe : 0 < row10Radius + e)
    (hmom : SignChartMoments row10B row10Lam row10Gam row10Eta row10Radius e) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) := by
  have he := edge_le h₁ h₂ hcover h₀ hd hp ha hinner hedge (.inr hlaw)
  have hz : ((Degree8.z : ℚ) : ℝ) < row10ForcingValue := by
    norm_num [Degree8.z]
  exact paleyCliqueConst_lt_64180_of_chart_moments_at (he.trans_lt hz) hMe hmom

end Row10

/-! ## Section 6: Row 8 (`0.66195`, `thm:refined`) -/

section Row8

/-- The Row 8 marked-letter parameter `b` of `certificate_fibers_degree8.json`. -/
abbrev row8B : ℝ := 117921317069 / 200000000000

/-- The Row 8 coefficient `λ` of `X` (`VertexFiber.lam`). -/
abbrev row8Lam : ℝ := 2088649287 / 500000000000

/-- The Row 8 coefficient of `V` after dividing by `κ = 1.4862` (`VertexFiber.gam / κ`). -/
abbrev row8Gam : ℝ := (712725187 / 100000000000) / (14862 / 10000)

/-- The Row 8 bilinear coefficient after dividing by `κ` (`VertexFiber.eta / κ`). -/
abbrev row8Eta : ℝ := (61284508619 / 1000000000000) / (14862 / 10000)

/-- The Row 8 certified edge `u = 0.370699345201` (`VertexFiber.z`). -/
abbrev row8Edge : ℝ := 926748363 / 2500000000

/-- The Row 8 parameters are those of the vertex-fiber certificate of `thm:refined`. -/
theorem row8_params_eq_vertexFiber :
    row8Lam = Tree.VertexFiber.lam ∧
      row8Gam = Tree.VertexFiber.gam / Tree.VertexFiber.scale ∧
      row8Eta = Tree.VertexFiber.eta / Tree.VertexFiber.scale ∧
      row8Edge = Tree.VertexFiber.z := by
  norm_num [Tree.VertexFiber.lam, Tree.VertexFiber.gam, Tree.VertexFiber.eta,
    Tree.VertexFiber.scale, Tree.VertexFiber.z]

/-- The Row 8 sign-space forcing operator with the vertex coefficients divided by `κ`. -/
def row8SignOp (p : ℕ) [Fact p.Prime] : ChartMat (ZMod p) :=
  Quartet.signOp row8B row8Lam row8Gam row8Eta p

/-- The prime-independent spectral radius of `row8SignOp`. -/
abbrev row8Radius : ℝ := signRadius row8B row8Lam row8Gam row8Eta

/-- `hlow` for Row 8 with `M = row8Radius`, unconditionally. -/
theorem row8_hlow (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (i : Spectral.localSet (ZMod p)) :
    -row8Radius ≤ (Quartet.signOp_isHermitian (b := row8B) (lam := row8Lam)
      (gam := row8Gam) (eta := row8Eta) hp4).eigenvalues i :=
  signOp_lower_unconditional _ _ _ _ p hp4 i

/-- The concrete Row 8 chart representation: `a ↦ P (B_b + λ X) P` and
`b ↦ P (1.497 (η/κ) X + 1.497 (γ/κ) / 2) P`, so that the stage coordinate `Z / 1.497` of the
outer-root dilation enters as `(Z / κ) (γ / 2 + η X)`. -/
def row8ChartRep (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    Row7Alg →⋆ₐ[ℝ] (LocalH p →L[ℝ] LocalH p) :=
  bilinChartRep p row8B row8Lam row8Gam row8Eta hp4

/-- `hsign` for Row 8: with `B = V` the bilinear form of the chart letters is `row8SignOp`. -/
theorem row8_hsign (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    coords (Spectral.localSet (ZMod p)).card
        (bilinearOp (row8ChartRep p hp4) (row7Vertex p) row7a row7b) =
      reindexLocal p (row8SignOp p) :=
  bilin_hsign _ _ _ _ hp4

/-- `hπb` for Row 8. -/
theorem norm_row8ChartRep_b_le (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    ‖row8ChartRep p hp4 row7b‖ ≤ bilinRadius row8Gam row8Eta :=
  norm_bilinChartRep_b_le _ _ _ _ hp4

/-- The Row 8 forcing value `(3/4 + 2 η/κ) c² + (λ + γ/κ) c` at `c = 0.66195`. -/
abbrev row8ForcingValue : ℝ :=
  (3 / 4 + 2 * row8Eta) * (66195 / 100000) ^ 2 + (row8Lam + row8Gam) * (66195 / 100000)

/-- `thm:refined`: the certified edge lies below the forcing value at `0.66195`, by more
than `10⁻⁵`. -/
theorem row8Edge_add_lt_forcingValue : row8Edge + 1 / 100000 < row8ForcingValue := by
  norm_num

theorem row8Edge_lt_forcingValue : row8Edge < row8ForcingValue :=
  lt_trans (lt_add_of_pos_right _ (by norm_num)) row8Edge_add_lt_forcingValue

/-- Row 8 input: the shifted sign-chart moments of the rescaled forcing operator at every
enlargement of the certified edge (`lem:lift` with `thm:refined`; the enlargement absorbs the
replacement of `V` by the barycentric coordinate `V'`). -/
def Row8ChartMomentHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ → SignChartMoments row8B row8Lam row8Gam row8Eta row8Radius (row8Edge + δ)

/-- Row 8 (`0.66195`) from the shifted chart moments alone. -/
theorem paleyCliqueConst_lt_66195_of_chart_moments (h : Row8ChartMomentHypothesis) :
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_signChartMoments_enlarged (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) row8Edge_lt_forcingValue h

/-- The stage-`m` Boca-dilated shifted moments of the concrete Row 8 chart realization, the
dilation part of `lem:lift` (`eq:dilationmoment`) that remains an input. -/
abbrev Row8ChartStageBounds {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [CompleteSpace D] (ρ : Row7Alg →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    (e_seq : ℕ → ℝ) : Prop :=
  BilinStageBounds row8B row8Lam row8Gam row8Eta ρ v hv_norm row8Radius e_seq

/-- Row 8 (`0.66195`) from the dilated stage moments of the concrete chart realization. The
sign identity `hsign`, `B = V` with `‖V‖ ≤ 2` (Hasse), the bound on `‖π_p(b)‖`, the lower
spectral bound with `M = row8Radius` and the Mellin hypothesis are all discharged. Only the
dilated stage moments and a limiting stage edge below the Row 8 forcing value remain. -/
theorem paleyCliqueConst_lt_66195_of_dilated_moments
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (ρ : Row7Alg →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {e : ℝ} {e_seq : ℕ → ℝ} (he_lim : Tendsto e_seq atTop (𝓝 e))
    (he_lt : e < row8ForcingValue) (hMe : 0 < row8Radius + e)
    (hstage : Row8ChartStageBounds ρ v hv_norm e_seq) :
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_bilin_boca_stage (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ρ v hv_norm he_lim he_lt hMe hstage

/-- Row 8 (`0.66195`) from the dilated stage moments with limiting stage edge at most the
certified edge `u`. -/
theorem paleyCliqueConst_lt_66195_of_dilated_moments_of_le_edge
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    (ρ : Row7Alg →⋆ₐ[ℝ] (D →L[ℝ] D)) (v : D) (hv_norm : ‖v‖ = 1)
    {e : ℝ} {e_seq : ℕ → ℝ} (he_lim : Tendsto e_seq atTop (𝓝 e))
    (he_le : e ≤ row8Edge) (hMe : 0 < row8Radius + e)
    (hstage : Row8ChartStageBounds ρ v hv_norm e_seq) :
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_66195_of_dilated_moments ρ v hv_norm he_lim
    (he_le.trans_lt row8Edge_lt_forcingValue) hMe hstage

end Row8

/-! ## Section 7: the three rows together -/

/-- Rows 6, 8 and 10 from their chart moment hypotheses. -/
theorem rows6_8_10_of_chart_moments (h6 : Row6ChartMomentHypothesis)
    (h8 : Row8ChartMomentHypothesis) (h10 : Row10ChartMomentHypothesis) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) ∧
      paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
      paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  ⟨paleyCliqueConst_lt_68030_of_chart_moments h6, paleyCliqueConst_lt_66195_of_chart_moments h8,
    paleyCliqueConst_lt_64180_of_chart_moments h10⟩

end Paley.FreeProb.Rows6And8And10ChartBridge
