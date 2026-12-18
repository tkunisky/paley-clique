/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.CliqueFrameArithmeticBridge
public import Paley.FreeProb.Row5DetAndAltOpenPaths
public import Paley.FreeProb.Row5PunctureAndRuleCombinatorics
public import Paley.Arithmetic.Toolkit.S3AndMCChiStep
public import Paley.Arithmetic.MellinMultConv
import Mathlib.Tactic

/-!
# The local chart `D` against the full-torus open paths

Waves 43E and 44B (the manuscript, `lem:chart` and `thm:open`).
The chart words of `CliqueFrameArithmeticBridge.chartWordMat` live on `D = localSet K`; the open
paths of `AppendixAAdmissiblePaths` live on the full torus `Kˣ`. This module compares the two.

* Section 1 (`LocalExtension`): the inclusion `D ↪ Kˣ` with incidence matrix `E`, the zero
 extension `localTorusExt M = Eᵀ M E` (additive, multiplicative, trace preserving, and
 norm preserving: `matOpNormLe_localTorusExt`), and the restriction `localRestrict X = E X Eᵀ`
 with `localTorusExt (localRestrict X) = (Eᵀ E) X (Eᵀ E)`.
* Section 2 (`LocalProjector`): `D₊ = (1/4)(1 + d₀ + d₁ + d₀ d₁) = evalCombo dPlusCombo` and the
 **exact puncture identity** `D₊ - Eᵀ E = (1/2) E₁₁` (`torusLocalProj_sub_localTorusExt_one`):
 `D₊` is the indicator of `D` except at `x = 1`, where `χ(1 - 1) = 0` gives `D₊(1) = 1/2`.
* Section 3 (`LocalLifts`): `LocalOpenLift hq M L R a`, meaning `Eᵀ M E - evalCombo L` has a
 low-rank decomposition of weight `≤ R` (`RemBound`) and `‖evalCombo L‖ ≤ a`. It is closed under
 sums, scalars and products (`LocalOpenLift.mul`: remainder `R ‖N‖ + a R'`), and every
 restriction of an exactly lifted torus operator `X` lifts to `D₊ L D₊` with remainder `‖X‖`
 (`localOpenLift_localRestrict`).
* Section 4 (`Generators`): `X = E U Eᵀ` exactly, with no sign or scale change
 (`localX_eq_localRestrict`), and lifts to `D₊ [U] D₊` with remainder `1`; every vertex letter is
 `f(V)|_D` with
 `V(x) = torusVertexV x` on `D` (definitional), so `U_{d-1}(V/2)` lifts to
 `D₊ [.ordinary d] D₊` with remainder `max d 1`, and at `d = 1` the letter is `1` with
 `Eᵀ E = D₊ - (1/2) E₁₁`; `B₀ = X² + (-1/4 + 3/(4q)) 1 + (3/(2q)) J` exactly
 (`opB0_eq_localX_sq`, from `eq:corner`), so `B₀` lifts with remainder `≤ 5/2`.
* Section 5 (`TraceBridge`): `τ_D(M) = (|Kˣ| / |D|) tr(Eᵀ M E) / |Kˣ|`, with the factor
 `torusFactor p ≤ 6` over `ZMod p`, `p ≥ 13`; for a lifted `M` the chart trace is the open-path
 trace combination up to `torusFactor p · R / (p - 1)`; under `thm:open`
 (`OpenWordCancellationStmt`) every chart matrix lifted to admissible paths of weight `W` and
 complexity `Lc` has `|τ_D(M)| ≤ 6 (W C C_Q^{Lc} / √p + R / (p - 1))`
 (`abs_normTrace_le_of_openWord`).
* Section 6 (`SingleInsertion`): single-ordinary paths are admissible; `X^k U_{d-1}(V/2)` lifts
 to them with weight `1`, complexity `3k + d + 3` and remainder `(k + 3/2) d`, so under
 `thm:open` `|τ_D(U_{d-1}(V/2))| ≤ 6 (C C_Q^{d+2} / √p + d / (p - 1))` and
 `|τ_D(X^k U_{d-1}(V/2))| ≤ 6 (C C_Q^{3k+d+3} / √p + (k + 3/2) d / (p - 1))`.
* Section 7 (`TwistedReduction`): unconditionally, `τ_D(U_{d-1}(V/2))` is
 `(torusFactor p / 4)` times the three mask-twisted traces `τ_T([d₀^{b₀} d₁^{b₁}, U_{d-1}])`,
 `(b₀, b₁) ≠ (0, 0)`, up to `6 (d / (2 √p) + d / (2 (p - 1)))`, using the Sato–Tate bound of
 `LegendreSatoTateUnconditional` on the untwisted trace (`abs_normTrace_chartCheb_sub_twisted_le`).
* Section 8 (`ChartVertexTrace`): the **unconditional chart vertex trace**. On `K \ {0, 1}` the
 indicator of `D` is the average of the four Klein masks, so `∑_{x ∈ D} U_{d-1}(V(x)/2)` is the
 average of the four twisted Sato–Tate sums of `AppendixAS3.abs_sum_chebyshev_maskFun_le`, each
 at most `d √q`. Hence, for every finite field with `q ≡ 1 (mod 4)`, `q ≥ 13`, and `d ≥ 2`,
 `|τ_D(U_{d-1}(V/2))| ≤ 4 d √q / (q - 5) ≤ 7 d / √q` (`abs_normTrace_chartCheb_le`,
 `abs_normTrace_chartCheb_zmod_le`), with no `thm:open` hypothesis.
* Section 9 (`SignedLetter`, `MarkedLetters`): the **exact Mellin form of `B₁`**. With
 `Φ_{1,0} = (1/4)([E_{1,0}] + [E_{0,1}])` on the torus, which is twice the single-pair signed
 kernel on the squares (`charKernel_phiMult`, `charKernel_phiMult_one_zero`), and the three mark
 rotations `π ∈ {1, (1 2), (0 1)(0 2)}`,
 `B₁ = E ((1/2) ∑_π [R_{π⁻¹}] Φ_{1,0} [R_π]) Eᵀ` exactly (`opB1_eq_localRestrict`). So
 `‖B₁‖ ≤ 3/2` on every field (`matOpNormLe_opB1_mellin`), `B₁` lifts to `D₊ (…) D₊` with
 remainder `3/2` (`localOpenLift_opB1`) by paths with one Mellin insertion, weight `3/2` and
 complexity `7` (`comboBound_opB1Combo`), and `B_β = (1 - β) B₀ + β B₁` lifts for every real
 `β` (`localOpenLift_opBb`). The Hasse bound `|V| ≤ 2` holds on the torus of every such field
 (`abs_torusVertexV_le_two`).
* Section 10 (`PolyWords`, `UniformLift`, `UniformCorollaries`): **field-uniform quantitative
 lifting**, replacing the existential `LocalLiftable` and `localLiftSubalg` of , which
 were vacuous (an empty combination with an unrestricted remainder lifts everything). A formal
 word `w : PolyWord` in scalars, `X`, `B_{β₀}`, `B_{β₁}` and `U_{d-1}(V/2)` carries explicit
 budgets `w.rem`, `w.liftNorm`, `w.weight`, `w.opNorm` and `w.cplx` that depend only on
 `(β₀, β₁, w)`, and on every finite field with `q ≡ 1 (mod 4)` its chart matrix lifts within
 them (`PolyWord.exists_localOpenLift`). Every element of
 `chartPolyAlg = adjoin {X, B_{β₀}, B_{β₁}, U_{d-1}(V/2)}` is such a word, so its budgets are
 uniform over fields (`exists_uniform_localOpenLift`), and over `ZMod p` its chart trace is
 `torusFactor p` times an open-path trace combination of bounded weight and complexity, up to
 `6 R / (p - 1)` (`exists_uniform_normTrace_approx`). The budget is not vacuous: an empty lift
 of the identity needs `R ≥ |D|` (`card_localSet_le_of_localOpenLift_nil`).
* Section 11 (`SingleSigned`): `X^k B₁` lifts to admissible single-Mellin paths of weight `3/2`
 and complexity `3k + 8` with remainder `(3/2)(k + 3/2)`, so under `thm:open`
 `|τ_D(X^k B₁)| ≤ 6 ((3/2) C C_Q^{3k+8} / √p + (3/2)(k + 3/2) / (p - 1))`
 (`abs_normTrace_localX_pow_mul_opB1_le_of_openWord`).

What this module does not do.
The general words of Section 10 are lifted with the trivial path predicate: a product of several
insertion letters gives paths with several insertions, whose admissibility (the gap conditions of
`lem:restricted`) is not checked here, so `thm:open` is applied only to single-insertion words
(Sections 6 and 11). The deterministic part of `B₀` lifts to deterministic paths, to which
`thm:open` never applies. The mask-twisted torus traces of Section 7 are not bounded separately;
Section 8 bounds the chart trace directly.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.ChartToOpenPathComparison

open Paley.FreeProb.AmalgamatedCentering Paley.FreeProb.Row5DetAndAltOpenPaths
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics Paley.Arithmetic.AppendixAAdmissible
open Paley.FreeProb.CliqueFrameArithmeticBridge
open scoped Matrix

/-! ## Section 1: zero extension from the local chart `D` to the full torus `Kˣ` -/

section LocalExtension

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The inclusion `D = localSet K ↪ Kˣ`. -/
def localToUnit (x : Spectral.localSet K) : Kˣ :=
  Units.mk0 x.val (ne_zero_ne_one_of_mem_localSet x.property).1

@[simp] theorem coe_localToUnit (x : Spectral.localSet K) : ((localToUnit x : Kˣ) : K) = x.val :=
  rfl

theorem localToUnit_injective : Function.Injective (localToUnit (K := K)) := fun _ _ h =>
  Subtype.ext (congrArg (fun u : Kˣ => (u : K)) h)

theorem localToUnit_ne_one (x : Spectral.localSet K) : localToUnit x ≠ 1 := fun h =>
  (ne_zero_ne_one_of_mem_localSet x.property).2 (by rw [← coe_localToUnit, h, Units.val_one])

/-- The `0/1` incidence matrix `E : D × Kˣ → ℝ` of the inclusion `D ↪ Kˣ`. -/
def localEmb (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (Spectral.localSet K) Kˣ ℝ :=
  Matrix.of fun a x => if localToUnit a = x then 1 else 0

/-- Zero extension `Eᵀ M E` of a chart matrix to the full torus `Kˣ`. -/
def localTorusExt (M : ChartMat K) : Matrix Kˣ Kˣ ℝ :=
  (localEmb K)ᵀ * M * localEmb K

/-- Restriction `E X Eᵀ` of a full-torus matrix to the chart. -/
def localRestrict (X : Matrix Kˣ Kˣ ℝ) : ChartMat K :=
  localEmb K * X * (localEmb K)ᵀ

/-- The indicator of `D` on the full torus. -/
def localIndVal (K : Type) [Field K] [Fintype K] [DecidableEq K] (x : Kˣ) : ℝ :=
  if (x : K) ∈ Spectral.localSet K then 1 else 0

theorem localEmb_mul_transpose : localEmb K * (localEmb K)ᵀ = 1 := by
  ext a b
  simp only [localEmb, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases h : a = b
  · subst h; simp
  · simp [h, localToUnit_injective.ne h]

theorem localEmb_mulVec_apply (v : Kˣ → ℝ) (a : Spectral.localSet K) :
    (localEmb K *ᵥ v) a = v (localToUnit a) := by
  simp [localEmb, Matrix.mulVec, dotProduct, ite_mul]

theorem transpose_localEmb_mul : (localEmb K)ᵀ * localEmb K = Matrix.diagonal (localIndVal K) := by
  ext x y
  simp only [localEmb, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, Matrix.diagonal_apply, localIndVal]
  by_cases hx : (x : K) ∈ Spectral.localSet K
  · rw [Finset.sum_eq_single ⟨x, hx⟩]
    · have hι : localToUnit (⟨x, hx⟩ : Spectral.localSet K) = x := Units.ext rfl
      by_cases hxy : x = y
      · subst hxy; simp [hι, hx]
      · simp [hι, hxy]
    · intro b _ hb
      have : localToUnit b ≠ x := fun h => hb (Subtype.ext (by rw [← coe_localToUnit b, h]))
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hnone : ∀ b : Spectral.localSet K, localToUnit b ≠ x := fun b h => hx (by
      rw [← h, coe_localToUnit]; exact b.property)
    simp [hnone, hx]

theorem localTorusExt_add (M N : ChartMat K) :
    localTorusExt (M + N) = localTorusExt M + localTorusExt N := by
  simp only [localTorusExt, Matrix.mul_add, Matrix.add_mul]

theorem localTorusExt_sub (M N : ChartMat K) :
    localTorusExt (M - N) = localTorusExt M - localTorusExt N := by
  simp only [localTorusExt, Matrix.mul_sub, Matrix.sub_mul]

theorem localTorusExt_smul (r : ℝ) (M : ChartMat K) :
    localTorusExt (r • M) = r • localTorusExt M := by
  simp only [localTorusExt, Matrix.mul_smul, Matrix.smul_mul]

theorem localTorusExt_zero : localTorusExt (0 : ChartMat K) = 0 := by
  simp [localTorusExt]

theorem localTorusExt_mul (M N : ChartMat K) :
    localTorusExt (M * N) = localTorusExt M * localTorusExt N := by
  simp only [localTorusExt, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (localEmb K) (localEmb K)ᵀ, localEmb_mul_transpose, Matrix.one_mul]

theorem localTorusExt_one :
    localTorusExt (1 : ChartMat K) = Matrix.diagonal (localIndVal K) := by
  rw [localTorusExt, Matrix.mul_one, transpose_localEmb_mul]

theorem localTorusExt_pow (M : ChartMat K) (n : ℕ) :
    localTorusExt (M ^ (n + 1)) = localTorusExt M ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, localTorusExt_mul, ih, ← pow_succ]

theorem trace_localTorusExt (M : ChartMat K) : (localTorusExt M).trace = M.trace := by
  rw [localTorusExt, Matrix.trace_mul_cycle, localEmb_mul_transpose, Matrix.one_mul]

theorem localRestrict_eq_submatrix (X : Matrix Kˣ Kˣ ℝ) :
    localRestrict X = X.submatrix localToUnit localToUnit := by
  ext a b
  simp only [localEmb, localRestrict, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.submatrix_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq]

/-- Zero extension of a restriction is the compression by the indicator of `D`. -/
theorem localTorusExt_localRestrict (X : Matrix Kˣ Kˣ ℝ) :
    localTorusExt (localRestrict X) =
      localTorusExt (1 : ChartMat K) * X * localTorusExt (1 : ChartMat K) := by
  simp only [localTorusExt, localRestrict, Matrix.mul_one, Matrix.mul_assoc]

theorem localRestrict_localTorusExt (M : ChartMat K) : localRestrict (localTorusExt M) = M := by
  simp only [localRestrict, localTorusExt, ← Matrix.mul_assoc]
  rw [localEmb_mul_transpose, Matrix.one_mul, Matrix.mul_assoc, localEmb_mul_transpose,
    Matrix.mul_one]

/-- `Eᵀ` is an isometry: `‖Eᵀ w‖² = ‖w‖²`. -/
theorem dotProduct_transpose_localEmb_mulVec (w : Spectral.localSet K → ℝ) :
    ((localEmb K)ᵀ *ᵥ w) ⬝ᵥ ((localEmb K)ᵀ *ᵥ w) = w ⬝ᵥ w := by
  conv_lhs => arg 1; rw [Matrix.mulVec_transpose]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, localEmb_mul_transpose,
    Matrix.one_mulVec]

theorem dotProduct_localEmb_mulVec_le (v : Kˣ → ℝ) :
    (localEmb K *ᵥ v) ⬝ᵥ (localEmb K *ᵥ v) ≤ v ⬝ᵥ v := by
  simp only [dotProduct, localEmb_mulVec_apply]
  have h := Finset.sum_image (f := fun x : Kˣ => v x * v x) (s := Finset.univ)
    (fun a _ b _ hab => localToUnit_injective hab)
  rw [← h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun x _ _ => mul_self_nonneg (v x)

/-- Zero extension preserves operator-norm bounds. -/
theorem matOpNormLe_localTorusExt {M : ChartMat K} {c : ℝ} (hM : Quartet.matOpNormLe M c) :
    Quartet.matOpNormLe (localTorusExt M) c := by
  refine ⟨hM.1, fun v => ?_⟩
  rw [localTorusExt, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    dotProduct_transpose_localEmb_mulVec, ← Matrix.mulVec_mulVec]
  exact (hM.2 _).trans (mul_le_mul_of_nonneg_left (dotProduct_localEmb_mulVec_le v)
    (sq_nonneg c))

/-- Restriction preserves operator-norm bounds. -/
theorem matOpNormLe_localRestrict {X : Matrix Kˣ Kˣ ℝ} {c : ℝ} (hX : Quartet.matOpNormLe X c) :
    Quartet.matOpNormLe (localRestrict X) c := by
  rw [localRestrict_eq_submatrix]
  exact Quartet.matOpNormLe_submatrix hX localToUnit localToUnit_injective

theorem matOpNormLe_mono {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {c c' : ℝ}
    (h : Quartet.matOpNormLe A c) (hc : c ≤ c') : Quartet.matOpNormLe A c' := by
  refine ⟨h.1.trans hc, fun v => (h.2 v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hc 2) (Quartet.dotProduct_self_nonneg v)

theorem matOpNormLe_zero {ι : Type*} [Fintype ι] : Quartet.matOpNormLe (0 : Matrix ι ι ℝ) 0 :=
  ⟨le_rfl, fun v => by simp⟩

end LocalExtension

/-! ## Section 2: the local projector `D₊` and the exact puncture identity -/

section LocalProjector

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The full-torus mask average `D₊ = (1/4)(1 + d₀ + d₁ + d₀ d₁)`, the indicator of `D` away
from the puncture `x = 1`. -/
def torusLocalProj (K : Type) [Field K] [Fintype K] [DecidableEq K] : Matrix Kˣ Kˣ ℝ :=
  (1 / 4 : ℝ) • (1 + maskMat K true false + maskMat K false true + maskMat K true true)

theorem evalCombo_dPlusCombo_eq_torusLocalProj (hq : Fintype.card K % 4 = 1) :
    evalCombo K hq dPlusCombo = torusLocalProj K := by
  simp only [evalCombo, dPlusCombo, evalLin_cons, evalLin_nil, add_zero, evalOpenPath_nil,
    evalOpenPath_singleton, evalOpenLetter, evalDetLetter, torusLocalProj, smul_add, add_assoc]

theorem torusLocalProj_eq_diagonal (hq : Fintype.card K % 4 = 1) :
    torusLocalProj K = Matrix.diagonal (dPlusVal K) := by
  rw [← evalCombo_dPlusCombo_eq_torusLocalProj hq, evalCombo_dPlusCombo]

theorem one_not_mem_localSet : (1 : K) ∉ Spectral.localSet K := fun h =>
  (ne_zero_ne_one_of_mem_localSet h).2 rfl

/-- Pointwise puncture identity: `D₊(x) - 1_D(x)` is `1/2` at `x = 1` and `0` elsewhere. -/
theorem dPlusVal_sub_localIndVal (hq : Fintype.card K % 4 = 1) (x : Kˣ) :
    dPlusVal K x - localIndVal K x = if x = 1 then 1 / 2 else 0 := by
  by_cases hx1 : x = 1
  · subst hx1
    simp only [dPlusVal, localIndVal, Units.val_one, one_not_mem_localSet, ↓reduceIte,
      sub_self, quadraticChar_zero, map_one]
    norm_num
  · simp only [hx1, ↓reduceIte]
    have hx1' : (x : K) ≠ 1 := fun h => hx1 (Units.ext h)
    have hsub : (1 : K) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1')
    unfold dPlusVal localIndVal
    simp only [mem_localSet_iff, Paley.Basic.quadraticChar_sub_comm hq (x : K) 1]
    rcases quadraticChar_dichotomy (F := K) x.ne_zero with h | h <;>
      rcases quadraticChar_dichotomy (F := K) hsub with h' | h' <;>
      norm_num [h, h']

theorem localIndVal_one : localIndVal K 1 = 0 := by
  simp [localIndVal, one_not_mem_localSet]

theorem unitPunct_eq_diagonal :
    unitPunct K = Matrix.diagonal fun x => if x = 1 then (1 : ℝ) else 0 := by
  ext x y
  simp only [unitPunct, Matrix.vecMulVec_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; by_cases hx : x = 1 <;> simp [hx]
  · simp only [hxy, ↓reduceIte]
    by_cases hx : x = 1
    · have hy : y ≠ 1 := fun hy => hxy (hx.trans hy.symm)
      simp [hy]
    · simp [hx]

/-- **Exact puncture identity**: `D₊ - Eᵀ E = (1/2) E₁₁`. -/
theorem torusLocalProj_sub_localTorusExt_one (hq : Fintype.card K % 4 = 1) :
    torusLocalProj K - localTorusExt (1 : ChartMat K) = (1 / 2 : ℝ) • unitPunct K := by
  rw [torusLocalProj_eq_diagonal hq, localTorusExt_one, unitPunct_eq_diagonal,
    Matrix.diagonal_sub, ← Matrix.diagonal_smul]
  congr 1
  funext x
  rw [dPlusVal_sub_localIndVal hq]
  split_ifs with h <;> simp [h]

theorem remBound_smul {ι : Type*} [Fintype ι] {R : Matrix ι ι ℝ} {W : ℝ}
    (hR : RemBound R W) (c : ℝ) : RemBound (c • R) (|c| * W) := by
  classical
  have h := hR.mul_left (by simpa using Quartet.matOpNormLe_smul (Quartet.matOpNormLe_one) c)
  simpa [Matrix.smul_mul] using h

theorem remBound_torusLocalProj_sub (hq : Fintype.card K % 4 = 1) :
    RemBound (torusLocalProj K - localTorusExt (1 : ChartMat K)) (1 / 2) := by
  rw [torusLocalProj_sub_localTorusExt_one hq]
  simpa using remBound_smul remBound_unitPunct (1 / 2 : ℝ)

theorem remBound_localTorusExt_one_sub (hq : Fintype.card K % 4 = 1) :
    RemBound (localTorusExt (1 : ChartMat K) - torusLocalProj K) (1 / 2) := by
  have h := (remBound_torusLocalProj_sub hq).neg
  rwa [neg_sub] at h

theorem matOpNormLe_torusLocalProj (hq : Fintype.card K % 4 = 1) :
    Quartet.matOpNormLe (torusLocalProj K) 1 := by
  rw [torusLocalProj_eq_diagonal hq]
  refine Quartet.matOpNormLe_diagonal zero_le_one fun x => ?_
  have h := dPlusVal_sub_localIndVal hq x
  have h' : dPlusVal K x = localIndVal K x + (if x = 1 then 1 / 2 else 0) := by linarith
  rw [h']
  by_cases hx : x = 1
  · subst hx; rw [localIndVal_one]; norm_num
  · simp only [hx, ↓reduceIte]; unfold localIndVal; split_ifs <;> norm_num

theorem matOpNormLe_localTorusExt_one : Quartet.matOpNormLe (localTorusExt (1 : ChartMat K)) 1 :=
  matOpNormLe_localTorusExt Quartet.matOpNormLe_one

end LocalProjector

/-! ## Section 3: approximate open-path lifts and their algebra -/

section LocalLifts

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- An approximate lift of a chart matrix `M`: the zero extension of `M` equals `evalCombo L`
up to a low-rank remainder of weight at most `R`, and `‖evalCombo L‖ ≤ a`. -/
def LocalOpenLift (hq : Fintype.card K % 4 = 1) (M : ChartMat K) (L : OpenCombo) (R a : ℝ) :
    Prop :=
  RemBound (localTorusExt M - evalCombo K hq L) R ∧ Quartet.matOpNormLe (evalCombo K hq L) a

variable {hq : Fintype.card K % 4 = 1}

theorem LocalOpenLift.mono {M : ChartMat K} {L : OpenCombo} {R R' a a' : ℝ}
    (h : LocalOpenLift hq M L R a) (hR : R ≤ R') (ha : a ≤ a') : LocalOpenLift hq M L R' a' :=
  ⟨h.1.mono hR, matOpNormLe_mono h.2 ha⟩

theorem LocalOpenLift.add {M N : ChartMat K} {L L' : OpenCombo} {R R' a a' : ℝ}
    (hM : LocalOpenLift hq M L R a) (hN : LocalOpenLift hq N L' R' a') :
    LocalOpenLift hq (M + N) (L ++ L') (R + R') (a + a') := by
  refine ⟨?_, ?_⟩
  · have h := hM.1.add hN.1
    rwa [localTorusExt_add, evalCombo_append, show ∀ A B C D : Matrix Kˣ Kˣ ℝ,
      A + B - (C + D) = (A - C) + (B - D) from fun A B C D => by abel]
  · rw [evalCombo_append]
    exact Quartet.matOpNormLe_add hM.2 hN.2

theorem LocalOpenLift.smul {M : ChartMat K} {L : OpenCombo} {R a : ℝ}
    (hM : LocalOpenLift hq M L R a) (r : ℝ) :
    LocalOpenLift hq (r • M) (scaleCombo r L) (|r| * R) (|r| * a) := by
  refine ⟨?_, ?_⟩
  · rw [localTorusExt_smul, evalCombo_scaleCombo, ← smul_sub]
    exact remBound_smul hM.1 r
  · rw [evalCombo_scaleCombo]
    exact Quartet.matOpNormLe_smul hM.2 r

theorem LocalOpenLift.sub {M N : ChartMat K} {L L' : OpenCombo} {R R' a a' : ℝ}
    (hM : LocalOpenLift hq M L R a) (hN : LocalOpenLift hq N L' R' a') :
    LocalOpenLift hq (M - N) (L ++ scaleCombo (-1) L') (R + R') (a + a') := by
  have h := hM.add (hN.smul (-1))
  rw [abs_neg, abs_one, one_mul, one_mul, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

/-- **Product rule**: if `M` lifts with remainder `R` and `N` lifts with remainder `R'`, then
`M N` lifts to the concatenation product with remainder `R ‖N‖ + ‖L‖ R'`. -/
theorem LocalOpenLift.mul {M N : ChartMat K} {L L' : OpenCombo} {R R' a a' n : ℝ}
    (hM : LocalOpenLift hq M L R a) (hN : LocalOpenLift hq N L' R' a')
    (hNn : Quartet.matOpNormLe N n) :
    LocalOpenLift hq (M * N) (comboMul L L') (R * n + a * R') (a * a') := by
  refine ⟨?_, ?_⟩
  · have h := (hM.1.mul_right (matOpNormLe_localTorusExt hNn)).add (hN.1.mul_left hM.2)
    rw [localTorusExt_mul, evalCombo_comboMul]
    convert h using 1
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  · rw [evalCombo_comboMul]
    exact Quartet.matOpNormLe_mul hM.2 hN.2

/-- An exact lift: zero remainder. -/
theorem localOpenLift_of_eq {M : ChartMat K} {L : OpenCombo} {a : ℝ}
    (h : localTorusExt M = evalCombo K hq L) (ha : Quartet.matOpNormLe (evalCombo K hq L) a) :
    LocalOpenLift hq M L 0 a :=
  ⟨by rw [h, sub_self]; exact remBound_zero, ha⟩

/-- A pure remainder: the empty combination. -/
theorem localOpenLift_nil {M : ChartMat K} {R : ℝ} (h : RemBound (localTorusExt M) R) :
    LocalOpenLift hq M [] R 0 :=
  ⟨by simpa using h, by simpa using (matOpNormLe_zero (ι := Kˣ))⟩

/-- The identity of the chart lifts to `D₊` with remainder `1/2` (the puncture `x = 1`). -/
theorem localOpenLift_one (hq : Fintype.card K % 4 = 1) :
    LocalOpenLift hq (1 : ChartMat K) dPlusCombo (1 / 2) 1 := by
  refine ⟨?_, ?_⟩
  · rw [evalCombo_dPlusCombo_eq_torusLocalProj hq]
    exact remBound_localTorusExt_one_sub hq
  · rw [evalCombo_dPlusCombo_eq_torusLocalProj hq]
    exact matOpNormLe_torusLocalProj hq

theorem localOpenLift_algebraMap (hq : Fintype.card K % 4 = 1) (r : ℝ) :
    LocalOpenLift hq (algebraMap ℝ (ChartMat K) r) (scaleCombo r dPlusCombo) (|r| * (1 / 2))
      (|r| * 1) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (localOpenLift_one hq).smul r

/-- **Compression lift**: the restriction of any full-torus operator `X` given exactly by a
combination `LX` lifts to `D₊ LX D₊`, with remainder at most `‖X‖`. -/
theorem localOpenLift_localRestrict (hq : Fintype.card K % 4 = 1) {LX : OpenCombo}
    {X : Matrix Kˣ Kˣ ℝ} {x : ℝ} (hX : evalCombo K hq LX = X) (hx : Quartet.matOpNormLe X x) :
    LocalOpenLift hq (localRestrict X) (comboMul (comboMul dPlusCombo LX) dPlusCombo) x x := by
  have hD := matOpNormLe_torusLocalProj hq
  have hP := matOpNormLe_localTorusExt_one (K := K)
  have hR := remBound_localTorusExt_one_sub hq
  rw [LocalOpenLift, evalCombo_comboMul, evalCombo_comboMul, hX,
    evalCombo_dPlusCombo_eq_torusLocalProj hq, localTorusExt_localRestrict]
  set P := localTorusExt (1 : ChartMat K)
  set D := torusLocalProj K
  refine ⟨?_, ?_⟩
  · have heq : P * X * P - D * X * D = (P - D) * X * P + D * X * (P - D) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [heq]
    have h1 := (hR.mul_right hx).mul_right hP
    have h2 := hR.mul_left (Quartet.matOpNormLe_mul hD hx)
    refine (h1.add h2).mono (le_of_eq ?_)
    ring
  · simpa using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul hD hx) hD

end LocalLifts

/-! ## Section 4: lifts of the chart generators `X`, `U_{d-1}(V/2)` and `B₀` -/

section Generators

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Polynomial.Chebyshev

/-- The full-torus vertex potential at a point of `D` is the chart vertex potential. -/
theorem torusVertexV_localToUnit (x : Spectral.localSet K) :
    torusVertexV K (localToUnit x) = Quartet.vertexV K x := rfl

/-- The chart edge operator is the restriction of the full-torus conference step:
`X = E U Eᵀ`, with no sign or scale change. -/
theorem localX_eq_localRestrict : Spectral.localX K = localRestrict (confTorusOp K) := by
  rw [localRestrict_eq_submatrix]
  ext x y
  rfl

/-- `Eᵀ X E = (Eᵀ E) U (Eᵀ E)` exactly. -/
theorem localTorusExt_localX :
    localTorusExt (Spectral.localX K) =
      localTorusExt (1 : ChartMat K) * confTorusOp K * localTorusExt (1 : ChartMat K) := by
  rw [localX_eq_localRestrict, localTorusExt_localRestrict]

theorem evalCombo_confCombo (hq : Fintype.card K % 4 = 1) :
    evalCombo K hq confCombo = confTorusOp K := by
  simp [evalCombo, confCombo, evalOpenPath_singleton, evalOpenLetter, evalDetLetter]

/-- The combination `D₊ [U] D₊`. -/
def localXCombo : OpenCombo := comboMul (comboMul dPlusCombo confCombo) dPlusCombo

/-- `X` lifts to `D₊ [U] D₊` with remainder at most `1`. -/
theorem localOpenLift_localX (hq : Fintype.card K % 4 = 1) :
    LocalOpenLift hq (Spectral.localX K) localXCombo 1 1 := by
  rw [localX_eq_localRestrict]
  exact localOpenLift_localRestrict hq (evalCombo_confCombo hq) (matOpNormLe_confTorusOp hq)

/-- Every vertex letter `f(V)` on the chart is the restriction of `f(V)` on the full torus. -/
theorem diagF_eq_localRestrict (f : ℝ → ℝ) :
    diagF K f = localRestrict (Matrix.diagonal fun x => f (torusVertexV K x)) := by
  rw [localRestrict_eq_submatrix]
  ext a b
  simp only [diagF, Matrix.submatrix_apply, Matrix.diagonal_apply, localToUnit_injective.eq_iff]
  rfl

/-- The Chebyshev vertex letter `U_{d-1}(V/2)` on the chart. -/
def chartCheb (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) : ChartMat K :=
  diagF K fun t => (U ℝ ((d - 1 : ℕ) : ℤ)).eval (t / 2)

theorem chartCheb_eq_localRestrict (d : ℕ) : chartCheb K d = localRestrict (ordinaryOp K d) := by
  rw [chartCheb, diagF_eq_localRestrict]
  rfl

theorem chartCheb_one : chartCheb K 1 = 1 := by
  simp [chartCheb, diagF]

/-- At `d = 1`: `Eᵀ E = D₊ - (1/2) E₁₁`. -/
theorem localTorusExt_chartCheb_one (hq : Fintype.card K % 4 = 1) :
    localTorusExt (chartCheb K 1) = torusLocalProj K - (1 / 2 : ℝ) • unitPunct K := by
  rw [chartCheb_one, ← torusLocalProj_sub_localTorusExt_one hq, sub_sub_cancel]

theorem matOpNormLe_chartCheb (hv : ∀ x : Kˣ, |torusVertexV K x| ≤ 2) (d : ℕ) :
    Quartet.matOpNormLe (chartCheb K d) ((max d 1 : ℕ) : ℝ) := by
  rw [chartCheb_eq_localRestrict]
  exact matOpNormLe_localRestrict (matOpNormLe_ordinaryOp hv d)

/-- The single ordinary insertion `[U_{d-1}(V/2)]`. -/
def ordCombo (d : ℕ) : OpenCombo := [(1, [.ordinary d])]

theorem evalCombo_ordCombo (hq : Fintype.card K % 4 = 1) (d : ℕ) :
    evalCombo K hq (ordCombo d) = ordinaryOp K d := by
  simp [evalCombo, ordCombo, evalOpenPath_singleton, evalOpenLetter]

/-- The combination `D₊ [U_{d-1}(V/2)] D₊`. -/
def chartChebCombo (d : ℕ) : OpenCombo := comboMul (comboMul dPlusCombo (ordCombo d)) dPlusCombo

/-- `U_{d-1}(V/2)` lifts to `D₊ [.ordinary d] D₊` with remainder at most `max d 1`. -/
theorem localOpenLift_chartCheb (hq : Fintype.card K % 4 = 1)
    (hv : ∀ x : Kˣ, |torusVertexV K x| ≤ 2) (d : ℕ) :
    LocalOpenLift hq (chartCheb K d) (chartChebCombo d) ((max d 1 : ℕ) : ℝ)
      ((max d 1 : ℕ) : ℝ) := by
  rw [chartCheb_eq_localRestrict]
  exact localOpenLift_localRestrict hq (evalCombo_ordCombo hq d) (matOpNormLe_ordinaryOp hv d)

/-- The all-ones chart matrix `J`. -/
def chartOnes (K : Type) [Field K] [Fintype K] [DecidableEq K] : ChartMat K :=
  Matrix.of fun _ _ => 1

/-- `Eᵀ J E` is rank one with weight `|D|`. -/
theorem remBound_localTorusExt_chartOnes :
    RemBound (localTorusExt (chartOnes K)) (Fintype.card (Spectral.localSet K)) := by
  have hJ : chartOnes K = Matrix.vecMulVec 1 1 := by
    ext a b
    simp [chartOnes, Matrix.vecMulVec_apply]
  have hext : localTorusExt (chartOnes K) =
      Matrix.vecMulVec ((localEmb K)ᵀ *ᵥ 1) ((localEmb K)ᵀ *ᵥ 1) := by
    rw [localTorusExt, hJ, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose]
  have hn : vecNorm ((localEmb K)ᵀ *ᵥ (1 : Spectral.localSet K → ℝ)) *
      vecNorm ((localEmb K)ᵀ *ᵥ (1 : Spectral.localSet K → ℝ)) =
        Fintype.card (Spectral.localSet K) := by
    rw [vecNorm, Real.mul_self_sqrt (Quartet.dotProduct_self_nonneg _),
      dotProduct_transpose_localEmb_mulVec]
    simp [dotProduct]
  rw [hext, ← hn]
  exact remBound_vecMulVec _ _

/-- `eq:corner` on the chart (exact): `B₀ = X² + (-1/4 + 3/(4q)) 1 + (3/(2q)) J`. -/
theorem opB0_eq_localX_sq (hq : Fintype.card K % 4 = 1) :
    Quartet.opB0 K = Spectral.localX K * Spectral.localX K +
      (-(1 / 4) + 3 / (4 * Fintype.card K : ℝ)) • (1 : ChartMat K) +
      (3 / (2 * Fintype.card K : ℝ)) • chartOnes K := by
  have h := Paley.FreeProb.opB0_sub_centered_sq hq
  rw [sub_eq_iff_eq_add] at h
  rw [h, sq, chartOnes]
  module

/-- The full-torus combination for `B₀`: `(D₊[U]D₊)² + (-1/4 + 3/(4q)) D₊`. -/
def opB0Combo (K : Type) [Field K] [Fintype K] [DecidableEq K] : OpenCombo :=
  comboMul localXCombo localXCombo ++
    scaleCombo (-(1 / 4) + 3 / (4 * Fintype.card K : ℝ)) dPlusCombo

/-- `B₀` lifts to `opB0Combo` with remainder at most `5/2`. -/
theorem localOpenLift_opB0 (hq : Fintype.card K % 4 = 1) :
    LocalOpenLift hq (Quartet.opB0 K) (opB0Combo K) (5 / 2) (5 / 4) := by
  set c₁ : ℝ := -(1 / 4) + 3 / (4 * Fintype.card K : ℝ) with hc₁
  set c₂ : ℝ := 3 / (2 * Fintype.card K : ℝ) with hc₂
  have hX := localOpenLift_localX hq
  have hXX := hX.mul hX (Quartet.matOpNormLe_localX hq)
  have h1 := (localOpenLift_one hq).smul c₁
  have hJ : LocalOpenLift hq (c₂ • chartOnes K) [] (|c₂| * Fintype.card (Spectral.localSet K))
      0 := by
    refine localOpenLift_nil ?_
    rw [localTorusExt_smul]
    exact remBound_smul remBound_localTorusExt_chartOnes c₂
  have h := (hXX.add h1).add hJ
  rw [List.append_nil, ← opB0_eq_localX_sq hq] at h
  have h5 := Paley.Basic.card_ge_five_of_card_mod_four hq
  have hq5 : (5 : ℝ) ≤ Fintype.card K := by exact_mod_cast h5
  have hD : 4 * ((Spectral.localSet K).card : ℝ) + 5 = Fintype.card K := by
    have h4 := Spectral.four_mul_card_localSet hq
    exact_mod_cast (show 4 * (Spectral.localSet K).card + 5 = Fintype.card K by omega)
  have hc₁a : |c₁| ≤ 1 / 4 := by
    have h0 : 0 < 3 / (4 * Fintype.card K : ℝ) := by positivity
    have h1' : 3 / (4 * Fintype.card K : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [abs_le]; constructor <;> linarith
  have hc₂a : |c₂| * Fintype.card (Spectral.localSet K) ≤ 3 / 8 := by
    rw [Fintype.card_coe, abs_of_nonneg (by positivity), hc₂, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine h.mono ?_ ?_
  · nlinarith [abs_nonneg c₁]
  · nlinarith [abs_nonneg c₁]

/-- The marked letter at `β = 0` is `B₀`. -/
theorem opBb_zero : Quartet.opBb K 0 = Quartet.opB0 K := by
  simp [Quartet.opBb]

end Generators

/-! ## Section 5: the exact trace bridge -/

section TraceBridge

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- `τ_D(M) = (|Kˣ| / |D|) · tr(Eᵀ M E) / |Kˣ|` for every chart matrix `M`. -/
theorem normTrace_eq_mul_localTorusExt (M : ChartMat K) :
    normTrace M = ((Fintype.card Kˣ : ℝ) / ((Spectral.localSet K).card : ℝ)) *
      ((localTorusExt M).trace / (Fintype.card Kˣ : ℝ)) := by
  have hU : (Fintype.card Kˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [normTrace, trace_localTorusExt, Fintype.card_coe, div_mul_div_comm,
    mul_comm (Fintype.card Kˣ : ℝ), mul_div_mul_right _ _ hU]

/-- Over `ZMod p` the factor is `torusFactor p = 4 (p - 1) / (p - 5) ≤ 6` (`p ≥ 13`). -/
theorem normTrace_eq_torusFactor_mul {p : ℕ} [Fact p.Prime] (M : ChartMat (ZMod p)) :
    normTrace M = torusFactor p * ((localTorusExt M).trace / (Fintype.card (ZMod p)ˣ : ℝ)) :=
  normTrace_eq_mul_localTorusExt M

/-- For a lifted chart matrix, the chart trace is `torusFactor p` times the matching combination
of `openPathNormTrace` values, up to `torusFactor p · R / (p - 1)`. -/
theorem abs_normTrace_sub_evalLin_le {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {M : ChartMat (ZMod p)} {L : OpenCombo} {R a : ℝ}
    (h : LocalOpenLift (Row5SineDiagonalization.card_zmod_mod_four p hp) M L R a) :
    |normTrace M - torusFactor p *
        evalLin (openPathNormTrace (ZMod p) (Row5SineDiagonalization.card_zmod_mod_four p hp)) L| ≤
      torusFactor p * (R / ((p : ℝ) - 1)) := by
  have hcard : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [card_units_eq_sub_one, ZMod.card]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    rw [← hcard]; exact Nat.cast_pos.mpr Fintype.card_pos
  rw [normTrace_eq_torusFactor_mul, ← trace_evalCombo_div, ← mul_sub, ← sub_div,
    ← Matrix.trace_sub, abs_mul, abs_of_nonneg torusFactor_nonneg, hcard, abs_div,
    abs_of_pos hp1]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h.1.abs_trace_le hp1.le)
    torusFactor_nonneg

/-- **Chart traces from `thm:open`.** Under `OpenWordCancellationStmt`, every chart matrix that
lifts to admissible open paths of `l¹` weight `≤ W` and complexity `≤ Lc`, with remainder `R`,
has `|τ_D(M)| ≤ 6 (W C C_Q^{Lc} / √p + R / (p - 1))`. -/
theorem abs_normTrace_le_of_openWord (hopen : Rows6To23.OpenWordCancellationStmt) :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ (M : ChartMat (ZMod p)) (L : OpenCombo) (R a W : ℝ) (Lc : ℕ),
        LocalOpenLift (Row5SineDiagonalization.card_zmod_mod_four p hp) M L R a →
        ComboBound AdmissibleOpenPath L W Lc →
        |normTrace M| ≤ 6 * (W * (C * C_Q ^ Lc / Real.sqrt p) + R / ((p : ℝ) - 1)) := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := hopen
  refine ⟨C, C_Q, hC, hCQ, fun p _ hp hp13 M L R a W Lc hM hB => ?_⟩
  set hq := Row5SineDiagonalization.card_zmod_mod_four p hp
  have hchar : 3 < ringChar (ZMod p) := by rw [ZMod.ringChar_zmod_n]; omega
  have hterm : ∀ t ∈ L, |openPathNormTrace (ZMod p) hq t.2| ≤ C * C_Q ^ Lc / Real.sqrt p := by
    intro t ht
    have h := hall t.2 (hB.2 t ht).1 (ZMod p) hq hchar
    rw [ZMod.card] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hCQ (hB.2 t ht).2) hC.le) (Real.sqrt_nonneg _))
  have hE := abs_evalLin_le _ L _ hterm
  have hdiff := abs_normTrace_sub_evalLin_le hp hM
  have hR : 0 ≤ R := hM.1.nonneg
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (13 : ℝ) ≤ p := by exact_mod_cast hp13
    linarith
  have hBnn : 0 ≤ C * C_Q ^ Lc / Real.sqrt p := by positivity
  have hf6 := torusFactor_le_six hp hp13
  have hf0 := torusFactor_nonneg (p := p)
  have hWB : l1Weight L * (C * C_Q ^ Lc / Real.sqrt p) ≤ W * (C * C_Q ^ Lc / Real.sqrt p) :=
    mul_le_mul_of_nonneg_right hB.1 hBnn
  have hmain : |normTrace M| ≤ torusFactor p *
      (W * (C * C_Q ^ Lc / Real.sqrt p) + R / ((p : ℝ) - 1)) := by
    have h1 := abs_sub_abs_le_abs_sub (normTrace M) (torusFactor p * evalLin
      (openPathNormTrace (ZMod p) hq) L)
    rw [abs_mul, abs_of_nonneg hf0] at h1
    have h2 : torusFactor p * |evalLin (openPathNormTrace (ZMod p) hq) L| ≤
        torusFactor p * (W * (C * C_Q ^ Lc / Real.sqrt p)) :=
      mul_le_mul_of_nonneg_left (hE.trans hWB) hf0
    nlinarith
  refine hmain.trans (mul_le_mul_of_nonneg_right hf6 ?_)
  have hW : 0 ≤ W := (l1Weight_nonneg L).trans hB.1
  positivity

end TraceBridge

/-! ## Section 6: single-insertion chart words and `thm:open` -/

section SingleInsertion

/-- An open path with exactly one ordinary insertion `U_{d-1}(V/2)`, `d ≥ 2`, and deterministic
letters elsewhere. -/
def IsSingleOrdinaryPath (w : OpenPath) : Prop :=
  ∃ g₁ g₂ : OpenPath, ∃ d : ℕ, 2 ≤ d ∧ IsDetPath g₁ ∧ IsDetPath g₂ ∧
    w = g₁ ++ OpenLetter.ordinary d :: g₂

theorem IsSingleOrdinaryPath.det_append {u v : OpenPath} (hu : IsDetPath u)
    (hv : IsSingleOrdinaryPath v) : IsSingleOrdinaryPath (u ++ v) := by
  obtain ⟨g₁, g₂, d, hd, h1, h2, rfl⟩ := hv
  exact ⟨u ++ g₁, g₂, d, hd, isDetPath_append hu h1, h2, by simp⟩

theorem IsSingleOrdinaryPath.append_det {u v : OpenPath} (hu : IsSingleOrdinaryPath u)
    (hv : IsDetPath v) : IsSingleOrdinaryPath (u ++ v) := by
  obtain ⟨g₁, g₂, d, hd, h1, h2, rfl⟩ := hu
  exact ⟨g₁, g₂ ++ v, d, hd, h1, isDetPath_append h2 hv, by simp⟩

private theorem admissibleFrom_detPath_append {g : OpenPath} (hg : IsDetPath g) :
    ∀ (prev : Option Bool) (gap : List DetLetter) (rest : OpenPath),
      (∀ gap' : List DetLetter, AdmissibleFrom prev gap' rest) →
        AdmissibleFrom prev gap (g ++ rest) := by
  induction g with
  | nil => exact fun prev gap rest h => h gap
  | cons s g ih =>
    intro prev gap rest h
    obtain ⟨l, rfl⟩ := hg s List.mem_cons_self
    exact ih (fun t ht => hg t (List.mem_cons_of_mem _ ht)) prev (gap ++ [l]) rest h

/-- A single ordinary insertion between deterministic words is admissible. -/
theorem IsSingleOrdinaryPath.admissible {w : OpenPath} (hw : IsSingleOrdinaryPath w) :
    AdmissibleOpenPath w := by
  obtain ⟨g₁, g₂, d, hd, h1, h2, rfl⟩ := hw
  refine ⟨⟨.ordinary d, by simp, rfl⟩, ?_⟩
  refine admissibleFrom_detPath_append h1 none [] _ fun gap' => ?_
  refine ⟨hd, fun h => absurd h (by simp), ?_⟩
  simpa using admissibleFrom_detPath_append h2 (some true) [] [] fun _ => trivial

theorem comboBound_weaken {P Q : OpenPath → Prop} (hPQ : ∀ w, P w → Q w) {L : OpenCombo}
    {W : ℝ} {Lc : ℕ} (h : ComboBound P L W Lc) : ComboBound Q L W Lc :=
  ⟨h.1, fun t ht => ⟨hPQ _ (h.2 t ht).1, (h.2 t ht).2⟩⟩

theorem comboBound_confCombo : ComboBound IsDetPath confCombo 1 1 := by
  refine ⟨by norm_num [confCombo, l1Weight], fun t ht => ?_⟩
  simp only [confCombo, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  exact ⟨isDetPath_singleton _, by simp [wordComplexity, OpenLetter.complexity]⟩

theorem comboBound_ordCombo {d : ℕ} (hd : 2 ≤ d) :
    ComboBound IsSingleOrdinaryPath (ordCombo d) 1 d := by
  refine ⟨by norm_num [ordCombo, l1Weight], fun t ht => ?_⟩
  simp only [ordCombo, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  exact ⟨⟨[], [], d, hd, isDetPath_nil, isDetPath_nil, rfl⟩,
    by simp [wordComplexity, OpenLetter.complexity]⟩

private theorem detL : ∀ u v : OpenPath, IsDetPath u → IsDetPath v → IsDetPath (u ++ v) :=
  fun _ _ => isDetPath_append

private theorem detOrdL : ∀ u v : OpenPath, IsDetPath u → IsSingleOrdinaryPath v →
    IsSingleOrdinaryPath (u ++ v) := fun _ _ => IsSingleOrdinaryPath.det_append

private theorem ordDetL : ∀ u v : OpenPath, IsSingleOrdinaryPath u → IsDetPath v →
    IsSingleOrdinaryPath (u ++ v) := fun _ _ => IsSingleOrdinaryPath.append_det

/-- `D₊ [U] D₊`: deterministic, weight `1`, complexity `3`. -/
theorem comboBound_localXCombo : ComboBound IsDetPath localXCombo 1 3 := by
  have h := (comboBound_dPlusCombo.mul detL comboBound_confCombo).mul detL comboBound_dPlusCombo
  exact h.mono (by norm_num) (by omega)

/-- `D₊ [U_{d-1}(V/2)] D₊`: single ordinary insertion, weight `1`, complexity `d + 2`. -/
theorem comboBound_chartChebCombo {d : ℕ} (hd : 2 ≤ d) :
    ComboBound IsSingleOrdinaryPath (chartChebCombo d) 1 (d + 2) := by
  have h := (comboBound_dPlusCombo.mul detOrdL (comboBound_ordCombo hd)).mul ordDetL
    comboBound_dPlusCombo
  exact h.mono (by norm_num) (by omega)

/-- `X^k`: the combination `(D₊ [U] D₊)^k D₊`. -/
def localXPowCombo : ℕ → OpenCombo
  | 0 => dPlusCombo
  | k + 1 => comboMul localXCombo (localXPowCombo k)

theorem comboBound_localXPowCombo (k : ℕ) :
    ComboBound IsDetPath (localXPowCombo k) 1 (3 * k + 1) := by
  induction k with
  | zero => simpa [localXPowCombo] using comboBound_dPlusCombo
  | succ k ih =>
    have h := comboBound_localXCombo.mul detL ih
    exact h.mono (by norm_num) (by omega)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem matOpNormLe_localX_pow (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    Quartet.matOpNormLe (Spectral.localX K ^ k) 1 := by
  induction k with
  | zero => simpa using Quartet.matOpNormLe_one
  | succ k ih => simpa [pow_succ] using Quartet.matOpNormLe_mul ih (Quartet.matOpNormLe_localX hq)

/-- `X^k` lifts to deterministic paths with remainder at most `k + 1/2`. -/
theorem localOpenLift_localX_pow (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    LocalOpenLift hq (Spectral.localX K ^ k) (localXPowCombo k) (k + 1 / 2) 1 := by
  induction k with
  | zero => simpa [localXPowCombo] using localOpenLift_one hq
  | succ k ih =>
    have h := (localOpenLift_localX hq).mul ih (matOpNormLe_localX_pow hq k)
    rw [← pow_succ'] at h
    refine h.mono (le_of_eq ?_) (by norm_num)
    push_cast
    ring

/-- `X^k U_{d-1}(V/2)` lifts to single-ordinary paths with remainder at most
`(k + 3/2) max(d, 1)`. -/
theorem localOpenLift_localX_pow_mul_chartCheb (hq : Fintype.card K % 4 = 1)
    (hv : ∀ x : Kˣ, |torusVertexV K x| ≤ 2) (k d : ℕ) :
    LocalOpenLift hq (Spectral.localX K ^ k * chartCheb K d)
      (comboMul (localXPowCombo k) (chartChebCombo d))
      ((k + 3 / 2) * ((max d 1 : ℕ) : ℝ)) ((max d 1 : ℕ) : ℝ) := by
  have h := (localOpenLift_localX_pow hq k).mul (localOpenLift_chartCheb hq hv d)
    (matOpNormLe_chartCheb hv d)
  refine h.mono (le_of_eq ?_) (le_of_eq ?_) <;> ring

/-- **`thm:open` on the chart vertex letters.** Under `OpenWordCancellationStmt`,
`|τ_D(U_{d-1}(V/2))| ≤ 6 (C C_Q^{d+2} / √p + d / (p - 1))` on `D = localSet (ZMod p)`. -/
theorem abs_normTrace_chartCheb_le_of_openWord (hopen : Rows6To23.OpenWordCancellationStmt) :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → 13 ≤ p →
      ∀ d : ℕ, 2 ≤ d →
        |normTrace (chartCheb (ZMod p) d)| ≤
          6 * (C * C_Q ^ (d + 2) / Real.sqrt p + d / ((p : ℝ) - 1)) := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := abs_normTrace_le_of_openWord hopen
  refine ⟨C, C_Q, hC, hCQ, fun p _ hp hp13 d hd => ?_⟩
  have hmax : ((max d 1 : ℕ) : ℝ) = d := by rw [Nat.max_eq_left (by omega)]
  have h := hall p hp hp13 _ _ _ _ 1 (d + 2)
    (localOpenLift_chartCheb _ (torusVertexV_hasse_bound hp) d)
    (comboBound_weaken (fun _ hw => hw.admissible) (comboBound_chartChebCombo hd))
  rwa [hmax, one_mul] at h

/-- **`thm:open` on the single-insertion chart words `X^k U_{d-1}(V/2)`.** Under
`OpenWordCancellationStmt`, `|τ_D(X^k U_{d-1}(V/2))| ≤
6 (C C_Q^{3k + d + 3} / √p + (k + 3/2) d / (p - 1))`. -/
theorem abs_normTrace_localX_pow_mul_chartCheb_le_of_openWord
    (hopen : Rows6To23.OpenWordCancellationStmt) :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → 13 ≤ p →
      ∀ k d : ℕ, 2 ≤ d →
        |normTrace (Spectral.localX (ZMod p) ^ k * chartCheb (ZMod p) d)| ≤
          6 * (C * C_Q ^ (3 * k + d + 3) / Real.sqrt p + (k + 3 / 2) * d / ((p : ℝ) - 1)) := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := abs_normTrace_le_of_openWord hopen
  refine ⟨C, C_Q, hC, hCQ, fun p _ hp hp13 k d hd => ?_⟩
  have hmax : ((max d 1 : ℕ) : ℝ) = d := by rw [Nat.max_eq_left (by omega)]
  have hB := comboBound_weaken (fun _ hw => IsSingleOrdinaryPath.admissible hw)
    ((comboBound_localXPowCombo k).mul detOrdL (comboBound_chartChebCombo hd))
  have h := hall p hp hp13 _ _ _ _ _ _
    (localOpenLift_localX_pow_mul_chartCheb _ (torusVertexV_hasse_bound hp) k d) hB
  rw [hmax, one_mul, show 3 * k + 1 + (d + 2) = 3 * k + d + 3 by omega] at h
  simpa only [mul_div_assoc, one_mul] using h

end SingleInsertion

/-! ## Section 7: unconditional reduction of the chart vertex trace to three twisted traces -/

section TwistedReduction

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The mask-twisted single ordinary path `[d₀^{b₀} d₁^{b₁}, U_{d-1}(V/2)]`. -/
def maskOrdPath (b₀ b₁ : Bool) (d : ℕ) : OpenPath := [.det (.mask b₀ b₁), .ordinary d]

/-- `Eᵀ U_{d-1}(V/2) E = (Eᵀ E) · U_{d-1}(V/2)`: the compression of a diagonal operator. -/
theorem localTorusExt_chartCheb_eq (d : ℕ) :
    localTorusExt (chartCheb K d) = localTorusExt (1 : ChartMat K) * ordinaryOp K d := by
  rw [chartCheb_eq_localRestrict, localTorusExt_localRestrict, localTorusExt_one, ordinaryOp,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  unfold localIndVal
  split_ifs <;> ring

/-- `tr(D₊ U_{d-1}(V/2)) / |Kˣ|` is the average of the four mask-twisted ordinary traces. -/
theorem trace_torusLocalProj_mul_ordinaryOp_div (hq : Fintype.card K % 4 = 1) (d : ℕ) :
    (torusLocalProj K * ordinaryOp K d).trace / (Fintype.card Kˣ : ℝ) =
      (1 / 4) * (openPathNormTrace K hq [.ordinary d] +
        openPathNormTrace K hq (maskOrdPath true false d) +
        openPathNormTrace K hq (maskOrdPath false true d) +
        openPathNormTrace K hq (maskOrdPath true true d)) := by
  rw [← evalCombo_dPlusCombo_eq_torusLocalProj hq, ← evalCombo_ordCombo hq,
    ← evalCombo_comboMul, trace_evalCombo_div]
  simp [comboMul, dPlusCombo, ordCombo, maskOrdPath]
  ring

/-- **Exact decomposition of the chart vertex trace.** With `τ_T = openPathNormTrace` on `Kˣ`,
`τ_D(U_{d-1}(V/2)) = (|Kˣ| / |D|) ((1/4) ∑_{masks} τ_T([mask, U_{d-1}]) - (1/2) e / |Kˣ|)`,
where `e = U_{d-1}(V(1)/2)` is the puncture term. -/
theorem normTrace_chartCheb_eq (hq : Fintype.card K % 4 = 1) (d : ℕ) :
    normTrace (chartCheb K d) =
      ((Fintype.card Kˣ : ℝ) / ((Spectral.localSet K).card : ℝ)) *
        ((1 / 4) * (openPathNormTrace K hq [.ordinary d] +
          openPathNormTrace K hq (maskOrdPath true false d) +
          openPathNormTrace K hq (maskOrdPath false true d) +
          openPathNormTrace K hq (maskOrdPath true true d)) -
          (1 / 2) * ((unitPunct K * ordinaryOp K d).trace / (Fintype.card Kˣ : ℝ))) := by
  have hP : localTorusExt (1 : ChartMat K) = torusLocalProj K - (1 / 2 : ℝ) • unitPunct K := by
    rw [← torusLocalProj_sub_localTorusExt_one hq, sub_sub_cancel]
  rw [normTrace_eq_mul_localTorusExt, localTorusExt_chartCheb_eq, hP, Matrix.sub_mul,
    Matrix.trace_sub, sub_div, trace_torusLocalProj_mul_ordinaryOp_div hq, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

/-- **Unconditional reduction** over `ZMod p`, `p ≥ 13`, `d ≥ 2`: by the Sato–Tate bound of
`LegendreSatoTateUnconditional` on the untwisted trace and Hasse at the puncture,
`τ_D(U_{d-1}(V/2))` equals `(torusFactor p / 4)` times the sum of the three mask-twisted traces
`τ_T([d₀, U_{d-1}])`, `τ_T([d₁, U_{d-1}])`, `τ_T([d₀ d₁, U_{d-1}])`, up to
`6 (d / (2 √p) + d / (2 (p - 1)))`. Section 8 bounds the chart trace itself unconditionally
(`abs_normTrace_chartCheb_le`), without bounding the three twisted traces separately. -/
theorem abs_normTrace_chartCheb_sub_twisted_le {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (hp13 : 13 ≤ p) {d : ℕ} (hd : 2 ≤ d) :
    |normTrace (chartCheb (ZMod p) d) - torusFactor p / 4 *
        (openPathNormTrace (ZMod p) (Row5SineDiagonalization.card_zmod_mod_four p hp)
            (maskOrdPath true false d) +
          openPathNormTrace (ZMod p) (Row5SineDiagonalization.card_zmod_mod_four p hp)
            (maskOrdPath false true d) +
          openPathNormTrace (ZMod p) (Row5SineDiagonalization.card_zmod_mod_four p hp)
            (maskOrdPath true true d))| ≤
      6 * (d / (2 * Real.sqrt p) + d / (2 * ((p : ℝ) - 1))) := by
  set hq := Row5SineDiagonalization.card_zmod_mod_four p hp
  have hcard : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [card_units_eq_sub_one, ZMod.card]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (13 : ℝ) ≤ p := by exact_mod_cast hp13
    linarith
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by positivity)
  have hmax : ((max d 1 : ℕ) : ℝ) = d := by rw [Nat.max_eq_left (by omega)]
  have he : |(unitPunct (ZMod p) * ordinaryOp (ZMod p) d).trace| ≤ d := by
    have h := (remBound_unitPunct.mul_right
      (matOpNormLe_ordinaryOp (torusVertexV_hasse_bound hp) d)).abs_trace_le
    rwa [hmax, one_mul] at h
  have h0 := Rows6To23.abs_openPathNormTrace_ordinary_le hq hd
  have hf0 := torusFactor_nonneg (p := p)
  have hf6 := torusFactor_le_six hp hp13
  set T₀ := openPathNormTrace (ZMod p) hq [.ordinary d]
  set e := (unitPunct (ZMod p) * ordinaryOp (ZMod p) d).trace
  have hrw := normTrace_chartCheb_eq hq d
  change normTrace (chartCheb (ZMod p) d) = torusFactor p * _ at hrw
  rw [hrw, hcard]
  have hgoal : ∀ A B C : ℝ, torusFactor p * (1 / 4 * (T₀ + A + B + C) -
      1 / 2 * (e / ((p : ℝ) - 1))) - torusFactor p / 4 * (A + B + C) =
        torusFactor p * (1 / 4 * T₀ - 1 / 2 * (e / ((p : ℝ) - 1))) := fun A B C => by ring
  rw [hgoal, abs_mul, abs_of_nonneg hf0]
  have hT : |1 / 4 * T₀ - 1 / 2 * (e / ((p : ℝ) - 1))| ≤
      d / (2 * Real.sqrt p) + d / (2 * ((p : ℝ) - 1)) := by
    have h1 : |1 / 4 * T₀| ≤ d / (2 * Real.sqrt p) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      calc 1 / 4 * |T₀| ≤ 1 / 4 * (2 * d / Real.sqrt p) :=
            mul_le_mul_of_nonneg_left h0 (by norm_num)
        _ = d / (2 * Real.sqrt p) := by ring
    have h2 : |1 / 2 * (e / ((p : ℝ) - 1))| ≤ d / (2 * ((p : ℝ) - 1)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div, abs_of_pos hp1]
      calc 1 / 2 * (|e| / ((p : ℝ) - 1)) ≤ 1 / 2 * (d / ((p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hp1.le) (by norm_num)
        _ = d / (2 * ((p : ℝ) - 1)) := by rw [mul_comm (2 : ℝ), ← div_div]; ring
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hnn : 0 ≤ d / (2 * Real.sqrt p) + d / (2 * ((p : ℝ) - 1)) := by positivity
  exact (mul_le_mul_of_nonneg_left hT hf0).trans (mul_le_mul_of_nonneg_right hf6 hnn)

end TwistedReduction

/-! ## Section 8: the unconditional chart vertex trace -/

section ChartVertexTrace

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Polynomial.Chebyshev Paley.Arithmetic.AppendixAS3

/-- The indicator of `D` on `K \ {0, 1}` is the average of the four Klein masks. -/
theorem localSet_indicator_eq_maskAvg (hq : Fintype.card K % 4 = 1) {a : K} (h₀ : a ≠ 0)
    (h₁ : a ≠ 1) :
    (if a ∈ Spectral.localSet K then (1 : ℝ) else 0) =
      (1 / 4) * (maskFun false false a + maskFun true false a + maskFun false true a +
        maskFun true true a) := by
  have hsub : (1 : K) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h₁)
  simp only [maskFun, mem_localSet_iff, Paley.Basic.quadraticChar_sub_comm hq a 1,
    Bool.false_eq_true, ↓reduceIte]
  rcases quadraticChar_dichotomy (F := K) h₀ with h | h <;>
    rcases quadraticChar_dichotomy (F := K) hsub with h' | h' <;>
    norm_num [h, h']

theorem localSet_subset_punctured :
    Spectral.localSet K ⊆ (Finset.univ.erase (0 : K)).erase 1 := fun a ha => by
  have h := ne_zero_ne_one_of_mem_localSet ha
  simp [h.1, h.2]

/-- `∑_{a ∈ D} f(a)` is the average over the four Klein masks of
`∑_{a ∈ K \ {0,1}} f(a) mask(a)`. -/
theorem sum_localSet_eq_maskAvg (hq : Fintype.card K % 4 = 1) (f : K → ℝ) :
    ∑ a ∈ Spectral.localSet K, f a =
      (1 / 4) * (∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, f a * maskFun false false a +
        ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, f a * maskFun true false a +
        ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, f a * maskFun false true a +
        ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, f a * maskFun true true a) := by
  set P := (Finset.univ.erase (0 : K)).erase 1
  have hD : P.filter (· ∈ Spectral.localSet K) = Spectral.localSet K := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr localSet_subset_punctured]
  calc ∑ a ∈ Spectral.localSet K, f a
      = ∑ a ∈ P, (if a ∈ Spectral.localSet K then (1 : ℝ) else 0) * f a := by
        simp_rw [ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter, hD]
    _ = ∑ a ∈ P, (1 / 4) * (maskFun false false a + maskFun true false a +
          maskFun false true a + maskFun true true a) * f a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : a ≠ 1 ∧ a ≠ 0 := by simpa [P] using ha
        rw [localSet_indicator_eq_maskAvg hq ha'.2 ha'.1]
    _ = _ := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring

/-- **Unconditional chart vertex trace (sum form).** For `d ≥ 2`,
`|∑_{x ∈ D} U_{d-1}(V(x)/2)| ≤ d √q`, by the twisted Sato–Tate bound for each Klein mask. -/
theorem abs_sum_localSet_chebyshev_le (hq : Fintype.card K % 4 = 1) {d : ℕ} (hd : 2 ≤ d) :
    |∑ a ∈ Spectral.localSet K,
        (U ℝ ((d - 1 : ℕ) : ℤ)).eval (Paley.Arithmetic.LegendreSymPower.legendreV K a / 2)| ≤
      d * Real.sqrt (Fintype.card K) := by
  have : Fact (ringChar K ≠ 2) := ⟨Paley.Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have hk : 1 ≤ d - 1 := by omega
  have hdk : ((d - 1 : ℕ) : ℝ) + 1 = d := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
  have hb := fun b₀ b₁ => abs_sum_chebyshev_maskFun_le hq (d - 1) hk b₀ b₁
  simp only [hdk] at hb
  rw [sum_localSet_eq_maskAvg hq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  set P := (Finset.univ.erase (0 : K)).erase 1
  set g := fun a : K =>
    (U ℝ ((d - 1 : ℕ) : ℤ)).eval (Paley.Arithmetic.LegendreSymPower.legendreV K a / 2)
  set A := ∑ a ∈ P, g a * maskFun false false a
  set B := ∑ a ∈ P, g a * maskFun true false a
  set C := ∑ a ∈ P, g a * maskFun false true a
  set E := ∑ a ∈ P, g a * maskFun true true a
  have h1 := abs_add_le (A + B + C) E
  have h2 := abs_add_le (A + B) C
  have h3 := abs_add_le A B
  have hA := hb false false
  have hB := hb true false
  have hC := hb false true
  have hE := hb true true
  linarith

theorem normTrace_chartCheb_eq_sum (hq : Fintype.card K % 4 = 1) (d : ℕ) :
    normTrace (chartCheb K d) =
      (∑ a ∈ Spectral.localSet K, (U ℝ ((d - 1 : ℕ) : ℤ)).eval
        (Paley.Arithmetic.LegendreSymPower.legendreV K a / 2)) /
        ((Spectral.localSet K).card : ℝ) := by
  rw [normTrace, chartCheb, diagF, Matrix.trace_diagonal, Fintype.card_coe]
  congr 1
  rw [← Finset.sum_coe_sort (Spectral.localSet K)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Paley.Arithmetic.LegendreSymPower.vertexV_eq_legendreV hq]

/-- **Unconditional chart vertex trace.** For every finite field with `q ≡ 1 (mod 4)`, `q ≥ 13`,
and every `d ≥ 2`, `|τ_D(U_{d-1}(V/2))| ≤ 4 d √q / (q - 5)`. -/
theorem abs_normTrace_chartCheb_le_sqrt_div (hq : Fintype.card K % 4 = 1)
    (hq13 : 13 ≤ Fintype.card K) {d : ℕ} (hd : 2 ≤ d) :
    |normTrace (chartCheb K d)| ≤
      4 * d * Real.sqrt (Fintype.card K) / ((Fintype.card K : ℝ) - 5) := by
  have hD : 4 * ((Spectral.localSet K).card : ℝ) = (Fintype.card K : ℝ) - 5 := by
    have h4 := Spectral.four_mul_card_localSet hq
    have : 4 * (Spectral.localSet K).card + 5 = Fintype.card K := by omega
    have h' : (4 * (Spectral.localSet K).card + 5 : ℕ) = (Fintype.card K : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    linarith
  have hq' : (13 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq13
  have hDpos : (0 : ℝ) < (Spectral.localSet K).card := by linarith
  rw [normTrace_chartCheb_eq_sum hq, abs_div, abs_of_pos hDpos, div_le_div_iff₀ hDpos
    (by linarith)]
  have h := abs_sum_localSet_chebyshev_le hq hd
  have hs : 0 ≤ (d : ℝ) * Real.sqrt (Fintype.card K) := by positivity
  nlinarith

/-- **Unconditional chart vertex trace, `O(d / √q)` form.** For `q ≡ 1 (mod 4)`, `q ≥ 13` and
`d ≥ 2`, `|τ_D(U_{d-1}(V/2))| ≤ 7 d / √q`. -/
theorem abs_normTrace_chartCheb_le (hq : Fintype.card K % 4 = 1)
    (hq13 : 13 ≤ Fintype.card K) {d : ℕ} (hd : 2 ≤ d) :
    |normTrace (chartCheb K d)| ≤ 7 * d / Real.sqrt (Fintype.card K) := by
  have hq' : (13 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq13
  have hs : 0 < Real.sqrt (Fintype.card K) := Real.sqrt_pos.mpr (by linarith)
  have hss : Real.sqrt (Fintype.card K) * Real.sqrt (Fintype.card K) = Fintype.card K :=
    Real.mul_self_sqrt (by linarith)
  refine (abs_normTrace_chartCheb_le_sqrt_div hq hq13 hd).trans ?_
  rw [div_le_div_iff₀ (by linarith) hs]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

/-- **Unconditional chart vertex trace over `ZMod p`.** For every prime `p ≡ 1 (mod 4)`,
`p ≥ 13`, and every `d ≥ 2`, `|τ_D(U_{d-1}(V/2))| ≤ 7 d / √p`, with no `thm:open` hypothesis. -/
theorem abs_normTrace_chartCheb_zmod_le {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p)
    {d : ℕ} (hd : 2 ≤ d) :
    |normTrace (chartCheb (ZMod p) d)| ≤ 7 * d / Real.sqrt p := by
  have h := abs_normTrace_chartCheb_le (K := ZMod p)
    (Row5SineDiagonalization.card_zmod_mod_four p hp) (by rw [ZMod.card]; exact hp13) hd
  rwa [ZMod.card] at h

end ChartVertexTrace

/-! ## Section 9: the signed letter `B₁` as a restricted Mellin pair, and `B_β` -/

section SignedLetter

attribute [local instance] Row5SineDiagonalization.mulCharFintype
  Row5SineDiagonalization.mulCharDecEq

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Row5SineSpaceModel (inclLocalToSquare inclLocalToSquare_injective)

private theorem permLocal_inv_left_aux (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (x : Spectral.localSet K) :
    Quartet.permLocal hq σ⁻¹ (Quartet.permLocal hq σ x) = x := by
  apply Subtype.ext
  apply Option.some_injective
  rw [← Quartet.permLocal_spec hq, ← Quartet.permLocal_spec hq, ← Spectral.pgl2Act_mul,
    ← Quartet.permPGL_mul, inv_mul_cancel, Quartet.permPGL_one, Spectral.pgl2Act_one]

private theorem projConfR_permLocal_aux (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (x y : Spectral.localSet K) :
    Spectral.projConfR K (some (Quartet.permLocal hq σ x).val)
        (some (Quartet.permLocal hq σ y).val) =
      Spectral.projConfR K (some x.val) (some y.val) := by
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective (Quartet.permPGL (K := K) σ)
  obtain ⟨hd, hs⟩ := Quartet.permPGL_switch_const hq σ G hG
  rw [← Quartet.permLocal_spec hq, ← Quartet.permLocal_spec hq, ← hG,
    Spectral.projConfR_switching hq, hd, one_mul,
    hs _ (.inr (.inr (.inr ⟨x, rfl⟩))), hs _ (.inr (.inr (.inr ⟨y, rfl⟩))), ← sq]
  have he : (quadraticChar K (Spectral.switchScale G (Quartet.refMark (σ⁻¹ 0)) : K) : ℝ) ^ 2 =
      1 := by
    exact_mod_cast quadraticChar_sq_one (Spectral.switchScale G (Quartet.refMark (σ⁻¹ 0))).ne_zero
  rw [he, one_mul]

/-- The single-pair signed kernel at Möbius-moved points of `D` is the rotated pair term of `B₁`:
the marks `(∞, 0)` become `(π⁻¹ 0, π⁻¹ 1)`. -/
theorem signedPairKernel_permLocal_apply (hq : Fintype.card K % 4 = 1)
    (σ : Equiv.Perm (Fin 3)) (x y : Spectral.localSet K) :
    Quartet.signedPairKernel K (inclLocalToSquare (Quartet.permLocal hq σ x))
        (inclLocalToSquare (Quartet.permLocal hq σ y)) =
      if x = y then 0
      else Spectral.projConfR K (some x.val) (some y.val) *
        (1 / (4 * Real.sqrt (Fintype.card K : ℝ))) *
        Quartet.quartetV K (Quartet.refMark (σ⁻¹ 0)) (Quartet.refMark (σ⁻¹ 1))
          (some x.val) (some y.val) := by
  have hm : ∀ i : Fin 3, Quartet.refMark (K := K) i = none ∨ Quartet.refMark i = some (0 : K) ∨
      Quartet.refMark i = some (1 : K) ∨
      ∃ z : Spectral.localSet K, Quartet.refMark i = some z.val :=
    fun i => by fin_cases i <;> simp [Quartet.refMark]
  have hv := Quartet.quartetV_perm_invariance hq σ (hm (σ⁻¹ 0)) (hm (σ⁻¹ 1))
    (c := some x.val) (d := some y.val) (.inr (.inr (.inr ⟨x, rfl⟩)))
    (.inr (.inr (.inr ⟨y, rfl⟩)))
  simp only [Quartet.pgl2Act_permPGL, Quartet.permLocal_spec hq] at hv
  rw [show σ (σ⁻¹ 0) = 0 from σ.apply_symm_apply 0,
    show σ (σ⁻¹ 1) = 1 from σ.apply_symm_apply 1] at hv
  have hinj : Function.Injective (Quartet.permLocal hq σ) := fun a b h => by
    rw [← permLocal_inv_left_aux hq σ a, ← permLocal_inv_left_aux hq σ b, h]
  simp only [Quartet.signedPairKernel, Quartet.unsignedPairKernel, Matrix.of_apply]
  simp only [inclLocalToSquare_injective.eq_iff, hinj.eq_iff]
  change Spectral.projConfR K (some (Quartet.permLocal hq σ x).val)
        (some (Quartet.permLocal hq σ y).val) *
      (if x = y then 0
        else 1 / (4 * Real.sqrt (Fintype.card K : ℝ)) *
          Quartet.quartetV K none (some 0) (some (Quartet.permLocal hq σ x).val)
            (some (Quartet.permLocal hq σ y).val)) = _
  have hv' : Quartet.quartetV K none (some 0)
      (some (Quartet.permLocal hq σ x).val) (some (Quartet.permLocal hq σ y).val) =
      Quartet.quartetV K (Quartet.refMark (σ⁻¹ 0)) (Quartet.refMark (σ⁻¹ 1))
        (some x.val) (some y.val) := hv
  rw [projConfR_permLocal_aux hq, hv']
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, ↓reduceIte]
    ring

theorem sqToUnit_inclLocalToSquare (x : Spectral.localSet K) :
    sqToUnit (inclLocalToSquare x) = localToUnit x := Units.ext rfl

/-- On `D × D` the full-torus Mellin pair `Φ_{1,0} = (1/4)(E_{1,0} + E_{0,1})` is twice the
single-pair signed kernel (`charKernel_phiMult` and `charKernel_phiMult_one_zero`). -/
theorem evalCombo_phiCombo_one_zero_apply (hq : Fintype.card K % 4 = 1)
    (a b : Spectral.localSet K) :
    evalCombo K hq (phiCombo 1 0) (localToUnit a) (localToUnit b) =
      2 * Quartet.signedPairKernel K (inclLocalToSquare a) (inclLocalToSquare b) := by
  have h := (charKernel_phiMult hq 1 0).symm.trans
    (Row5SineDiagonalization.charKernel_phiMult_one_zero hq)
  have h' := congrFun (congrFun h (inclLocalToSquare a)) (inclLocalToSquare b)
  simpa [torusRestrict, sqToUnit_inclLocalToSquare] using h'

theorem permTorusMat_localToUnit_right (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (v : Kˣ) (y : Spectral.localSet K) :
    permTorusMat K σ v (localToUnit y) =
      if v = localToUnit (Quartet.permLocal hq σ y) then 1 else 0 := by
  simp only [permTorusMat, Matrix.of_apply, coe_localToUnit, Quartet.permLocal_spec hq]
  congr 1
  refine propext ⟨fun h => Units.ext (Option.some_injective _ h).symm, ?_⟩
  rintro rfl
  rfl

theorem permTorusMat_inv_localToUnit_left (hq : Fintype.card K % 4 = 1)
    (σ : Equiv.Perm (Fin 3)) (x : Spectral.localSet K) (u : Kˣ) :
    permTorusMat K σ⁻¹ (localToUnit x) u =
      if u = localToUnit (Quartet.permLocal hq σ x) then 1 else 0 := by
  simp only [permTorusMat, Matrix.of_apply, coe_localToUnit,
    Paley.Arithmetic.AppendixAS3.pgl2Act_permPGL_inv_iff, Quartet.permLocal_spec hq]
  congr 1
  refine propext ⟨fun h => Units.ext (Option.some_injective _ h).symm, ?_⟩
  rintro rfl
  rfl

/-- Conjugating a full-torus matrix by the mark permutation `π` moves the chart entries by the
Möbius map `permLocal π`. -/
theorem permConj_apply_localToUnit (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3))
    (M : Matrix Kˣ Kˣ ℝ) (x y : Spectral.localSet K) :
    (permTorusMat K σ⁻¹ * M * permTorusMat K σ) (localToUnit x) (localToUnit y) =
      M (localToUnit (Quartet.permLocal hq σ x)) (localToUnit (Quartet.permLocal hq σ y)) := by
  simp only [Matrix.mul_apply, permTorusMat_localToUnit_right hq,
    permTorusMat_inv_localToUnit_left hq, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The second rotation `(0)(1 2)` of the marks in `B₁`. -/
def markRot₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- The third rotation `(0 1)(0 2)` of the marks in `B₁`. -/
def markRot₃ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2

/-- The single mark-permutation letter `[R_π]`. -/
def permCombo (σ : Equiv.Perm (Fin 3)) : OpenCombo := [(1, [.det (.perm σ)])]

theorem evalCombo_permCombo (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3)) :
    evalCombo K hq (permCombo σ) = permTorusMat K σ := by
  simp [evalCombo, permCombo, evalOpenPath_singleton, evalOpenLetter, evalDetLetter]

/-- One rotated pair term of `B₁` on the torus: `(1/2) [R_{π⁻¹}] Φ_{1,0} [R_π]`. -/
def signedTermCombo (σ : Equiv.Perm (Fin 3)) : OpenCombo :=
  scaleCombo (1 / 2) (comboMul (comboMul (permCombo σ⁻¹) (phiCombo 1 0)) (permCombo σ))

/-- The full-torus combination whose restriction to `D` is `B₁`. -/
def opB1TorusCombo : OpenCombo :=
  signedTermCombo 1 ++ signedTermCombo markRot₂ ++ signedTermCombo markRot₃

theorem evalCombo_signedTermCombo (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3)) :
    evalCombo K hq (signedTermCombo σ) =
      (1 / 2 : ℝ) • (permTorusMat K σ⁻¹ * evalCombo K hq (phiCombo 1 0) * permTorusMat K σ) := by
  rw [signedTermCombo, evalCombo_scaleCombo, evalCombo_comboMul, evalCombo_comboMul,
    evalCombo_permCombo, evalCombo_permCombo]

/-- **Exact Mellin form of `B₁`.** The signed pair operator is the restriction to `D` of the
full-torus combination `(1/2) ∑_π [R_{π⁻¹}] Φ_{1,0} [R_π]` over the three mark rotations, with
`Φ_{1,0} = (1/4)([E_{1,0}] + [E_{0,1}])`. -/
theorem opB1_eq_localRestrict (hq : Fintype.card K % 4 = 1) :
    Quartet.opB1 K = localRestrict (evalCombo K hq opB1TorusCombo) := by
  rw [localRestrict_eq_submatrix]
  ext x y
  simp only [Matrix.submatrix_apply, opB1TorusCombo, evalCombo_append, Matrix.add_apply,
    evalCombo_signedTermCombo hq, Matrix.smul_apply, smul_eq_mul, permConj_apply_localToUnit hq,
    evalCombo_phiCombo_one_zero_apply hq, signedPairKernel_permLocal_apply hq]
  rw [show (1 : Equiv.Perm (Fin 3))⁻¹ 0 = 0 by decide, show (1 : Equiv.Perm (Fin 3))⁻¹ 1 = 1 by
      decide, show markRot₂⁻¹ 0 = 0 by decide, show markRot₂⁻¹ 1 = 2 by decide,
    show markRot₃⁻¹ 0 = 1 by decide, show markRot₃⁻¹ 1 = 2 by decide]
  simp only [Quartet.opB1, Quartet.opB0, Matrix.of_apply, Quartet.refMark]
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, ↓reduceIte]
    ring

theorem matOpNormLe_evalCombo_phiCombo_one_zero (hq : Fintype.card K % 4 = 1) :
    Quartet.matOpNormLe (evalCombo K hq (phiCombo 1 0)) 1 := by
  have hm := Paley.Arithmetic.MellinMultConv.norm_mellinSignedSum_le_two hq
  have h10 := matOpNormLe_mellinOp hq hm 1 0
  have h01 := matOpNormLe_mellinOp hq hm 0 1
  simp only [evalCombo, phiCombo, evalLin_cons, evalLin_nil, add_zero, evalOpenPath_singleton,
    evalOpenLetter]
  have h := Quartet.matOpNormLe_add (Quartet.matOpNormLe_smul h10 (1 / (2 * ((((1 : ℕ) : ℝ) + 1) *
    (((0 : ℕ) : ℝ) + 1))))) (Quartet.matOpNormLe_smul h01 (1 / (2 * ((((1 : ℕ) : ℝ) + 1) *
    (((0 : ℕ) : ℝ) + 1)))))
  refine matOpNormLe_mono h (le_of_eq ?_)
  norm_num

theorem matOpNormLe_evalCombo_signedTermCombo (hq : Fintype.card K % 4 = 1)
    (σ : Equiv.Perm (Fin 3)) :
    Quartet.matOpNormLe (evalCombo K hq (signedTermCombo σ)) (1 / 2) := by
  rw [evalCombo_signedTermCombo hq]
  have h := Quartet.matOpNormLe_smul (Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul
    (matOpNormLe_permTorusMat K σ⁻¹) (matOpNormLe_evalCombo_phiCombo_one_zero hq))
    (matOpNormLe_permTorusMat K σ)) (1 / 2 : ℝ)
  refine matOpNormLe_mono h (le_of_eq ?_)
  norm_num

theorem matOpNormLe_evalCombo_opB1TorusCombo (hq : Fintype.card K % 4 = 1) :
    Quartet.matOpNormLe (evalCombo K hq opB1TorusCombo) (3 / 2) := by
  rw [opB1TorusCombo, evalCombo_append, evalCombo_append]
  have h := Quartet.matOpNormLe_add (Quartet.matOpNormLe_add
    (matOpNormLe_evalCombo_signedTermCombo hq 1) (matOpNormLe_evalCombo_signedTermCombo hq
      markRot₂)) (matOpNormLe_evalCombo_signedTermCombo hq markRot₃)
  exact matOpNormLe_mono h (by norm_num)

/-- `‖B₁‖ ≤ 3/2` on every finite field with `q ≡ 1 (mod 4)`, from the Mellin form. -/
theorem matOpNormLe_opB1_mellin (hq : Fintype.card K % 4 = 1) :
    Quartet.matOpNormLe (Quartet.opB1 K) (3 / 2) := by
  rw [opB1_eq_localRestrict hq]
  exact matOpNormLe_localRestrict (matOpNormLe_evalCombo_opB1TorusCombo hq)

/-- The combination `D₊ (∑_π (1/2) [R_{π⁻¹}] Φ_{1,0} [R_π]) D₊` lifting `B₁`. -/
def opB1Combo : OpenCombo := comboMul (comboMul dPlusCombo opB1TorusCombo) dPlusCombo

/-- **`B₁` lifts** to single-Mellin open paths with remainder at most `3/2`. -/
theorem localOpenLift_opB1 (hq : Fintype.card K % 4 = 1) :
    LocalOpenLift hq (Quartet.opB1 K) opB1Combo (3 / 2) (3 / 2) := by
  rw [opB1_eq_localRestrict hq]
  exact localOpenLift_localRestrict hq rfl (matOpNormLe_evalCombo_opB1TorusCombo hq)

private theorem singleMellinL :
    ∀ u v : OpenPath, IsDetPath u → IsSingleMellinPath v → IsSingleMellinPath (u ++ v) :=
  fun _ _ hu hv => hv.det_append hu

private theorem singleMellinR :
    ∀ u v : OpenPath, IsSingleMellinPath u → IsDetPath v → IsSingleMellinPath (u ++ v) :=
  fun _ _ hu hv => hu.append_det hv

theorem comboBound_permCombo (σ : Equiv.Perm (Fin 3)) :
    ComboBound IsDetPath (permCombo σ) 1 1 := by
  refine ⟨by norm_num [permCombo, l1Weight], fun t ht => ?_⟩
  simp only [permCombo, List.mem_singleton] at ht
  subst ht
  exact ⟨isDetPath_singleton _, by simp [wordComplexity, OpenLetter.complexity]⟩

theorem comboBound_signedTermCombo (σ : Equiv.Perm (Fin 3)) :
    ComboBound IsSingleMellinPath (signedTermCombo σ) (1 / 2) 5 := by
  have h := (((comboBound_permCombo σ⁻¹).mul singleMellinL
    (comboBound_phiCombo (a := 1) (b := 0) (by norm_num))).mul singleMellinR
    (comboBound_permCombo σ)).scale (1 / 2)
  exact h.mono (by norm_num) (by omega)

theorem comboBound_opB1TorusCombo : ComboBound IsSingleMellinPath opB1TorusCombo (3 / 2) 5 := by
  have h := ((comboBound_signedTermCombo 1).append (comboBound_signedTermCombo markRot₂)).append
    (comboBound_signedTermCombo markRot₃)
  exact h.mono (by norm_num) (by simp)

/-- `D₊ (∑_π (1/2) [R_{π⁻¹}] Φ_{1,0} [R_π]) D₊`: single Mellin insertion, weight `3/2`,
complexity `7`. -/
theorem comboBound_opB1Combo : ComboBound IsSingleMellinPath opB1Combo (3 / 2) 7 := by
  have h := (comboBound_dPlusCombo.mul singleMellinL comboBound_opB1TorusCombo).mul singleMellinR
    comboBound_dPlusCombo
  exact h.mono (by norm_num) (by omega)

omit [DecidableEq K] in
theorem abs_opB0Scalar_le (hq : Fintype.card K % 4 = 1) :
    |-(1 / 4) + 3 / (4 * Fintype.card K : ℝ)| ≤ 1 / 4 := by
  have hq5 : (5 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast Paley.Basic.card_ge_five_of_card_mod_four hq
  have h0 : 0 < 3 / (4 * Fintype.card K : ℝ) := by positivity
  have h1 : 3 / (4 * Fintype.card K : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [abs_le]; constructor <;> linarith

/-- `(D₊[U]D₊)² + c D₊`: deterministic, weight `5/4`, complexity `6`. -/
theorem comboBound_opB0Combo (hq : Fintype.card K % 4 = 1) :
    ComboBound IsDetPath (opB0Combo K) (5 / 4) 6 := by
  have h := (comboBound_localXCombo.mul detL comboBound_localXCombo).append
    (comboBound_dPlusCombo.scale (-(1 / 4) + 3 / (4 * Fintype.card K : ℝ)))
  have hc := abs_opB0Scalar_le hq
  exact h.mono (by linarith) (by simp)

end SignedLetter

section MarkedLetters

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Polynomial.Chebyshev

/-- The Hasse bound `|V(x)| ≤ 2` on the whole torus of every finite field with `q ≡ 1 (mod 4)`:
`V = U_1(V/2)` and purity of the Legendre sheaf (`abs_chebyshev_torus_le`). -/
theorem abs_torusVertexV_le_two (hq : Fintype.card K % 4 = 1) (x : Kˣ) :
    |torusVertexV K x| ≤ 2 := by
  have : Fact (ringChar K ≠ 2) := ⟨Paley.Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have h := Paley.Arithmetic.AppendixAS3.abs_chebyshev_torus_le (K := K) 1 x
  rw [← Paley.Arithmetic.AppendixASheaf.torusVertexV_eq_legendreV hq x] at h
  simp only [Nat.cast_one, U_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at h
  convert h using 2
  · ring
  · norm_num

/-- The combination `(1 - β) [B₀] + β [B₁]` lifting the marked letter `B_β`. -/
def opBbCombo (K : Type) [Field K] [Fintype K] [DecidableEq K] (β : ℝ) : OpenCombo :=
  scaleCombo (1 - β) (opB0Combo K) ++ scaleCombo β opB1Combo

/-- Remainder budget of the marked letter `B_β`. -/
def markedRem (β : ℝ) : ℝ := |1 - β| * (5 / 2) + |β| * (3 / 2)

/-- Lift norm and `l¹` weight of the marked letter `B_β`. -/
def markedWeight (β : ℝ) : ℝ := |1 - β| * (5 / 4) + |β| * (3 / 2)

/-- Operator-norm bound of the marked letter `B_β`. -/
def markedNorm (β : ℝ) : ℝ := |1 - β| * 3 + |β| * (3 / 2)

/-- **`B_β` lifts for every `β : ℝ`**, with remainder `|1 - β| (5/2) + |β| (3/2)`. -/
theorem localOpenLift_opBb (hq : Fintype.card K % 4 = 1) (β : ℝ) :
    LocalOpenLift hq (Quartet.opBb K β) (opBbCombo K β) (markedRem β) (markedWeight β) :=
  ((localOpenLift_opB0 hq).smul (1 - β)).add ((localOpenLift_opB1 hq).smul β)

theorem comboBound_opBbCombo (hq : Fintype.card K % 4 = 1) (β : ℝ) :
    ComboBound (fun _ => True) (opBbCombo K β) (markedWeight β) 7 := by
  have h0 := comboBound_weaken (fun _ _ => trivial) ((comboBound_opB0Combo hq).scale (1 - β))
  have h1 := comboBound_weaken (fun _ _ => trivial) (comboBound_opB1Combo.scale β)
  exact (h0.append h1).mono le_rfl (by simp)

theorem matOpNormLe_opBb (hq : Fintype.card K % 4 = 1) (β : ℝ) :
    Quartet.matOpNormLe (Quartet.opBb K β) (markedNorm β) :=
  Quartet.matOpNormLe_add (Quartet.matOpNormLe_smul (Quartet.matOpNormLe_opB0 hq) (1 - β))
    (Quartet.matOpNormLe_smul (matOpNormLe_opB1_mellin hq) β)

end MarkedLetters

/-! ## Section 10: field-uniform quantitative lifting of formal polynomial words -/

section ChebWord

open Polynomial.Chebyshev

theorem continuousOn_chebHalf (d : ℕ) :
    ContinuousOn (fun t : ℝ => (U ℝ ((d - 1 : ℕ) : ℤ)).eval (t / 2)) (Set.Icc (-2) 2) :=
  ((Polynomial.continuous _).comp (continuous_id.div_const 2)).continuousOn

/-- The chart word of the Chebyshev vertex letter `U_{d-1}(V/2)`. -/
def chebVertexWord (d : ℕ) : ChartWord :=
  vertexWord (fun t => (U ℝ ((d - 1 : ℕ) : ℤ)).eval (t / 2)) (continuousOn_chebHalf d)

theorem chartWordMat_chebVertexWord {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (β₀ β₁ : ℝ) (d : ℕ) : chartWordMat K β₀ β₁ (chebVertexWord d) = chartCheb K d :=
  chartWordMat_vertexWord β₀ β₁ _ _

end ChebWord

section PolyWords

open Polynomial.Chebyshev

/-- Formal polynomial words in the chart generators: scalars, `X`, `B_{β₀}`, `B_{β₁}` and the
Chebyshev vertex letters `U_{d-1}(V/2)`, closed under sums and products. -/
inductive PolyWord
  | const (r : ℝ)
  | edge
  | marked₀
  | marked₁
  | cheb (d : ℕ)
  | add (u v : PolyWord)
  | mul (u v : PolyWord)

namespace PolyWord

/-- The chart word of a formal word. -/
def toChartWord : PolyWord → ChartWord
  | const r => algebraMap ℝ ChartWord r
  | edge => edgeLetter
  | marked₀ => markedLetter₀
  | marked₁ => markedLetter₁
  | cheb d => chebVertexWord d
  | add u v => u.toChartWord + v.toChartWord
  | mul u v => u.toChartWord * v.toChartWord

/-- Operator-norm bound of a formal word, uniform over fields. -/
def opNorm (β₀ β₁ : ℝ) : PolyWord → ℝ
  | const r => |r|
  | edge => 1
  | marked₀ => markedNorm β₀
  | marked₁ => markedNorm β₁
  | cheb d => ((max d 1 : ℕ) : ℝ)
  | add u v => u.opNorm β₀ β₁ + v.opNorm β₀ β₁
  | mul u v => u.opNorm β₀ β₁ * v.opNorm β₀ β₁

/-- Norm bound `a` of the lifting combination, uniform over fields. -/
def liftNorm (β₀ β₁ : ℝ) : PolyWord → ℝ
  | const r => |r|
  | edge => 1
  | marked₀ => markedWeight β₀
  | marked₁ => markedWeight β₁
  | cheb d => ((max d 1 : ℕ) : ℝ)
  | add u v => u.liftNorm β₀ β₁ + v.liftNorm β₀ β₁
  | mul u v => u.liftNorm β₀ β₁ * v.liftNorm β₀ β₁

/-- Remainder budget `R`, uniform over fields: the product rule `R ‖N‖ + a R'`. -/
def rem (β₀ β₁ : ℝ) : PolyWord → ℝ
  | const r => |r| * (1 / 2)
  | edge => 1
  | marked₀ => markedRem β₀
  | marked₁ => markedRem β₁
  | cheb d => ((max d 1 : ℕ) : ℝ)
  | add u v => u.rem β₀ β₁ + v.rem β₀ β₁
  | mul u v => u.rem β₀ β₁ * v.opNorm β₀ β₁ + u.liftNorm β₀ β₁ * v.rem β₀ β₁

/-- `l¹` weight `W` of the lifting combination, uniform over fields. -/
def weight (β₀ β₁ : ℝ) : PolyWord → ℝ
  | const r => |r|
  | edge => 1
  | marked₀ => markedWeight β₀
  | marked₁ => markedWeight β₁
  | cheb _ => 1
  | add u v => u.weight β₀ β₁ + v.weight β₀ β₁
  | mul u v => u.weight β₀ β₁ * v.weight β₀ β₁

/-- Path complexity `Lc` of the lifting combination. -/
def cplx : PolyWord → ℕ
  | const _ => 1
  | edge => 3
  | marked₀ => 7
  | marked₁ => 7
  | cheb d => d + 2
  | add u v => max u.cplx v.cplx
  | mul u v => u.cplx + v.cplx

end PolyWord

end PolyWords

section UniformLift

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem comboBound_ordCombo_true (d : ℕ) : ComboBound (fun _ => True) (ordCombo d) 1 d := by
  refine ⟨by norm_num [ordCombo, l1Weight], fun t ht => ?_⟩
  simp only [ordCombo, List.mem_singleton] at ht
  subst ht
  exact ⟨trivial, by simp [wordComplexity, OpenLetter.complexity]⟩

theorem comboBound_chartChebCombo_true (d : ℕ) :
    ComboBound (fun _ => True) (chartChebCombo d) 1 (d + 2) := by
  have hD := comboBound_weaken (fun _ _ => trivial) comboBound_dPlusCombo
  have h := (hD.mul (R := fun _ => True) (fun _ _ _ _ => trivial)
    (comboBound_ordCombo_true d)).mul (R := fun _ => True) (fun _ _ _ _ => trivial) hD
  exact h.mono (by norm_num) (by omega)

/-- **Field-uniform quantitative lifting of formal polynomial words.** For every formal word `w`
in `X`, `B_{β₀}`, `B_{β₁}` and the Chebyshev vertex letters, and every finite field `K` with
`q ≡ 1 (mod 4)`, the chart matrix of `w` lifts to a full-torus open-path combination `L` with
remainder `≤ w.rem`, `‖evalCombo L‖ ≤ w.liftNorm`, `l¹` weight `≤ w.weight` and path
complexity `≤ w.cplx`, and has operator norm `≤ w.opNorm`. All five bounds depend only on
`(β₀, β₁, w)`, not on `K`. -/
theorem PolyWord.exists_localOpenLift (β₀ β₁ : ℝ) (hq : Fintype.card K % 4 = 1) :
    ∀ w : PolyWord, ∃ L : OpenCombo,
      LocalOpenLift hq (chartWordMat K β₀ β₁ w.toChartWord) L (w.rem β₀ β₁)
          (w.liftNorm β₀ β₁) ∧
        ComboBound (fun _ => True) L (w.weight β₀ β₁) w.cplx ∧
        Quartet.matOpNormLe (chartWordMat K β₀ β₁ w.toChartWord) (w.opNorm β₀ β₁)
  | .const r => by
    refine ⟨scaleCombo r dPlusCombo, ?_, ?_, ?_⟩
    · simpa [PolyWord.toChartWord, PolyWord.rem, PolyWord.liftNorm] using
        localOpenLift_algebraMap hq r
    · simpa [PolyWord.weight, PolyWord.cplx] using
        comboBound_weaken (fun _ _ => trivial) (comboBound_dPlusCombo.scale r)
    · simpa [PolyWord.toChartWord, PolyWord.opNorm, Algebra.algebraMap_eq_smul_one] using
        Quartet.matOpNormLe_smul Quartet.matOpNormLe_one r
  | .edge => by
    refine ⟨localXCombo, ?_, ?_, ?_⟩
    · simpa [PolyWord.toChartWord, PolyWord.rem, PolyWord.liftNorm] using
        localOpenLift_localX hq
    · simpa [PolyWord.weight, PolyWord.cplx] using
        comboBound_weaken (fun _ _ => trivial) comboBound_localXCombo
    · simpa [PolyWord.toChartWord, PolyWord.opNorm] using Quartet.matOpNormLe_localX hq
  | .marked₀ => by
    refine ⟨opBbCombo K β₀, ?_, ?_, ?_⟩
    · simpa [PolyWord.toChartWord, PolyWord.rem, PolyWord.liftNorm] using
        localOpenLift_opBb hq β₀
    · simpa [PolyWord.weight, PolyWord.cplx] using comboBound_opBbCombo hq β₀
    · simpa [PolyWord.toChartWord, PolyWord.opNorm] using matOpNormLe_opBb hq β₀
  | .marked₁ => by
    refine ⟨opBbCombo K β₁, ?_, ?_, ?_⟩
    · simpa [PolyWord.toChartWord, PolyWord.rem, PolyWord.liftNorm] using
        localOpenLift_opBb hq β₁
    · simpa [PolyWord.weight, PolyWord.cplx] using comboBound_opBbCombo hq β₁
    · simpa [PolyWord.toChartWord, PolyWord.opNorm] using matOpNormLe_opBb hq β₁
  | .cheb d => by
    refine ⟨chartChebCombo d, ?_, ?_, ?_⟩
    · simpa [PolyWord.toChartWord, PolyWord.rem, PolyWord.liftNorm,
        chartWordMat_chebVertexWord] using localOpenLift_chartCheb hq (abs_torusVertexV_le_two hq) d
    · simpa [PolyWord.weight, PolyWord.cplx] using comboBound_chartChebCombo_true d
    · simpa [PolyWord.toChartWord, PolyWord.opNorm, chartWordMat_chebVertexWord] using
        matOpNormLe_chartCheb (abs_torusVertexV_le_two hq) d
  | .add u v => by
    obtain ⟨L, hL, hB, hn⟩ := PolyWord.exists_localOpenLift β₀ β₁ hq u
    obtain ⟨L', hL', hB', hn'⟩ := PolyWord.exists_localOpenLift β₀ β₁ hq v
    refine ⟨L ++ L', ?_, ?_, ?_⟩
    · simpa [PolyWord.toChartWord, PolyWord.rem, PolyWord.liftNorm] using hL.add hL'
    · simpa [PolyWord.weight, PolyWord.cplx] using hB.append hB'
    · simpa [PolyWord.toChartWord, PolyWord.opNorm] using Quartet.matOpNormLe_add hn hn'
  | .mul u v => by
    obtain ⟨L, hL, hB, hn⟩ := PolyWord.exists_localOpenLift β₀ β₁ hq u
    obtain ⟨L', hL', hB', hn'⟩ := PolyWord.exists_localOpenLift β₀ β₁ hq v
    refine ⟨comboMul L L', ?_, ?_, ?_⟩
    · simpa [PolyWord.toChartWord, PolyWord.rem, PolyWord.liftNorm] using hL.mul hL' hn'
    · simpa [PolyWord.weight, PolyWord.cplx] using
        hB.mul (R := fun _ => True) (fun _ _ _ _ => trivial) hB'
    · simpa [PolyWord.toChartWord, PolyWord.opNorm] using Quartet.matOpNormLe_mul hn hn'

end UniformLift

section UniformCorollaries

/-- The chart words generated by `X`, `B_{β₀}`, `B_{β₁}` and the Chebyshev vertex letters. -/
def chartPolyAlg : Subalgebra ℝ ChartWord :=
  Algebra.adjoin ℝ ({edgeLetter, markedLetter₀, markedLetter₁} ∪ Set.range chebVertexWord)

/-- The chart words realized by formal words form a subalgebra. -/
def polyWordSubalg : Subalgebra ℝ ChartWord where
  carrier := Set.range PolyWord.toChartWord
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨.mul u v, rfl⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨.add u v, rfl⟩
  algebraMap_mem' r := ⟨.const r, rfl⟩

/-- Every element of `chartPolyAlg` is the chart word of a formal word. -/
theorem exists_polyWord_of_mem {x : ChartWord} (hx : x ∈ chartPolyAlg) :
    ∃ w : PolyWord, w.toChartWord = x := by
  have hle : chartPolyAlg ≤ polyWordSubalg := by
    refine Algebra.adjoin_le ?_
    rintro y ((rfl | rfl | rfl) | ⟨d, rfl⟩)
    exacts [⟨.edge, rfl⟩, ⟨.marked₀, rfl⟩, ⟨.marked₁, rfl⟩, ⟨.cheb d, rfl⟩]
  exact hle hx

/-- **Field-uniform lifting of the chart algebra** (replaces the existential `LocalLiftable`).
For every chart word `x` in `X`, `B_{β₀}`, `B_{β₁}` and the Chebyshev vertex letters there are
`R, a, W, n` and `Lc`, depending only on `(β₀, β₁, x)`, such that on every finite field `K` with
`q ≡ 1 (mod 4)` the chart matrix of `x` lifts to an open-path combination with remainder `≤ R`,
`‖evalCombo L‖ ≤ a`, `l¹` weight `≤ W` and complexity `≤ Lc`, and has norm `≤ n`. -/
theorem exists_uniform_localOpenLift (β₀ β₁ : ℝ) {x : ChartWord} (hx : x ∈ chartPolyAlg) :
    ∃ (R a W n : ℝ) (Lc : ℕ), ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
      (hq : Fintype.card K % 4 = 1), ∃ L : OpenCombo,
        LocalOpenLift hq (chartWordMat K β₀ β₁ x) L R a ∧ ComboBound (fun _ => True) L W Lc ∧
          Quartet.matOpNormLe (chartWordMat K β₀ β₁ x) n := by
  obtain ⟨w, rfl⟩ := exists_polyWord_of_mem hx
  exact ⟨w.rem β₀ β₁, w.liftNorm β₀ β₁, w.weight β₀ β₁, w.opNorm β₀ β₁, w.cplx,
    fun K _ _ _ hq => PolyWord.exists_localOpenLift β₀ β₁ hq w⟩

/-- **Chart traces are open-path traces up to `O(1/p)`, uniformly.** For every `x ∈ chartPolyAlg`
there are `R, W, Lc` depending only on `(β₀, β₁, x)` such that for every prime `p ≡ 1 (mod 4)`,
`p ≥ 13`, `τ_D(x)` is `torusFactor p` times an open-path trace combination of weight `≤ W` and
complexity `≤ Lc`, up to `6 R / (p - 1)`. -/
theorem exists_uniform_normTrace_approx (β₀ β₁ : ℝ) {x : ChartWord} (hx : x ∈ chartPolyAlg) :
    ∃ (R W : ℝ) (Lc : ℕ), ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∃ L : OpenCombo, ComboBound (fun _ => True) L W Lc ∧
        |normTrace (chartWordMat (ZMod p) β₀ β₁ x) - torusFactor p *
            evalLin (openPathNormTrace (ZMod p)
              (Row5SineDiagonalization.card_zmod_mod_four p hp)) L| ≤
          6 * (R / ((p : ℝ) - 1)) := by
  obtain ⟨R, a, W, n, Lc, h⟩ := exists_uniform_localOpenLift β₀ β₁ hx
  refine ⟨R, W, Lc, fun p _ hp hp13 => ?_⟩
  obtain ⟨L, hL, hB, -⟩ := h (ZMod p) (Row5SineDiagonalization.card_zmod_mod_four p hp)
  refine ⟨L, hB, (abs_normTrace_sub_evalLin_le hp hL).trans ?_⟩
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (13 : ℝ) ≤ p := by exact_mod_cast hp13
    linarith
  exact mul_le_mul_of_nonneg_right (torusFactor_le_six hp hp13)
    (div_nonneg hL.1.nonneg hp1.le)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- **Non-vacuity of the remainder budget.** A lift by the empty combination has remainder at
least the absolute trace, so the identity of the chart needs `R ≥ |D| = (q - 5) / 4` without
open paths: no field-uniform `R` admits empty lifts, unlike the old existential `LocalLiftable`. -/
theorem card_localSet_le_of_localOpenLift_nil {hq : Fintype.card K % 4 = 1} {R a : ℝ}
    (h : LocalOpenLift hq (1 : ChartMat K) [] R a) :
    ((Spectral.localSet K).card : ℝ) ≤ R := by
  have ht := h.1.abs_trace_le
  rw [evalCombo_nil, sub_zero, trace_localTorusExt, Matrix.trace_one, Fintype.card_coe,
    Nat.abs_cast] at ht
  exact ht

end UniformCorollaries

/-! ## Section 11: single-`B₁` chart words and `thm:open` -/

section SingleSigned

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- `X^k B₁` lifts to single-Mellin paths with remainder at most `(3/2)(k + 3/2)`. -/
theorem localOpenLift_localX_pow_mul_opB1 (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    LocalOpenLift hq (Spectral.localX K ^ k * Quartet.opB1 K)
      (comboMul (localXPowCombo k) opB1Combo) (3 / 2 * (k + 3 / 2)) (3 / 2) := by
  have h := (localOpenLift_localX_pow hq k).mul (localOpenLift_opB1 hq)
    (matOpNormLe_opB1_mellin hq)
  refine h.mono (le_of_eq ?_) (le_of_eq ?_) <;> ring

theorem comboBound_localXPow_opB1 (k : ℕ) :
    ComboBound IsSingleMellinPath (comboMul (localXPowCombo k) opB1Combo) (3 / 2) (3 * k + 8) := by
  have h := (comboBound_localXPowCombo k).mul singleMellinL comboBound_opB1Combo
  exact h.mono (by norm_num) (by omega)

/-- **`thm:open` on the single-`B₁` chart words `X^k B₁`.** Every path of the lift has exactly one
Mellin insertion `E_{1,0}` or `E_{0,1}` between deterministic words, so it is admissible, and under
`OpenWordCancellationStmt`,
`|τ_D(X^k B₁)| ≤ 6 ((3/2) C C_Q^{3k+8} / √p + (3/2)(k + 3/2) / (p - 1))`. -/
theorem abs_normTrace_localX_pow_mul_opB1_le_of_openWord
    (hopen : Rows6To23.OpenWordCancellationStmt) :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → 13 ≤ p →
      ∀ k : ℕ, |normTrace (Spectral.localX (ZMod p) ^ k * Quartet.opB1 (ZMod p))| ≤
        6 * (3 / 2 * (C * C_Q ^ (3 * k + 8) / Real.sqrt p) +
          3 / 2 * (k + 3 / 2) / ((p : ℝ) - 1)) := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := abs_normTrace_le_of_openWord hopen
  refine ⟨C, C_Q, hC, hCQ, fun p _ hp hp13 k => ?_⟩
  exact hall p hp hp13 _ _ _ _ _ _ (localOpenLift_localX_pow_mul_opB1 _ k)
    (comboBound_weaken (fun _ hw => hw.admissible) (comboBound_localXPow_opB1 k))

end SingleSigned


end Paley.FreeProb.ChartToOpenPathComparison
