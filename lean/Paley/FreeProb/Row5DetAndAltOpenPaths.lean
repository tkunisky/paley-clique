/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row5SineSpaceModel
public import Paley.FreeProb.Row5FiniteFieldChart
public import Paley.FreeProb.Row5SineDiagonalization
public import Paley.Arithmetic.Toolkit.AdmissiblePaths
public import Paley.FreeProb.Rows6To23FiniteFieldBridges
import Mathlib.Tactic

/-!
# Row 5 sine-corner operators as full-torus open-path combinations

for the Row 5 amalgamated model (the manuscript lines 1215–1335
and 1552–1562). It connects the sine corner `PrimeSineCorner p hp` of `Row5SineSpaceModel` to the
full-torus open paths of `AppendixAAdmissiblePaths` (`evalOpenPath`, `openPathNormTrace`) and to
`thm:open` (`Rows6To23.OpenWordCancellationStmt`), and converts the available marginal bounds to
the `p^{-1/2} exp(C₀ (1 + j)^{A₀})` format of `hmarg_alt`.

* Section 1 (`TorusExtension`): the inclusion `Q_q ↪ Kˣ` with incidence matrix `E`, the zero
 extension `torusExt M = Eᵀ M E` (additive, multiplicative, trace preserving), the restriction
 `torusRestrict`, and the square indicator `Q₊ = (1 + d₀) / 2 = torusExt 1`
 (`torusExt_one`); `torusExt (torusRestrict X) = Q₊ X Q₊`.
* Section 2 (`OpenCombos`): formal real combinations of open paths, `evalCombo`, the concatenation
 product `comboMul` (`evalCombo_comboMul`), and the predicate `OpenLift`.
* Section 3 (`GeneratorLifts`, `MellinLift`, `SignLift`): exact lifts. `R_j = (permTorusMat
 (swap 0 1))|_{Q_q}` (inversion `x ↦ x⁻¹`), `J_sin = (1/2)([] - [R_j])|_{Q_q}`,
 `sqChartU = [U]|_{Q_q}`, the sine-space Mellin kernel of `Φ_{a,b}` is
 `c ([E_{a,b}] + [E_{b,a}])|_{Q_q}` with `c = 1 / (2 (a + 1) (b + 1))` (`charKernel_phiMult`),
 and the sign projection is `P = ((1/6) ∑_π sgn(π) D₊ [R_π] D₊)|_{Q_q}` with
 `D₊ = (1/4)(1 + d₀ + d₁ + d₀ d₁)` (`ambientSignProj_eq_torusRestrict`; at the mark `1`,
 `D₊ = 1/2`, and the two permutations fixing `1` cancel in the signed sum).
* Section 4 (`PathShapes`, `BoundedLifts`): deterministic paths (`IsDetPath`, never admissible:
 `not_admissible_of_isDetPath`) and single-Mellin paths (`IsSingleMellinPath`, always
 admissible: `IsSingleMellinPath.admissible`), and bounded lifts `BLift` tracking the `l¹` weight
 and the word complexity through sums and products.
* Section 5 (`CornerLifts`): `s_p`, `P`, `T_k(s_p)` (weight `3^k`, complexity `6 k + 3`) lift to
 deterministic paths; `Φ_{a,b}` and the Mellin words `T_j(s_p) Φ_{a,b}` with `a + b > 0` lift to
 single-Mellin paths (weight `3^j`, complexity `6 j + a + b + 13`); the subalgebra
 `openLiftSubalg` contains `Algebra.adjoin ℝ {s, P, Φ_{a,b}}`, hence every deterministic word,
 Mellin word and centered alternating word. Deterministic words lift to purely deterministic
 paths (`evalDetWord_lift_not_admissible`).
* Section 6 (`TraceBridge`): `sineCornerTrace p hp M = (|Kˣ| / |D_p|) (torusExt M).trace / |Kˣ|`
 (`sineCornerTrace_eq_torusFactor_mul`, `sineCornerTrace_of_torusRestrict`,
 `sineCornerTrace_eq_evalLin`) with `|Kˣ| / |D_p| = 4 (p - 1) / (p - 5) ≤ 6` for `p ≥ 13`.
* Section 7 (`OpenWordBounds`): from `thm:open`, `|τ_p(T_j(s_p) Φ_{a,b})| ≤
 6 · 3^j · C C_Q^{6 j + a + b + 13} / √p` for `a + b > 0`
 (`abs_sineCornerTrace_mellinWord_le_of_openWord`), and the `j = 0` case.
* Section 8 (`DoublyLog`): the absorption `C C_Q^L / √p ≤ p^{-1/2} exp(C₀ (1 + j))` for `L ≤ c j`
 (`centeredWord_absorb`), and the `hmarg_alt`-format marginals: `Φ_{a,b}` from `lem:marginal`
 (`sineCornerPhi_doublyLog_of_marginal`), all Mellin words with `(a, b) ≠ (0, 0)` from
 `thm:open` (`mellinWord_doublyLog_of_openWord`), and base elements from the linear base bound
 (`base_doublyLog_of_linear`, whose hypothesis is proved from `lem:marginal` in
 `Row5TrueSymbolicBridge`, not imported here).

What this module does not do. Deterministic words lift only to deterministic paths, which carry no
insertion, so `thm:open` says nothing about deterministic marginals (`lem:rule` is needed there).
For centered alternating words that mix deterministic and Mellin letters, the lifted paths have
several Mellin insertions, and whether each gap between them lies outside the pair stabilizer
(`isOutsidePairStabGap`) is the content of `lem:center`; only the absorption step is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row5DetAndAltOpenPaths

open Paley.FreeProb.Row5SineSpaceModel Paley.FreeProb.AmalgamatedCentering
open Paley.Arithmetic.AppendixAAdmissible
open scoped Matrix

/-! ## Section 1: zero extension from the square chart `Q_q` to the full torus `Kˣ` -/

section TorusExtension

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The inclusion `Q_q ↪ Kˣ` of the nonzero squares into the full torus. -/
def sqToUnit (x : Quartet.squareSet K) : Kˣ :=
  Units.mk0 x.val (Row5FiniteFieldChart.squareSet_ne_zero x)

@[simp] theorem coe_sqToUnit (x : Quartet.squareSet K) : ((sqToUnit x : Kˣ) : K) = x.val := rfl

theorem sqToUnit_injective : Function.Injective (sqToUnit (K := K)) := fun _ _ h =>
  Subtype.ext (congrArg (fun u : Kˣ => (u : K)) h)

/-- The `0/1` incidence matrix `E : Q_q × Kˣ → ℝ` of the inclusion `Q_q ↪ Kˣ`. -/
def sqEmb (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (Quartet.squareSet K) Kˣ ℝ :=
  Matrix.of fun a x => if sqToUnit a = x then 1 else 0

/-- Zero extension `Eᵀ M E` of a matrix on `Q_q` to the full torus `Kˣ`. -/
def torusExt (M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) : Matrix Kˣ Kˣ ℝ :=
  (sqEmb K)ᵀ * M * sqEmb K

/-- The indicator projector `Q₊ = (1 + d₀) / 2` of the squares on the full torus. -/
def torusSqProj (K : Type) [Field K] [Fintype K] [DecidableEq K] : Matrix Kˣ Kˣ ℝ :=
  (1 / 2 : ℝ) • (1 + maskMat K true false)

theorem sqEmb_mul_transpose : sqEmb K * (sqEmb K)ᵀ = 1 := by
  ext a b
  simp only [sqEmb, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases h : a = b
  · subst h; simp
  · simp [h, sqToUnit_injective.ne h]

theorem mem_squareSet_iff_quadraticChar (x : Kˣ) :
    (x : K) ∈ Quartet.squareSet K ↔ quadraticChar K (x : K) = 1 := by
  simp [Quartet.squareSet]

theorem quadraticChar_unit_eq_neg_one {x : Kˣ} (hx : (x : K) ∉ Quartet.squareSet K) :
    quadraticChar K (x : K) = -1 := by
  rw [mem_squareSet_iff_quadraticChar] at hx
  rcases quadraticChar_dichotomy (F := K) (Units.ne_zero x) with h | h
  · exact absurd h hx
  · exact h

theorem torusSqProj_apply (x y : Kˣ) :
    torusSqProj K x y = if x = y ∧ (x : K) ∈ Quartet.squareSet K then 1 else 0 := by
  simp only [torusSqProj, maskMat, maskVal, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, ↓reduceIte]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : (x : K) ∈ Quartet.squareSet K
    · rw [(mem_squareSet_iff_quadraticChar x).mp hx]
      simp [hx]
      norm_num
    · rw [quadraticChar_unit_eq_neg_one hx]
      simp [hx]
  · simp [hxy]

theorem transpose_sqEmb_mul : (sqEmb K)ᵀ * sqEmb K = torusSqProj K := by
  ext x y
  rw [torusSqProj_apply]
  simp only [sqEmb, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero]
  by_cases hx : (x : K) ∈ Quartet.squareSet K
  · rw [Finset.sum_eq_single ⟨x, hx⟩]
    · have hι : sqToUnit (⟨x, hx⟩ : Quartet.squareSet K) = x := Units.ext rfl
      by_cases hxy : x = y
      · subst hxy; simp [hι, hx]
      · simp [hι, hxy]
    · intro b _ hb
      have : sqToUnit b ≠ x := fun h => hb (Subtype.ext (by
        rw [← coe_sqToUnit b, h]))
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hnone : ∀ b : Quartet.squareSet K, sqToUnit b ≠ x := fun b h => hx (by
      rw [← h, coe_sqToUnit]; exact b.property)
    simp [hnone, hx]

theorem torusExt_add (M N : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) :
    torusExt (M + N) = torusExt M + torusExt N := by
  simp only [torusExt, Matrix.mul_add, Matrix.add_mul]

theorem torusExt_sub (M N : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) :
    torusExt (M - N) = torusExt M - torusExt N := by
  simp only [torusExt, Matrix.mul_sub, Matrix.sub_mul]

theorem torusExt_smul (r : ℝ) (M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) :
    torusExt (r • M) = r • torusExt M := by
  simp only [torusExt, Matrix.mul_smul, Matrix.smul_mul]

theorem torusExt_zero : torusExt (0 : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) = 0 :=
  by simp [torusExt]

theorem torusExt_mul (M N : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) :
    torusExt (M * N) = torusExt M * torusExt N := by
  simp only [torusExt, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sqEmb K) (sqEmb K)ᵀ, sqEmb_mul_transpose, Matrix.one_mul]

theorem torusExt_one : torusExt (1 : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) =
    torusSqProj K := by
  rw [torusExt, Matrix.mul_one, transpose_sqEmb_mul]

theorem trace_torusExt (M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) :
    (torusExt M).trace = M.trace := by
  rw [torusExt, Matrix.trace_mul_cycle, sqEmb_mul_transpose, Matrix.one_mul]

/-- Restriction of a full-torus matrix to the square chart. -/
def torusRestrict (X : Matrix Kˣ Kˣ ℝ) : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ :=
  X.submatrix sqToUnit sqToUnit

theorem sqEmb_mul_mul_transpose (X : Matrix Kˣ Kˣ ℝ) :
    sqEmb K * X * (sqEmb K)ᵀ = torusRestrict X := by
  ext a b
  simp only [sqEmb, torusRestrict, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.submatrix_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq]

theorem torusRestrict_add (X Y : Matrix Kˣ Kˣ ℝ) :
    torusRestrict (X + Y) = torusRestrict X + torusRestrict Y := by
  ext a b; simp [torusRestrict]

theorem torusRestrict_smul (r : ℝ) (X : Matrix Kˣ Kˣ ℝ) :
    torusRestrict (r • X) = r • torusRestrict X := by
  ext a b; simp [torusRestrict]

/-- Zero extension of a restriction is the compression `Q₊ X Q₊`. -/
theorem torusExt_torusRestrict (X : Matrix Kˣ Kˣ ℝ) :
    torusExt (torusRestrict X) = torusSqProj K * X * torusSqProj K := by
  rw [← sqEmb_mul_mul_transpose, torusExt, ← transpose_sqEmb_mul]
  simp only [Matrix.mul_assoc]

/-- Restriction undoes zero extension. -/
theorem torusRestrict_torusExt (M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) :
    torusRestrict (torusExt M) = M := by
  rw [← sqEmb_mul_mul_transpose, torusExt]
  simp only [← Matrix.mul_assoc]
  rw [sqEmb_mul_transpose, Matrix.one_mul, Matrix.mul_assoc, sqEmb_mul_transpose, Matrix.mul_one]

/-- A full-torus matrix fixed by `Q₊` on both sides is the zero extension of its restriction. -/
theorem torusExt_torusRestrict_of_fixed (X : Matrix Kˣ Kˣ ℝ)
    (hX : torusSqProj K * X * torusSqProj K = X) :
    torusExt (torusRestrict X) = X := by
  rw [torusExt_torusRestrict, hX]

/-- The trace of a `Q₊`-fixed full-torus matrix equals the trace of its restriction. -/
theorem trace_torusRestrict_of_fixed (X : Matrix Kˣ Kˣ ℝ)
    (hX : torusSqProj K * X * torusSqProj K = X) :
    (torusRestrict X).trace = X.trace := by
  rw [← trace_torusExt, torusExt_torusRestrict_of_fixed X hX]

end TorusExtension

/-! ## Section 2: formal real combinations of open paths -/

section OpenCombos

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- A formal real linear combination of open paths. -/
abbrev OpenCombo := List (ℝ × OpenPath)

/-- Full-torus evaluation `∑ c • evalOpenPath w` of an open-path combination. -/
def evalCombo (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1)
    (L : OpenCombo) : Matrix Kˣ Kˣ ℝ :=
  evalLin (evalOpenPath K hq) L

/-- Concatenation product of open-path combinations. -/
def comboMul (L M : OpenCombo) : OpenCombo :=
  L.flatMap fun t => M.map fun u => (t.1 * u.1, t.2 ++ u.2)

@[simp] theorem evalCombo_nil (hq : Fintype.card K % 4 = 1) : evalCombo K hq [] = 0 := rfl

theorem evalCombo_cons (hq : Fintype.card K % 4 = 1) (t : ℝ × OpenPath) (L : OpenCombo) :
    evalCombo K hq (t :: L) = t.1 • evalOpenPath K hq t.2 + evalCombo K hq L := rfl

theorem evalCombo_append (hq : Fintype.card K % 4 = 1) (L M : OpenCombo) :
    evalCombo K hq (L ++ M) = evalCombo K hq L + evalCombo K hq M :=
  evalLin_append _ L M

theorem evalCombo_scaleCombo (hq : Fintype.card K % 4 = 1) (r : ℝ) (L : OpenCombo) :
    evalCombo K hq (scaleCombo r L) = r • evalCombo K hq L :=
  evalLin_scaleCombo _ r L

theorem evalOpenPath_singleton (hq : Fintype.card K % 4 = 1) (s : OpenLetter) :
    evalOpenPath K hq [s] = evalOpenLetter K hq s := by
  simp [evalOpenPath]

private theorem evalCombo_map_concat (hq : Fintype.card K % 4 = 1) (c : ℝ) (w : OpenPath)
    (M : OpenCombo) :
    evalCombo K hq (M.map fun u => (c * u.1, w ++ u.2)) =
      (c • evalOpenPath K hq w) * evalCombo K hq M := by
  induction M with
  | nil => simp [evalCombo]
  | cons u M ih =>
    rw [List.map_cons, evalCombo_cons, evalCombo_cons, ih, evalOpenPath_append]
    simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm u.1 c]

theorem evalCombo_comboMul (hq : Fintype.card K % 4 = 1) (L M : OpenCombo) :
    evalCombo K hq (comboMul L M) = evalCombo K hq L * evalCombo K hq M := by
  induction L with
  | nil => simp [comboMul, evalCombo]
  | cons t L ih =>
    unfold comboMul at ih ⊢
    rw [List.flatMap_cons, evalCombo_append, evalCombo_map_concat, ih, evalCombo_cons,
      Matrix.add_mul]

/-- The combination `(1/2) ([] + [d₀])` realizing `Q₊`. -/
def qPlusCombo : OpenCombo := [(1 / 2, []), (1 / 2, [.det (.mask true false)])]

theorem evalCombo_qPlusCombo (hq : Fintype.card K % 4 = 1) :
    evalCombo K hq qPlusCombo = torusSqProj K := by
  simp only [evalCombo, qPlusCombo, evalLin_cons, evalLin_nil, evalOpenPath_nil,
    evalOpenPath_singleton, evalOpenLetter, evalDetLetter, add_zero, torusSqProj, smul_add]

/-- The `Q₊`-compression `Q₊ L Q₊` of an open-path combination. -/
def compressCombo (L : OpenCombo) : OpenCombo :=
  comboMul (comboMul qPlusCombo L) qPlusCombo

theorem torusExt_torusRestrict_evalCombo (hq : Fintype.card K % 4 = 1) (L : OpenCombo) :
    torusExt (torusRestrict (evalCombo K hq L)) = evalCombo K hq (compressCombo L) := by
  rw [torusExt_torusRestrict, compressCombo, evalCombo_comboMul, evalCombo_comboMul,
    evalCombo_qPlusCombo]

/-- A square-chart matrix whose zero extension to the full torus `Kˣ` is an exact finite real
combination of `evalOpenPath` words. -/
def OpenLift (hq : Fintype.card K % 4 = 1)
    (M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) : Prop :=
  ∃ L : OpenCombo, torusExt M = evalCombo K hq L

theorem openLift_torusRestrict (hq : Fintype.card K % 4 = 1) (L : OpenCombo) :
    OpenLift hq (torusRestrict (evalCombo K hq L)) :=
  ⟨_, torusExt_torusRestrict_evalCombo hq L⟩

theorem openLift_zero (hq : Fintype.card K % 4 = 1) : OpenLift hq 0 :=
  ⟨[], by rw [torusExt_zero]; rfl⟩

theorem OpenLift.add {hq : Fintype.card K % 4 = 1}
    {M N : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ}
    (hM : OpenLift hq M) (hN : OpenLift hq N) : OpenLift hq (M + N) := by
  obtain ⟨L, hL⟩ := hM
  obtain ⟨L', hL'⟩ := hN
  exact ⟨L ++ L', by rw [torusExt_add, hL, hL', evalCombo_append]⟩

theorem OpenLift.smul {hq : Fintype.card K % 4 = 1}
    {M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ}
    (r : ℝ) (hM : OpenLift hq M) : OpenLift hq (r • M) := by
  obtain ⟨L, hL⟩ := hM
  exact ⟨scaleCombo r L, by rw [torusExt_smul, hL, evalCombo_scaleCombo]⟩

theorem OpenLift.neg {hq : Fintype.card K % 4 = 1}
    {M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ}
    (hM : OpenLift hq M) : OpenLift hq (-M) := by
  simpa using hM.smul (-1)

theorem OpenLift.mul {hq : Fintype.card K % 4 = 1}
    {M N : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ}
    (hM : OpenLift hq M) (hN : OpenLift hq N) : OpenLift hq (M * N) := by
  obtain ⟨L, hL⟩ := hM
  obtain ⟨L', hL'⟩ := hN
  exact ⟨comboMul L L', by rw [torusExt_mul, hL, hL', evalCombo_comboMul]⟩

end OpenCombos

/-! ## Section 3: exact full-torus lifts of `R_j`, `J_sin`, `s`, `Φ_{a,b}` and `P` -/

section GeneratorLifts

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem one_eq_torusRestrict :
    (1 : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) = torusRestrict 1 :=
  (Matrix.submatrix_one _ sqToUnit_injective).symm

/-- The square-chart conference operator is the restriction of the full-torus conference step. -/
theorem sqChartU_eq_torusRestrict :
    Row5FiniteFieldChart.sqChartU K = torusRestrict (confTorusOp K) := rfl

/-- The inversion permutation `R_j` on `Q_q` is the restriction of the full-torus mark
permutation `permTorusMat (swap 0 1)`, which acts on `Kˣ` by `x ↦ x⁻¹`. -/
theorem invPermMat_eq_torusRestrict (hq : Fintype.card K % 4 = 1) :
    invPermMat K hq = torusRestrict (permTorusMat K (Equiv.swap 0 1)) := by
  ext x y
  simp only [invPermMat, torusRestrict, permTorusMat, Matrix.of_apply, Matrix.submatrix_apply,
    coe_sqToUnit]
  have hact : Spectral.pgl2Act (Quartet.permPGL (K := K) (Equiv.swap (0 : Fin 3) 1))
      (some y.val) = some y.val⁻¹ :=
    Row5SineDiagonalization.pgl2Act_swap01_some y.val (Row5FiniteFieldChart.squareSet_ne_zero y)
  have hiff : invSquare hq y = x ↔ y.val⁻¹ = x.val := by
    rw [← Row5SineDiagonalization.invSquare_val hq]
    exact Subtype.ext_iff
  simp only [hact, Option.some_inj]
  by_cases h : invSquare hq y = x
  · simp [h, hiff.mp h]
  · have h' : ¬ y.val⁻¹ = x.val := fun h' => h (hiff.mpr h')
    simp [h, h']

/-- The combination `(1/2) ([] - [R_j])`. -/
def sineCombo : OpenCombo :=
  [(1 / 2, []), (-(1 / 2), [.det (.perm (Equiv.swap 0 1))])]

theorem evalCombo_sineCombo (hq : Fintype.card K % 4 = 1) :
    evalCombo K hq sineCombo = (1 / 2 : ℝ) • (1 - permTorusMat K (Equiv.swap 0 1)) := by
  simp only [evalCombo, sineCombo, evalLin_cons, evalLin_nil, evalOpenPath_nil,
    evalOpenPath_singleton, evalOpenLetter, evalDetLetter, add_zero]
  rw [smul_sub, neg_smul, ← sub_eq_add_neg]

/-- `J_sin = (1/2) (1 - R_j)` is the restriction of `(1/2) ([] - [R_j])`. -/
theorem sineProj_eq_torusRestrict (hq : Fintype.card K % 4 = 1) :
    sineProj K hq = torusRestrict (evalCombo K hq sineCombo) := by
  rw [evalCombo_sineCombo, sineProj, invPermMat_eq_torusRestrict hq, one_eq_torusRestrict]
  rfl

theorem openLift_sineProj (hq : Fintype.card K % 4 = 1) : OpenLift hq (sineProj K hq) := by
  rw [sineProj_eq_torusRestrict hq]
  exact openLift_torusRestrict hq _

/-- The single conference step `[U]`. -/
def confCombo : OpenCombo := [(1, [.det .confStep])]

theorem sqChartU_eq_torusRestrict_combo (hq : Fintype.card K % 4 = 1) :
    Row5FiniteFieldChart.sqChartU K = torusRestrict (evalCombo K hq confCombo) := by
  rw [sqChartU_eq_torusRestrict]
  simp [evalCombo, confCombo, evalOpenPath_singleton, evalOpenLetter, evalDetLetter]

theorem openLift_sqChartU (hq : Fintype.card K % 4 = 1) :
    OpenLift hq (Row5FiniteFieldChart.sqChartU K) := by
  rw [sqChartU_eq_torusRestrict_combo hq]
  exact openLift_torusRestrict hq _

end GeneratorLifts

section MellinLift

attribute [local instance] Row5SineDiagonalization.mulCharFintype
  Row5SineDiagonalization.mulCharDecEq

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The symmetric Mellin multiplier `Φ_{a,b}(h₀, h₁)` is the normalized symmetrization of the
full-torus Mellin multiplier `U_a(h₀/2) U_b(h₁/2)` of `mellinOp`. -/
theorem phiMult_eq_mellinMult (hq : Fintype.card K % 4 = 1) (a b : ℕ) (η : MulChar K ℂ) :
    Row5SineDiagonalization.phiMult hq a b η =
      (1 / (2 * (((a : ℝ) + 1) * ((b : ℝ) + 1)))) *
        (mellinMult K hq a b η + mellinMult K hq b a η) := by
  simp only [Row5SineDiagonalization.phiMult, symChebBasis, chebUHalf,
    Row5SineDiagonalization.mellinH0, Row5SineDiagonalization.mellinH1, mellinMult]
  ring

/-- The sine-space Mellin convolution kernel with multiplier `U_a(h₀/2) U_b(h₁/2)` is the
restriction to `Q_q` of the full-torus Mellin operator `mellinOp a b`. -/
theorem charKernel_mellinMult (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    Row5SineDiagonalization.charKernel (mellinMult K hq a b) =
      torusRestrict (mellinOp K hq a b) := by
  ext x y
  simp only [Row5SineDiagonalization.charKernel, Row5SineDiagonalization.charKernelC, mellinOp,
    torusRestrict, Matrix.of_apply, Matrix.submatrix_apply, coe_sqToUnit]
  have hcard : ((Fintype.card K : ℂ) - 1) = (Fintype.card Kˣ : ℂ) := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [hcard]

/-- The Mellin pair `c ([E_{a,b}] + [E_{b,a}])` with `c = 1 / (2 (a + 1) (b + 1))`. -/
def phiCombo (a b : ℕ) : OpenCombo :=
  [(1 / (2 * (((a : ℝ) + 1) * ((b : ℝ) + 1))), [.mellin a b]),
    (1 / (2 * (((a : ℝ) + 1) * ((b : ℝ) + 1))), [.mellin b a])]

/-- The symmetric Mellin kernel `Φ_{a,b}` on `Q_q` is the restriction of the full-torus combination
`c (E_{a,b} + E_{b,a})`. -/
theorem charKernel_phiMult (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    Row5SineDiagonalization.charKernel (Row5SineDiagonalization.phiMult hq a b) =
      torusRestrict (evalCombo K hq (phiCombo a b)) := by
  set c : ℝ := 1 / (2 * (((a : ℝ) + 1) * ((b : ℝ) + 1)))
  calc Row5SineDiagonalization.charKernel (Row5SineDiagonalization.phiMult hq a b)
      = Row5SineDiagonalization.charKernel
          (fun η => c * (mellinMult K hq a b η + mellinMult K hq b a η)) := by
        congr 1
        funext η
        exact phiMult_eq_mellinMult hq a b η
    _ = c • (Row5SineDiagonalization.charKernel (mellinMult K hq a b) +
          Row5SineDiagonalization.charKernel (mellinMult K hq b a)) := by
        rw [Row5SineDiagonalization.charKernel_smul, Row5SineDiagonalization.charKernel_add]
    _ = torusRestrict (evalCombo K hq (phiCombo a b)) := by
        rw [charKernel_mellinMult, charKernel_mellinMult]
        simp only [evalCombo, phiCombo, evalLin_cons, evalLin_nil, add_zero,
          evalOpenPath_singleton, evalOpenLetter]
        rw [torusRestrict_add, torusRestrict_smul, torusRestrict_smul, smul_add]

theorem openLift_sineCornerMellinPhi (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    OpenLift hq (Row5SineDiagonalization.sineCornerMellinPhi K hq a b).val := by
  change OpenLift hq (sineProj K hq * Row5SineDiagonalization.charKernel
    (Row5SineDiagonalization.phiMult hq a b) * sineProj K hq)
  rw [charKernel_phiMult]
  exact ((openLift_sineProj hq).mul (openLift_torusRestrict hq _)).mul (openLift_sineProj hq)

end MellinLift

section SignLift

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The mask average `D₊ = (1/4) (1 + d₀ + d₁ + d₀ d₁)` as an open-path combination. -/
def dPlusCombo : OpenCombo :=
  [(1 / 4, []), (1 / 4, [.det (.mask true false)]), (1 / 4, [.det (.mask false true)]),
    (1 / 4, [.det (.mask true true)])]

/-- Diagonal entries `(1 + χ(x)) (1 + χ(1 - x)) / 4` of `D₊` on `Kˣ`. -/
def dPlusVal (K : Type) [Field K] [Fintype K] [DecidableEq K] (x : Kˣ) : ℝ :=
  (1 / 4) * ((1 + (quadraticChar K (x : K) : ℝ)) * (1 + (quadraticChar K (1 - (x : K)) : ℝ)))

theorem evalCombo_dPlusCombo (hq : Fintype.card K % 4 = 1) :
    evalCombo K hq dPlusCombo = Matrix.diagonal (dPlusVal K) := by
  ext x y
  simp only [evalCombo, dPlusCombo, evalLin_cons, evalLin_nil, add_zero, evalOpenPath_nil,
    evalOpenPath_singleton, evalOpenLetter, evalDetLetter, maskMat, maskVal, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, dPlusVal, smul_eq_mul]
  by_cases h : x = y
  · subst h; simp; ring
  · simp [h]

/-- The full-torus sign operator `(1/6) ∑_π sgn(π) D₊ R_π D₊`. -/
def signTorus (K : Type) [Field K] [Fintype K] [DecidableEq K] : Matrix Kˣ Kˣ ℝ :=
  (1 / 6 : ℝ) • ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) •
    (Matrix.diagonal (dPlusVal K) * permTorusMat K π * Matrix.diagonal (dPlusVal K))

/-- The open-path combination `(1/6) ∑_π sgn(π) D₊ [R_π] D₊`. -/
def signCombo : OpenCombo :=
  (Finset.univ : Finset (Equiv.Perm (Fin 3))).toList.flatMap fun π =>
    scaleCombo ((1 / 6) * ((Equiv.Perm.sign π : ℤ) : ℝ))
      (comboMul (comboMul dPlusCombo [(1, [.det (.perm π)])]) dPlusCombo)

theorem evalCombo_signCombo (hq : Fintype.card K % 4 = 1) :
    evalCombo K hq signCombo = signTorus K := by
  rw [evalCombo, signCombo, Row5SineDiagonalization.evalLin_flatMap, Finset.sum_map_toList,
    signTorus, Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  change evalCombo K hq (scaleCombo _ _) = _
  rw [evalCombo_scaleCombo, evalCombo_comboMul, evalCombo_comboMul, evalCombo_dPlusCombo,
    smul_smul]
  simp [evalCombo, evalOpenPath_singleton, evalOpenLetter, evalDetLetter]

theorem mem_localSet_iff (x : K) :
    x ∈ Spectral.localSet K ↔ quadraticChar K x = 1 ∧ quadraticChar K (x - 1) = 1 := by
  simp [Spectral.localSet]

theorem dPlusVal_sqToUnit (a : Quartet.squareSet K) :
    dPlusVal K (sqToUnit a) = (1 / 2) * (1 + (quadraticChar K (1 - a.val) : ℝ)) := by
  rw [dPlusVal, coe_sqToUnit, Row5FiniteFieldChart.quadraticChar_squareSet]
  push_cast
  ring

theorem dPlusVal_of_mem (hq : Fintype.card K % 4 = 1) {a : Quartet.squareSet K}
    (ha : a.val ∈ Spectral.localSet K) : dPlusVal K (sqToUnit a) = 1 := by
  rw [dPlusVal_sqToUnit, Paley.Basic.quadraticChar_sub_comm hq, ((mem_localSet_iff _).mp ha).2]
  norm_num

theorem dPlusVal_of_not_mem (hq : Fintype.card K % 4 = 1) {a : Quartet.squareSet K}
    (ha : a.val ∉ Spectral.localSet K) (ha1 : a.val ≠ 1) : dPlusVal K (sqToUnit a) = 0 := by
  have hne : quadraticChar K (a.val - 1) ≠ 1 := fun h =>
    ha ((mem_localSet_iff _).mpr ⟨Row5FiniteFieldChart.quadraticChar_squareSet a, h⟩)
  have hnz : a.val - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hm : quadraticChar K (a.val - 1) = -1 := by
    rcases quadraticChar_dichotomy (F := K) hnz with h | h
    · exact absurd h hne
    · exact h
  rw [dPlusVal_sqToUnit, Paley.Basic.quadraticChar_sub_comm hq, hm]
  norm_num

theorem dPlusVal_of_eq_one {a : Quartet.squareSet K} (ha1 : a.val = 1) :
    dPlusVal K (sqToUnit a) = 1 / 2 := by
  rw [dPlusVal_sqToUnit, ha1, sub_self, quadraticChar_zero]
  norm_num

theorem ne_zero_ne_one_of_mem_localSet {x : K} (hx : x ∈ Spectral.localSet K) :
    x ≠ 0 ∧ x ≠ 1 := by
  obtain ⟨h0, h1⟩ := (mem_localSet_iff x).mp hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, quadraticChar_zero] at h0; exact zero_ne_one h0
  · rw [h, sub_self, quadraticChar_zero] at h1; exact zero_ne_one h1

theorem permTorusMat_sq_eq_zero_of_mem (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    {a b : Quartet.squareSet K} (hb : b.val ∈ Spectral.localSet K)
    (ha : a.val ∉ Spectral.localSet K) :
    permTorusMat K π (sqToUnit a) (sqToUnit b) = 0 := by
  have hs : Spectral.pgl2Act (Quartet.permPGL π) (some b.val) =
      some (Quartet.permLocal hq π ⟨b.val, hb⟩).val := Quartet.permLocal_spec hq π ⟨b.val, hb⟩
  simp only [permTorusMat, Matrix.of_apply, coe_sqToUnit, hs, Option.some_inj]
  rw [ite_eq_right]
  intro h
  exact ha (h ▸ (Quartet.permLocal hq π ⟨b.val, hb⟩).property)

omit [Fintype K] [DecidableEq K] in
theorem pgl2Act_permPGL_some_one (π : Equiv.Perm (Fin 3)) :
    Spectral.pgl2Act (Quartet.permPGL (K := K) π) (some 1) = Quartet.refMark (π 2) :=
  Quartet.pgl2Act_permPGL (K := K) π 2

theorem permTorusMat_sq_eq_zero_of_one (π : Equiv.Perm (Fin 3)) {a b : Quartet.squareSet K}
    (ha : a.val ∈ Spectral.localSet K) (hb1 : b.val = 1) :
    permTorusMat K π (sqToUnit a) (sqToUnit b) = 0 := by
  obtain ⟨ha0, ha1⟩ := ne_zero_ne_one_of_mem_localSet ha
  simp only [permTorusMat, Matrix.of_apply, coe_sqToUnit, hb1, pgl2Act_permPGL_some_one]
  rw [ite_eq_right]
  generalize π 2 = i
  fin_cases i
  · simp [Quartet.refMark]
  · simpa [Quartet.refMark] using fun h => ha0 h.symm
  · simpa [Quartet.refMark] using fun h => ha1 h.symm

theorem permTorusMat_sq_one_one (π : Equiv.Perm (Fin 3)) {a b : Quartet.squareSet K}
    (ha1 : a.val = 1) (hb1 : b.val = 1) :
    permTorusMat K π (sqToUnit a) (sqToUnit b) = if π 2 = 2 then 1 else 0 := by
  simp only [permTorusMat, Matrix.of_apply, coe_sqToUnit, ha1, hb1, pgl2Act_permPGL_some_one]
  have hiff : Quartet.refMark (K := K) (π 2) = some 1 ↔ π 2 = 2 :=
    ⟨fun h => Quartet.refMark_injective (h.trans (rfl : (some 1 : Option K) =
      Quartet.refMark 2)), fun h => by rw [h]; rfl⟩
  by_cases h : π 2 = 2
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-- The signed count of the permutations of the three marks fixing the mark `1` vanishes. -/
theorem sum_sign_fix_two :
    (∑ π : Equiv.Perm (Fin 3), if π 2 = 2 then ((Equiv.Perm.sign π : ℤ) : ℝ) else 0) = 0 := by
  set σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  set f : Equiv.Perm (Fin 3) → ℝ := fun π => if π 2 = 2 then ((Equiv.Perm.sign π : ℤ) : ℝ) else 0
  have hσ2 : ∀ i : Fin 3, σ i = 2 ↔ i = 2 := by decide
  have hflip : ∀ π, f (σ * π) = -f π := fun π => by
    simp only [f, Equiv.Perm.coe_mul, Function.comp_apply, hσ2, Equiv.Perm.sign_mul]
    have hs : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap (by decide)
    rw [hs]
    split_ifs <;> push_cast <;> ring
  have hsum := Equiv.sum_comp (Equiv.mulLeft σ) f
  simp only [Equiv.coe_mulLeft, hflip, Finset.sum_neg_distrib] at hsum
  change (∑ π, f π) = 0
  linarith

/-- Exact full-torus lift of the sign projection: `P = (1/6) ∑_π sgn(π) D₊ R_π D₊` restricted to
`Q_q`. The mark `1 ∈ Q_q` carries `D₊(1) = 1/2`, but its contributions cancel in the signed sum. -/
theorem ambientSignProj_eq_torusRestrict (hq : Fintype.card K % 4 = 1) :
    ambientSignProj K = torusRestrict (signTorus K) := by
  ext a b
  simp only [torusRestrict, Matrix.submatrix_apply, signTorus, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal, ambientSignProj,
    embedLocalToSquare, Matrix.of_apply]
  by_cases ha : a.val ∈ Spectral.localSet K
  · by_cases hb : b.val ∈ Spectral.localSet K
    · rw [dite_eq_left ha, dite_eq_left hb, dPlusVal_of_mem hq ha, dPlusVal_of_mem hq hb]
      simp only [Quartet.signProj, Quartet.permMat, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.of_apply, smul_eq_mul, one_mul, mul_one]
      rfl
    · rw [dite_eq_left ha, dite_eq_right hb]
      by_cases hb1 : b.val = 1
      · simp [permTorusMat_sq_eq_zero_of_one _ ha hb1]
      · simp [dPlusVal_of_not_mem hq hb hb1]
  · rw [dite_eq_right ha]
    by_cases ha1 : a.val = 1
    · by_cases hb : b.val ∈ Spectral.localSet K
      · simp [permTorusMat_sq_eq_zero_of_mem hq _ hb ha]
      · by_cases hb1 : b.val = 1
        · simp only [permTorusMat_sq_one_one _ ha1 hb1, dPlusVal_of_eq_one ha1,
            dPlusVal_of_eq_one hb1]
          have h := sum_sign_fix_two
          have hrw : ∀ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) *
              (1 / 2 * (if π 2 = 2 then (1 : ℝ) else 0) * (1 / 2)) =
              (1 / 4) * (if π 2 = 2 then ((Equiv.Perm.sign π : ℤ) : ℝ) else 0) := fun π => by
            split_ifs <;> ring
          rw [Finset.sum_congr rfl fun π _ => hrw π, ← Finset.mul_sum, h]
          norm_num
        · simp [dPlusVal_of_not_mem hq hb hb1]
    · simp [dPlusVal_of_not_mem hq ha ha1]

theorem openLift_ambientSignProj (hq : Fintype.card K % 4 = 1) :
    OpenLift hq (ambientSignProj K) := by
  rw [ambientSignProj_eq_torusRestrict hq, ← evalCombo_signCombo hq]
  exact openLift_torusRestrict hq _

end SignLift

/-! ## Section 4: bounded lifts and the shape of the lifted words -/

section PathShapes

/-- An open path made only of deterministic letters (masks, mark permutations, conference
steps). -/
def IsDetPath (w : OpenPath) : Prop := ∀ s ∈ w, ∃ l : DetLetter, s = .det l

/-- An open path with exactly one Mellin insertion `E_{a,b}`, `a + b > 0`, and deterministic
letters elsewhere. -/
def IsSingleMellinPath (w : OpenPath) : Prop :=
  ∃ g₁ g₂ : OpenPath, ∃ a b : ℕ, 0 < a + b ∧ IsDetPath g₁ ∧ IsDetPath g₂ ∧
    w = g₁ ++ OpenLetter.mellin a b :: g₂

theorem isDetPath_nil : IsDetPath [] := fun _ h => absurd h List.not_mem_nil

theorem isDetPath_singleton (l : DetLetter) : IsDetPath [.det l] := fun _ hs =>
  ⟨l, List.mem_singleton.mp hs⟩

theorem isDetPath_append {u v : OpenPath} (hu : IsDetPath u) (hv : IsDetPath v) :
    IsDetPath (u ++ v) := fun s hs => by
  rcases List.mem_append.mp hs with h | h
  exacts [hu s h, hv s h]

theorem IsSingleMellinPath.det_append {u v : OpenPath} (hu : IsDetPath u)
    (hv : IsSingleMellinPath v) : IsSingleMellinPath (u ++ v) := by
  obtain ⟨g₁, g₂, a, b, hab, h1, h2, rfl⟩ := hv
  exact ⟨u ++ g₁, g₂, a, b, hab, isDetPath_append hu h1, h2, by simp⟩

theorem IsSingleMellinPath.append_det {u v : OpenPath} (hu : IsSingleMellinPath u)
    (hv : IsDetPath v) : IsSingleMellinPath (u ++ v) := by
  obtain ⟨g₁, g₂, a, b, hab, h1, h2, rfl⟩ := hu
  exact ⟨g₁, g₂ ++ v, a, b, hab, h1, isDetPath_append h2 hv, by simp⟩

/-- Deterministic paths carry no insertion, so `thm:open` (`OpenWordCancellationStmt`) never
applies to them: deterministic marginals need `lem:rule`, not `thm:open`. -/
theorem not_admissible_of_isDetPath {w : OpenPath} (hw : IsDetPath w) :
    ¬ AdmissibleOpenPath w := by
  rintro ⟨⟨s, hs, hins⟩, _⟩
  obtain ⟨l, rfl⟩ := hw s hs
  simp [OpenLetter.isInsertion] at hins

private theorem admissibleFrom_det_append {g : OpenPath} (hg : IsDetPath g) :
    ∀ (prev : Option Bool) (gap : List DetLetter) (rest : OpenPath),
      (∀ gap' : List DetLetter, AdmissibleFrom prev gap' rest) →
        AdmissibleFrom prev gap (g ++ rest) := by
  induction g with
  | nil => exact fun prev gap rest h => h gap
  | cons s g ih =>
    intro prev gap rest h
    obtain ⟨l, rfl⟩ := hg s List.mem_cons_self
    exact ih (fun t ht => hg t (List.mem_cons_of_mem _ ht)) prev (gap ++ [l]) rest h

/-- A path with a single Mellin insertion `E_{a,b}` (`a + b > 0`) between deterministic words is
admissible in the sense of `lem:restricted`: no gap condition is triggered. -/
theorem IsSingleMellinPath.admissible {w : OpenPath} (hw : IsSingleMellinPath w) :
    AdmissibleOpenPath w := by
  obtain ⟨g₁, g₂, a, b, hab, h1, h2, rfl⟩ := hw
  refine ⟨⟨.mellin a b, by simp, rfl⟩, ?_⟩
  refine admissibleFrom_det_append h1 none [] _ fun gap' => ?_
  refine ⟨hab, fun h => absurd h (by simp), ?_⟩
  simpa using admissibleFrom_det_append h2 (some false) [] [] fun _ => trivial

end PathShapes

section BoundedLifts

/-- A combination with `l¹` weight at most `W`, each of whose words satisfies `P` and has
complexity at most `Lc`. -/
def ComboBound (P : OpenPath → Prop) (L : OpenCombo) (W : ℝ) (Lc : ℕ) : Prop :=
  l1Weight L ≤ W ∧ ∀ t ∈ L, P t.2 ∧ wordComplexity t.2 ≤ Lc

theorem l1Weight_map_concat (c : ℝ) (w : OpenPath) (M : OpenCombo) :
    l1Weight (M.map fun u => (c * u.1, w ++ u.2)) = |c| * l1Weight M := by
  induction M with
  | nil => simp
  | cons u M ih => simp only [List.map_cons, l1Weight_cons, ih, abs_mul, mul_add]

theorem l1Weight_comboMul_le (L M : OpenCombo) :
    l1Weight (comboMul L M) ≤ l1Weight L * l1Weight M :=
  l1Weight_flatMap_le L _ _ fun _ _ => (l1Weight_map_concat _ _ _).le

theorem mem_comboMul {L M : OpenCombo} {v : ℝ × OpenPath} (hv : v ∈ comboMul L M) :
    ∃ t ∈ L, ∃ u ∈ M, v = (t.1 * u.1, t.2 ++ u.2) := by
  simp only [comboMul, List.mem_flatMap, List.mem_map] at hv
  obtain ⟨t, ht, u, hu, rfl⟩ := hv
  exact ⟨t, ht, u, hu, rfl⟩

theorem ComboBound.mono {P : OpenPath → Prop} {L : OpenCombo} {W W' : ℝ} {Lc Lc' : ℕ}
    (h : ComboBound P L W Lc) (hW : W ≤ W') (hL : Lc ≤ Lc') : ComboBound P L W' Lc' :=
  ⟨h.1.trans hW, fun t ht => ⟨(h.2 t ht).1, (h.2 t ht).2.trans hL⟩⟩

theorem ComboBound.mul {P Q R : OpenPath → Prop} (hPQ : ∀ u v, P u → Q v → R (u ++ v))
    {L M : OpenCombo} {W W' : ℝ} {Lc Lc' : ℕ}
    (hL : ComboBound P L W Lc) (hM : ComboBound Q M W' Lc') :
    ComboBound R (comboMul L M) (W * W') (Lc + Lc') := by
  refine ⟨(l1Weight_comboMul_le L M).trans
    (mul_le_mul hL.1 hM.1 (l1Weight_nonneg _) ((l1Weight_nonneg _).trans hL.1)), fun v hv => ?_⟩
  obtain ⟨t, ht, u, hu, rfl⟩ := mem_comboMul hv
  refine ⟨hPQ _ _ (hL.2 t ht).1 (hM.2 u hu).1, ?_⟩
  rw [wordComplexity_append]
  exact Nat.add_le_add (hL.2 t ht).2 (hM.2 u hu).2

theorem ComboBound.append {P : OpenPath → Prop} {L M : OpenCombo} {W W' : ℝ} {Lc Lc' : ℕ}
    (hL : ComboBound P L W Lc) (hM : ComboBound P M W' Lc') :
    ComboBound P (L ++ M) (W + W') (max Lc Lc') := by
  refine ⟨by rw [l1Weight_append]; exact add_le_add hL.1 hM.1, fun t ht => ?_⟩
  rcases List.mem_append.mp ht with h | h
  · exact ⟨(hL.2 t h).1, (hL.2 t h).2.trans (le_max_left _ _)⟩
  · exact ⟨(hM.2 t h).1, (hM.2 t h).2.trans (le_max_right _ _)⟩

theorem ComboBound.scale {P : OpenPath → Prop} {L : OpenCombo} {W : ℝ} {Lc : ℕ} (r : ℝ)
    (hL : ComboBound P L W Lc) : ComboBound P (scaleCombo r L) (|r| * W) Lc := by
  refine ⟨by rw [l1Weight_scaleCombo]; exact mul_le_mul_of_nonneg_left hL.1 (abs_nonneg r),
    fun t ht => ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_scaleCombo.mp ht
  exact hL.2 u hu

theorem ComboBound.flatMap {α : Type*} {P : OpenPath → Prop} (l : List α)
    (f : α → OpenCombo) {W : ℝ} {Lc : ℕ} (hf : ∀ x ∈ l, ComboBound P (f x) W Lc) :
    ComboBound P (l.flatMap f) (l.length * W) Lc := by
  induction l with
  | nil => exact ⟨by simp, fun t ht => by simp at ht⟩
  | cons x l ih =>
    have h := (hf x List.mem_cons_self).append (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_cons]
    refine h.mono ?_ (by simp)
    rw [List.length_cons]
    push_cast
    linarith

theorem comboBound_qPlusCombo : ComboBound IsDetPath qPlusCombo 1 1 := by
  refine ⟨by norm_num [qPlusCombo, l1Weight], fun t ht => ?_⟩
  simp only [qPlusCombo, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨isDetPath_nil, by simp [wordComplexity]⟩
  · exact ⟨isDetPath_singleton _, by simp [wordComplexity, OpenLetter.complexity]⟩

/-- `Q₊`-compression adds two deterministic letters and does not increase the weight. -/
theorem ComboBound.compress {P : OpenPath → Prop}
    (hl : ∀ u v, IsDetPath u → P v → P (u ++ v)) (hr : ∀ u v, P u → IsDetPath v → P (u ++ v))
    {L : OpenCombo} {W : ℝ} {Lc : ℕ} (hL : ComboBound P L W Lc) :
    ComboBound P (compressCombo L) W (Lc + 2) := by
  have h := (comboBound_qPlusCombo.mul hl hL).mul hr comboBound_qPlusCombo
  exact h.mono (by simp) (by omega)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- A bounded lift: the zero extension of `M` is `evalCombo L` for a combination `L` with
`ComboBound P L W Lc`. -/
def BLift (hq : Fintype.card K % 4 = 1) (P : OpenPath → Prop)
    (M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) (W : ℝ) (Lc : ℕ) : Prop :=
  ∃ L : OpenCombo, torusExt M = evalCombo K hq L ∧ ComboBound P L W Lc

theorem BLift.mono {hq : Fintype.card K % 4 = 1} {P : OpenPath → Prop}
    {M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ} {W W' : ℝ} {Lc Lc' : ℕ}
    (h : BLift hq P M W Lc) (hW : W ≤ W') (hL : Lc ≤ Lc') : BLift hq P M W' Lc' := by
  obtain ⟨L, hL', hB⟩ := h
  exact ⟨L, hL', hB.mono hW hL⟩

theorem BLift.mul {hq : Fintype.card K % 4 = 1} {P Q R : OpenPath → Prop}
    (hPQ : ∀ u v, P u → Q v → R (u ++ v))
    {M N : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ} {W W' : ℝ} {Lc Lc' : ℕ}
    (hM : BLift hq P M W Lc) (hN : BLift hq Q N W' Lc') :
    BLift hq R (M * N) (W * W') (Lc + Lc') := by
  obtain ⟨L, hL, hB⟩ := hM
  obtain ⟨L', hL', hB'⟩ := hN
  exact ⟨comboMul L L', by rw [torusExt_mul, hL, hL', evalCombo_comboMul], hB.mul hPQ hB'⟩

theorem BLift.add {hq : Fintype.card K % 4 = 1} {P : OpenPath → Prop}
    {M N : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ} {W W' : ℝ} {Lc Lc' : ℕ}
    (hM : BLift hq P M W Lc) (hN : BLift hq P N W' Lc') :
    BLift hq P (M + N) (W + W') (max Lc Lc') := by
  obtain ⟨L, hL, hB⟩ := hM
  obtain ⟨L', hL', hB'⟩ := hN
  exact ⟨L ++ L', by rw [torusExt_add, hL, hL', evalCombo_append], hB.append hB'⟩

theorem BLift.smul {hq : Fintype.card K % 4 = 1} {P : OpenPath → Prop}
    {M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ} {W : ℝ} {Lc : ℕ} (r : ℝ)
    (hM : BLift hq P M W Lc) : BLift hq P (r • M) (|r| * W) Lc := by
  obtain ⟨L, hL, hB⟩ := hM
  exact ⟨scaleCombo r L, by rw [torusExt_smul, hL, evalCombo_scaleCombo], hB.scale r⟩

theorem BLift.sub {hq : Fintype.card K % 4 = 1} {P : OpenPath → Prop}
    {M N : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ} {W W' : ℝ} {Lc Lc' : ℕ}
    (hM : BLift hq P M W Lc) (hN : BLift hq P N W' Lc') :
    BLift hq P (M - N) (W + W') (max Lc Lc') := by
  have h := hM.add (hN.smul (-1))
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  simpa using h

theorem BLift.toOpenLift {hq : Fintype.card K % 4 = 1} {P : OpenPath → Prop}
    {M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ} {W : ℝ} {Lc : ℕ}
    (h : BLift hq P M W Lc) : OpenLift hq M := by
  obtain ⟨L, hL, -⟩ := h
  exact ⟨L, hL⟩

theorem bLift_torusRestrict (hq : Fintype.card K % 4 = 1) {P : OpenPath → Prop}
    (hl : ∀ u v, IsDetPath u → P v → P (u ++ v)) (hr : ∀ u v, P u → IsDetPath v → P (u ++ v))
    {L : OpenCombo} {W : ℝ} {Lc : ℕ} (hL : ComboBound P L W Lc) :
    BLift hq P (torusRestrict (evalCombo K hq L)) W (Lc + 2) :=
  ⟨_, torusExt_torusRestrict_evalCombo hq L, hL.compress hl hr⟩

private theorem detL : ∀ u v : OpenPath, IsDetPath u → IsDetPath v → IsDetPath (u ++ v) :=
  fun _ _ => isDetPath_append

theorem comboBound_sineCombo : ComboBound IsDetPath sineCombo 1 1 := by
  refine ⟨by norm_num [sineCombo, l1Weight], fun t ht => ?_⟩
  simp only [sineCombo, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨isDetPath_nil, by simp [wordComplexity]⟩
  · exact ⟨isDetPath_singleton _, by simp [wordComplexity, OpenLetter.complexity]⟩

theorem bLift_sineProj (hq : Fintype.card K % 4 = 1) : BLift hq IsDetPath (sineProj K hq) 1 3 := by
  rw [sineProj_eq_torusRestrict hq]
  exact bLift_torusRestrict hq detL detL comboBound_sineCombo

theorem bLift_sqChartU (hq : Fintype.card K % 4 = 1) :
    BLift hq IsDetPath (Row5FiniteFieldChart.sqChartU K) 1 3 := by
  rw [sqChartU_eq_torusRestrict_combo hq]
  refine bLift_torusRestrict hq detL detL ⟨by norm_num [confCombo, l1Weight], fun t ht => ?_⟩
  simp only [confCombo, List.mem_singleton] at ht
  subst ht
  exact ⟨isDetPath_singleton _, by simp [wordComplexity, OpenLetter.complexity]⟩

theorem comboBound_dPlusCombo : ComboBound IsDetPath dPlusCombo 1 1 := by
  refine ⟨by norm_num [dPlusCombo, l1Weight], fun t ht => ?_⟩
  simp only [dPlusCombo, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨isDetPath_nil, by simp [wordComplexity]⟩
  all_goals exact ⟨isDetPath_singleton _, by simp [wordComplexity, OpenLetter.complexity]⟩

theorem comboBound_signCombo : ComboBound IsDetPath signCombo 1 3 := by
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin 3))).toList.length : ℝ) = 6 := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num
  have h := ComboBound.flatMap (P := IsDetPath) (W := 1 / 6) (Lc := 3)
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).toList
    (fun π => scaleCombo ((1 / 6) * ((Equiv.Perm.sign π : ℤ) : ℝ))
      (comboMul (comboMul dPlusCombo [(1, [.det (.perm π)])]) dPlusCombo)) fun π _ => by
    have hπ : ComboBound IsDetPath [(1, [OpenLetter.det (.perm π)])] 1 1 := by
      refine ⟨by norm_num [l1Weight], fun t ht => ?_⟩
      simp only [List.mem_singleton] at ht
      subst ht
      exact ⟨isDetPath_singleton _, by simp [wordComplexity, OpenLetter.complexity]⟩
    have hm := ((comboBound_dPlusCombo.mul detL hπ).mul detL comboBound_dPlusCombo).scale
      ((1 / 6) * ((Equiv.Perm.sign π : ℤ) : ℝ))
    have hs : |((Equiv.Perm.sign π : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    refine hm.mono ?_ (by omega)
    rw [abs_mul, hs]
    norm_num
  rw [hcard] at h
  exact h.mono (by norm_num) le_rfl

theorem bLift_ambientSignProj (hq : Fintype.card K % 4 = 1) :
    BLift hq IsDetPath (ambientSignProj K) 1 5 := by
  rw [ambientSignProj_eq_torusRestrict hq, ← evalCombo_signCombo hq]
  exact bLift_torusRestrict hq detL detL comboBound_signCombo

end BoundedLifts

/-! ## Section 5: lifts of `s`, `T_k(s)`, `Φ_{a,b}` and Mellin words; the liftable corner -/

section CornerLifts

attribute [local instance] Row5SineDiagonalization.mulCharFintype
  Row5SineDiagonalization.mulCharDecEq

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

private theorem detL' : ∀ u v : OpenPath, IsDetPath u → IsDetPath v → IsDetPath (u ++ v) :=
  fun _ _ => isDetPath_append

private theorem singleL :
    ∀ u v : OpenPath, IsDetPath u → IsSingleMellinPath v → IsSingleMellinPath (u ++ v) :=
  fun _ _ hu hv => hv.det_append hu

private theorem singleR :
    ∀ u v : OpenPath, IsSingleMellinPath u → IsDetPath v → IsSingleMellinPath (u ++ v) :=
  fun _ _ hu hv => hu.append_det hv

theorem complexity_mellin_le (a b : ℕ) : OpenLetter.complexity (.mellin a b) ≤ a + b + 2 := by
  simp only [OpenLetter.complexity]
  split_ifs <;> omega

theorem comboBound_phiCombo {a b : ℕ} (hab : 0 < a + b) :
    ComboBound IsSingleMellinPath (phiCombo a b) 1 (a + b + 2) := by
  have h1 : (1 : ℝ) ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith [(a.cast_nonneg : (0 : ℝ) ≤ a)])
      (by linarith [(b.cast_nonneg : (0 : ℝ) ≤ b)])
  have hc : |1 / (2 * (((a : ℝ) + 1) * ((b : ℝ) + 1)))| ≤ 1 / 2 := by
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨?_, fun t ht => ?_⟩
  · simp only [phiCombo, l1Weight_cons, l1Weight_nil, add_zero]
    linarith
  · simp only [phiCombo, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨⟨[], [], a, b, hab, isDetPath_nil, isDetPath_nil, rfl⟩, ?_⟩
      simpa [wordComplexity] using complexity_mellin_le a b
    · refine ⟨⟨[], [], b, a, by omega, isDetPath_nil, isDetPath_nil, rfl⟩, ?_⟩
      have := complexity_mellin_le b a
      simp only [wordComplexity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      omega

theorem bLift_charKernel_phiMult (hq : Fintype.card K % 4 = 1) {a b : ℕ} (hab : 0 < a + b) :
    BLift hq IsSingleMellinPath
      (Row5SineDiagonalization.charKernel (Row5SineDiagonalization.phiMult hq a b)) 1
      (a + b + 4) := by
  rw [charKernel_phiMult]
  exact bLift_torusRestrict hq singleL singleR (comboBound_phiCombo hab)

/-- `Φ_{a,b}` (`a + b > 0`) lifts to single-Mellin admissible paths of complexity
`≤ a + b + 10` with total weight `≤ 1`. -/
theorem bLift_sineCornerMellinPhi (hq : Fintype.card K % 4 = 1) {a b : ℕ} (hab : 0 < a + b) :
    BLift hq IsSingleMellinPath (Row5SineDiagonalization.sineCornerMellinPhi K hq a b).val 1
      (a + b + 10) := by
  change BLift hq _ (sineProj K hq * Row5SineDiagonalization.charKernel
    (Row5SineDiagonalization.phiMult hq a b) * sineProj K hq) _ _
  have h := ((bLift_sineProj hq).mul singleL (bLift_charKernel_phiMult hq hab)).mul singleR
    (bLift_sineProj hq)
  exact h.mono (by norm_num) (by omega)

/-- The base generator `s = J_sin Q₊ U Q₊` lifts to deterministic paths. -/
theorem bLift_sineCornerS (hq : Fintype.card K % 4 = 1) :
    BLift hq IsDetPath (Row5FiniteFieldChart.sineCornerS K hq).val 1 6 := by
  rw [Row5FiniteFieldChart.sineCornerS_val]
  simpa using (bLift_sineProj hq).mul detL' (bLift_sqChartU hq)

/-- The three-term Chebyshev recurrence `T_{k+2}(s) = 2 s T_{k+1}(s) - T_k(s)`. -/
theorem evalChebT_add_two {A : Type*} [Ring A] [Algebra ℝ A] (s : A) (k : ℕ) :
    evalChebT s (k + 2) = (2 : ℝ) • (s * evalChebT s (k + 1)) - evalChebT s k := by
  unfold evalChebT
  rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
    show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring,
    Polynomial.Chebyshev.T_add_two]
  simp only [map_sub, map_mul, Polynomial.aeval_X, map_ofNat]
  rw [mul_assoc, two_mul, two_smul]

private theorem bLift_evalChebT_pair (hq : Fintype.card K % 4 = 1) : ∀ k : ℕ,
    BLift hq IsDetPath (evalChebT (Row5FiniteFieldChart.sineCornerS K hq) k).val (3 ^ k)
        (6 * k + 3) ∧
      BLift hq IsDetPath (evalChebT (Row5FiniteFieldChart.sineCornerS K hq) (k + 1)).val
        (3 ^ (k + 1)) (6 * (k + 1) + 3)
  | 0 => by
    refine ⟨?_, ?_⟩
    · rw [evalChebT_zero]
      simpa using bLift_sineProj hq
    · rw [Row5FiniteFieldChart.evalChebT_one']
      exact (bLift_sineCornerS hq).mono (by norm_num) (by norm_num)
  | k + 1 => by
    obtain ⟨h0, h1⟩ := bLift_evalChebT_pair hq k
    refine ⟨h1, ?_⟩
    rw [show k + 1 + 1 = k + 2 from rfl, evalChebT_add_two]
    have h := (((bLift_sineCornerS hq).mul detL' h1).smul 2).sub h0
    simp only [SineCorner.val_sub, SineCorner.val_smul, SineCorner.val_mul]
    refine h.mono ?_ (by omega)
    rw [abs_two, pow_succ, pow_succ, pow_succ]
    have : (0 : ℝ) ≤ 3 ^ k := by positivity
    nlinarith

/-- `T_k(s)` lifts to deterministic paths with weight `≤ 3^k` and complexity `≤ 6 k + 3`. -/
theorem bLift_evalChebT_sineCornerS (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    BLift hq IsDetPath (evalChebT (Row5FiniteFieldChart.sineCornerS K hq) k).val (3 ^ k)
      (6 * k + 3) :=
  (bLift_evalChebT_pair hq k).1

/-- Every Mellin word `T_j(s) Φ_{a,b}` with `a + b > 0` lifts to single-Mellin admissible paths
with weight `≤ 3^j` and complexity `≤ 6 j + a + b + 13`. -/
theorem bLift_mellinWord (hq : Fintype.card K % 4 = 1) (j : ℕ) {a b : ℕ} (hab : 0 < a + b) :
    BLift hq IsSingleMellinPath (evalChebT (Row5FiniteFieldChart.sineCornerS K hq) j *
      Row5SineDiagonalization.sineCornerMellinPhi K hq a b).val (3 ^ j) (6 * j + a + b + 13) := by
  rw [SineCorner.val_mul]
  have h := (bLift_evalChebT_sineCornerS hq j).mul singleL (bLift_sineCornerMellinPhi hq hab)
  exact h.mono (by simp) (by omega)

/-- The sign projection lifts to deterministic paths. -/
theorem bLift_sineCornerSignProj (hq : Fintype.card K % 4 = 1) :
    BLift hq IsDetPath (sineCornerSignProj K hq).val 1 5 :=
  bLift_ambientSignProj hq

/-- The subalgebra of the sine corner whose elements lift exactly to finite real combinations of
full-torus open-path words. -/
def openLiftSubalg (hq : Fintype.card K % 4 = 1) : Subalgebra ℝ (SineCorner K hq) where
  carrier := {M | OpenLift hq M.val}
  mul_mem' hM hN := OpenLift.mul hM hN
  one_mem' := openLift_sineProj hq
  add_mem' hM hN := OpenLift.add hM hN
  zero_mem' := openLift_zero hq
  algebraMap_mem' r := (openLift_sineProj hq).smul r

theorem mem_openLiftSubalg {hq : Fintype.card K % 4 = 1} {M : SineCorner K hq} :
    M ∈ openLiftSubalg hq ↔ OpenLift hq M.val := Iff.rfl

theorem sineCornerS_mem_openLiftSubalg (hq : Fintype.card K % 4 = 1) :
    Row5FiniteFieldChart.sineCornerS K hq ∈ openLiftSubalg hq :=
  (bLift_sineCornerS hq).toOpenLift

theorem sineCornerSignProj_mem_openLiftSubalg (hq : Fintype.card K % 4 = 1) :
    sineCornerSignProj K hq ∈ openLiftSubalg hq :=
  (bLift_sineCornerSignProj hq).toOpenLift

theorem sineCornerMellinPhi_mem_openLiftSubalg (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    Row5SineDiagonalization.sineCornerMellinPhi K hq a b ∈ openLiftSubalg hq :=
  openLift_sineCornerMellinPhi hq a b

/-- The whole algebra generated by `s`, `P` and all `Φ_{a,b}` lifts to open-path combinations:
every deterministic word, Mellin word and (centered) alternating word of the Row 5 system does. -/
theorem adjoin_le_openLiftSubalg (hq : Fintype.card K % 4 = 1) :
    Algebra.adjoin ℝ ({Row5FiniteFieldChart.sineCornerS K hq, sineCornerSignProj K hq} ∪
      Set.range (fun ab : ℕ × ℕ => Row5SineDiagonalization.sineCornerMellinPhi K hq ab.1 ab.2)) ≤
      openLiftSubalg hq := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨ab, rfl⟩)
  · rcases hx with rfl | rfl
    · exact sineCornerS_mem_openLiftSubalg hq
    · exact sineCornerSignProj_mem_openLiftSubalg hq
  · exact sineCornerMellinPhi_mem_openLiftSubalg hq ab.1 ab.2

theorem evalChebT_mem_openLiftSubalg (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    evalChebT (Row5FiniteFieldChart.sineCornerS K hq) k ∈ openLiftSubalg hq :=
  (bLift_evalChebT_sineCornerS hq k).toOpenLift

theorem evalDetTail_mem_openLiftSubalg (hq : Fintype.card K % 4 = 1) (l : List ℕ) :
    evalDetTail (Row5FiniteFieldChart.sineCornerS K hq) (sineCornerSignProj K hq) l ∈
      openLiftSubalg hq := by
  induction l with
  | nil => exact Subalgebra.one_mem _
  | cons j l ih =>
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (sineCornerSignProj_mem_openLiftSubalg hq) (evalChebT_mem_openLiftSubalg hq j)) ih

/-- Every deterministic word `T_{j₀}(s) P T_{j₁}(s) ⋯ P T_{j_k}(s)` lifts to the full torus. -/
theorem evalDetWord_mem_openLiftSubalg (hq : Fintype.card K % 4 = 1) (w : DetWord) :
    evalDetWord (Row5FiniteFieldChart.sineCornerS K hq) (sineCornerSignProj K hq) w ∈
      openLiftSubalg hq :=
  Subalgebra.mul_mem _ (evalChebT_mem_openLiftSubalg hq w.1)
    (evalDetTail_mem_openLiftSubalg hq w.2)

/-- Deterministic words lift to combinations of purely deterministic paths, none of which is
admissible: `thm:open` gives no information on deterministic marginals (`lem:rule` is needed). -/
theorem evalDetWord_lift_not_admissible (hq : Fintype.card K % 4 = 1) (w : DetWord) :
    ∃ L : OpenCombo,
      torusExt (evalDetWord (Row5FiniteFieldChart.sineCornerS K hq)
        (sineCornerSignProj K hq) w).val = evalCombo K hq L ∧
      ∀ t ∈ L, IsDetPath t.2 ∧ ¬ AdmissibleOpenPath t.2 := by
  have htail : ∀ l : List ℕ, ∃ W : ℝ, ∃ Lc : ℕ, BLift hq IsDetPath
      (evalDetTail (Row5FiniteFieldChart.sineCornerS K hq) (sineCornerSignProj K hq) l).val
        W Lc := by
    intro l
    induction l with
    | nil => exact ⟨1, 3, bLift_sineProj hq⟩
    | cons j l ih =>
      obtain ⟨W, Lc, h⟩ := ih
      exact ⟨_, _, ((bLift_sineCornerSignProj hq).mul detL'
        (bLift_evalChebT_sineCornerS hq j)).mul detL' h⟩
  obtain ⟨W, Lc, h⟩ := htail w.2
  obtain ⟨L, hL, hB⟩ := (bLift_evalChebT_sineCornerS hq w.1).mul detL' h
  exact ⟨L, hL, fun t ht => ⟨(hB.2 t ht).1, not_admissible_of_isDetPath (hB.2 t ht).1⟩⟩

end CornerLifts

/-! ## Section 6: the exact trace bridge `τ_p = (|Kˣ| / |D_p|) · openPathNormTrace` -/

section TraceBridge

variable (p : ℕ) [Fact p.Prime]

/-- The normalization factor `|Kˣ| / |D_p|` between the sine-corner trace and the full-torus
normalized trace. -/
def torusFactor : ℝ :=
  (Fintype.card (ZMod p)ˣ : ℝ) / ((Spectral.localSet (ZMod p)).card : ℝ)

variable {p}

theorem torusFactor_nonneg : 0 ≤ torusFactor p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `|Kˣ| / |D_p| = 4 (p - 1) / (p - 5)`. -/
theorem torusFactor_eq (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    torusFactor p = 4 * ((p : ℝ) - 1) / ((p : ℝ) - 5) := by
  have hD : 4 * (Spectral.localSet (ZMod p)).card = p - 5 := by
    simpa [ZMod.card] using
      Spectral.four_mul_card_localSet (Row5SineDiagonalization.card_zmod_mod_four p hp)
  have hDr : ((Spectral.localSet (ZMod p)).card : ℝ) = ((p : ℝ) - 5) / 4 := by
    have h : ((4 * (Spectral.localSet (ZMod p)).card : ℕ) : ℝ) = ((p - 5 : ℕ) : ℝ) := by rw [hD]
    push_cast [Nat.cast_sub (by omega : 5 ≤ p)] at h
    linarith
  have hp5 : (0 : ℝ) < (p : ℝ) - 5 := by
    have : (13 : ℝ) ≤ p := by exact_mod_cast hp13
    linarith
  rw [torusFactor, ZMod.card_units, hDr, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  field_simp

/-- The factor `|Kˣ| / |D_p| = 4 (p - 1) / (p - 5)` is at most `6` for `p ≥ 13`. -/
theorem torusFactor_le_six (hp : p % 4 = 1) (hp13 : 13 ≤ p) : torusFactor p ≤ 6 := by
  rw [torusFactor_eq hp hp13]
  have : (13 : ℝ) ≤ p := by exact_mod_cast hp13
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Exact trace bridge: the normalized sine-corner trace equals `|Kˣ| / |D_p|` times the
normalized full-torus trace of the zero extension. -/
theorem sineCornerTrace_eq_torusFactor_mul (hp : p % 4 = 1) (M : PrimeSineCorner p hp) :
    sineCornerTrace p hp M =
      torusFactor p * ((torusExt M.val).trace / (Fintype.card (ZMod p)ˣ : ℝ)) := by
  have hU : (Fintype.card (ZMod p)ˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  change M.val.trace / _ = _
  rw [trace_torusExt, torusFactor, div_mul_div_comm, mul_comm (Fintype.card (ZMod p)ˣ : ℝ),
    mul_div_mul_right _ _ hU]

/-- The trace bridge for a `Q₊`-fixed full-torus operator `X` restricting to `M`. -/
theorem sineCornerTrace_of_torusRestrict (hp : p % 4 = 1) (M : PrimeSineCorner p hp)
    (X : Matrix (ZMod p)ˣ (ZMod p)ˣ ℝ) (hM : M.val = torusRestrict X)
    (hX : torusSqProj (ZMod p) * X * torusSqProj (ZMod p) = X) :
    sineCornerTrace p hp M = torusFactor p * (X.trace / (Fintype.card (ZMod p)ˣ : ℝ)) := by
  rw [sineCornerTrace_eq_torusFactor_mul, hM, torusExt_torusRestrict_of_fixed X hX]

omit [Fact p.Prime] in
theorem trace_evalCombo_div {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (L : OpenCombo) :
    (evalCombo K hq L).trace / (Fintype.card Kˣ : ℝ) = evalLin (openPathNormTrace K hq) L := by
  induction L with
  | nil => simp [evalCombo]
  | cons t L ih =>
    rw [evalCombo_cons, Matrix.trace_add, Matrix.trace_smul, add_div, ih, evalLin_cons,
      smul_eq_mul, smul_eq_mul, openPathNormTrace, mul_div_assoc]

/-- For a lifted corner element, the sine-corner trace is `|Kˣ| / |D_p|` times the matching
combination of `openPathNormTrace` values. -/
theorem sineCornerTrace_eq_evalLin (hp : p % 4 = 1) (M : PrimeSineCorner p hp) (L : OpenCombo)
    (hL : torusExt M.val = evalCombo (ZMod p) (Row5SineDiagonalization.card_zmod_mod_four p hp) L) :
    sineCornerTrace p hp M = torusFactor p *
      evalLin (openPathNormTrace (ZMod p) (Row5SineDiagonalization.card_zmod_mod_four p hp)) L := by
  rw [sineCornerTrace_eq_torusFactor_mul, hL, trace_evalCombo_div]

end TraceBridge

/-! ## Section 7: Mellin words from `thm:open` (`OpenWordCancellationStmt`) -/

section OpenWordBounds

theorem abs_evalLin_le {α : Type*} (f : α → ℝ) (L : List (ℝ × α)) (B : ℝ)
    (hf : ∀ t ∈ L, |f t.2| ≤ B) : |evalLin f L| ≤ l1Weight L * B := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [evalLin_cons, l1Weight_cons, smul_eq_mul, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih fun u hu => hf u (by simp [hu])))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf t (by simp)) (abs_nonneg _)

/-- Under `thm:open`, every sine-corner element lifting to single-Mellin admissible paths of
weight `≤ W` and complexity `≤ Lc` has trace at most `6 W C C_Q^{Lc} / √p` (`6` bounds the
factor `|Kˣ| / |D_p|`). -/
theorem abs_sineCornerTrace_le_of_openWord (hopen : Rows6To23.OpenWordCancellationStmt) :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ (M : PrimeSineCorner p hp) (W : ℝ) (Lc : ℕ),
        BLift (Row5SineDiagonalization.card_zmod_mod_four p hp) IsSingleMellinPath M.val W Lc →
        |sineCornerTrace p hp M| ≤ 6 * W * (C * C_Q ^ Lc / Real.sqrt p) := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := hopen
  refine ⟨C, C_Q, hC, hCQ, fun p _ hp hp13 M W Lc hM => ?_⟩
  obtain ⟨L, hL, hB⟩ := hM
  have hchar : 3 < ringChar (ZMod p) := by rw [ZMod.ringChar_zmod_n]; omega
  have hterm : ∀ t ∈ L, |openPathNormTrace (ZMod p)
      (Row5SineDiagonalization.card_zmod_mod_four p hp) t.2| ≤
        C * C_Q ^ Lc / Real.sqrt p := by
    intro t ht
    have h := hall t.2 (hB.2 t ht).1.admissible (ZMod p)
      (Row5SineDiagonalization.card_zmod_mod_four p hp) hchar
    rw [ZMod.card] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hCQ (hB.2 t ht).2) hC.le) (Real.sqrt_nonneg _))
  have hBnn : 0 ≤ C * C_Q ^ Lc / Real.sqrt p := by positivity
  rw [sineCornerTrace_eq_evalLin hp M L hL, abs_mul, abs_of_nonneg torusFactor_nonneg]
  calc torusFactor p * |evalLin _ L| ≤ 6 * (l1Weight L * (C * C_Q ^ Lc / Real.sqrt p)) :=
        mul_le_mul (torusFactor_le_six hp hp13) (abs_evalLin_le _ L _ hterm) (abs_nonneg _)
          (by norm_num)
    _ ≤ 6 * W * (C * C_Q ^ Lc / Real.sqrt p) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB.1 hBnn) (by norm_num)

/-- `thm:open` on the Row 5 Mellin words: every `T_j(s_p) Φ_{a,b}` with `(a, b) ≠ (0, 0)` has
`|τ_p| ≤ 6 · 3^j · C C_Q^{6 j + a + b + 13} / √p`, uniformly in `p ≥ 13`. These are also the
single centered Mellin letters, since their model expectation is `0`. -/
theorem abs_sineCornerTrace_mellinWord_le_of_openWord
    (hopen : Rows6To23.OpenWordCancellationStmt) :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ j a b : ℕ, 0 < a + b →
        |sineCornerTrace p hp (evalChebT (Row5FiniteFieldChart.primeSineCornerS p hp) j *
            Row5SineDiagonalization.sineCornerPhi p hp a b)| ≤
          6 * 3 ^ j * (C * C_Q ^ (6 * j + a + b + 13) / Real.sqrt p) := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := abs_sineCornerTrace_le_of_openWord hopen
  exact ⟨C, C_Q, hC, hCQ, fun p _ hp hp13 j a b hab =>
    hall p hp hp13 _ _ _ (bLift_mellinWord (Row5SineDiagonalization.card_zmod_mod_four p hp) j hab)⟩

/-- `thm:open` on `Φ_{a,b}` alone (`j = 0`): an independent route to the Mellin marginal through
the full torus. -/
theorem abs_sineCornerTrace_sineCornerPhi_le_of_openWord
    (hopen : Rows6To23.OpenWordCancellationStmt) :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ a b : ℕ, 0 < a + b →
        |sineCornerTrace p hp (Row5SineDiagonalization.sineCornerPhi p hp a b)| ≤
          6 * (C * C_Q ^ (a + b + 10) / Real.sqrt p) := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := abs_sineCornerTrace_le_of_openWord hopen
  refine ⟨C, C_Q, hC, hCQ, fun p _ hp hp13 a b hab => ?_⟩
  have h := hall p hp hp13 _ _ _
    (bLift_sineCornerMellinPhi (Row5SineDiagonalization.card_zmod_mod_four p hp) hab)
  simp only [mul_one] at h
  exact h

end OpenWordBounds

/-! ## Section 8: conversion to the doubly-logarithmic error format of `hmarg_alt` -/

section DoublyLog

/-- Exponential absorption: `A B^n ≤ exp((A + m log B) x)` whenever `n ≤ m x`, `x ≥ 1`. -/
theorem mul_pow_le_exp {A B x m : ℝ} {n : ℕ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hx : 1 ≤ x)
    (hn : (n : ℝ) ≤ m * x) :
    A * B ^ n ≤ Real.exp ((A + m * Real.log B) * x) := by
  have hB0 : 0 < B := by linarith
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  have h1 : A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  have h2 : B ^ n = Real.exp (Real.log B * n) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB0]
  have h3 : A ≤ A * x := le_mul_of_one_le_right hA hx
  have h4 : Real.log B * n ≤ Real.log B * (m * x) := mul_le_mul_of_nonneg_left hn hlog
  calc A * B ^ n ≤ Real.exp A * Real.exp (Real.log B * n) :=
        mul_le_mul h1 h2.le (pow_nonneg hB0.le n) (Real.exp_pos _).le
    _ = Real.exp (A + Real.log B * n) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((A + m * Real.log B) * x) := Real.exp_le_exp.mpr (by nlinarith)

/-- The error format `p^{-1/2} exp(C₀ x^1)` is `exp(C₀ x) / √p`. -/
theorem rpow_neg_half_mul_exp (p : ℕ) (C₀ x : ℝ) :
    (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * x ^ (1 : ℝ)) = Real.exp (C₀ * x) / Real.sqrt p := by
  rw [Real.rpow_one, Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, inv_mul_eq_div]

/-- Absorption for `thm:open`-type bounds: if `L ≤ c j` then
`C C_Q^L / √p ≤ p^{-1/2} exp(C₀ (1 + j)^1)` with `C₀ = C + c log C_Q + 1`. -/
theorem centeredWord_absorb (C C_Q c : ℝ) (hC : 0 ≤ C) (hCQ : 1 ≤ C_Q) (hc : 0 ≤ c) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p j L : ℕ), (L : ℝ) ≤ c * j →
      C * C_Q ^ L / Real.sqrt p ≤
        (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ (1 : ℝ)) := by
  have hlog : 0 ≤ Real.log C_Q := Real.log_nonneg hCQ
  refine ⟨C + c * Real.log C_Q + 1, by positivity, fun p j L hL => ?_⟩
  rw [rpow_neg_half_mul_exp]
  have hx : (1 : ℝ) ≤ 1 + j := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hL' : (L : ℝ) ≤ c * (1 + j) := hL.trans (mul_le_mul_of_nonneg_left (by linarith) hc)
  refine div_le_div_of_nonneg_right ((mul_pow_le_exp hC hCQ hx hL').trans ?_) (Real.sqrt_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

theorem nat_succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem nat_succ_sq_le_four_pow (n : ℕ) : (n + 1) ^ 2 ≤ 4 ^ n := by
  calc (n + 1) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left (nat_succ_le_two_pow n) 2
    _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- Degree bound `(2 j + 1) D₁ ≤ 2 D₁ (1 + j)` in the reals. -/
theorem dmax_le (j D₁ n : ℕ) (hn : n ≤ (2 * j + 1) * D₁) :
    (n : ℝ) ≤ (2 * (D₁ : ℝ)) * (1 + j) := by
  have h : ((n : ℕ) : ℝ) ≤ (((2 * j + 1) * D₁ : ℕ) : ℝ) := by exact_mod_cast hn
  push_cast at h
  nlinarith [(D₁.cast_nonneg : (0 : ℝ) ≤ D₁)]

/-- Generic conversion: a family with `|f_p(k)| ≤ C (1 + k) / √p` satisfies the `hmarg_alt` error
format `p^{-1/2} exp(C₀ (1 + j)^{A₀})` for every `k ≤ (2 j + 1) D₁`. -/
theorem doublyLog_of_linear (f : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (hf : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p → ∀ k : ℕ,
      |f p hp k| ≤ C * (1 + (k : ℝ)) / Real.sqrt p) (D₁ : ℕ) :
    ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧ ∃ N : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (_hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          ∀ k : ℕ, k ≤ (2 * j + 1) * D₁ →
            |f p hp k| ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀) := by
  intro K' _
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C + 2 * D₁ * Real.log 2 + 1, by positivity, 1, one_pos, 0,
    fun p _ _ hp hp13 j _ _ k hk => ?_⟩
  rw [rpow_neg_half_mul_exp]
  refine (hf p hp hp13 k).trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hx : (1 : ℝ) ≤ 1 + j := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hk2 : (1 + (k : ℝ)) ≤ 2 ^ k := by
    have h' : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast nat_succ_le_two_pow k
    push_cast at h'
    linarith
  calc C * (1 + (k : ℝ)) ≤ C * 2 ^ k := mul_le_mul_of_nonneg_left hk2 hC.le
    _ ≤ Real.exp ((C + 2 * D₁ * Real.log 2) * (1 + j)) :=
        mul_pow_le_exp hC.le (by norm_num) hx (dmax_le j D₁ k hk)
    _ ≤ Real.exp ((C + 2 * D₁ * Real.log 2 + 1) * (1 + j)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

/-- Base marginals in the `hmarg_alt` format, from the linear base bound
`|τ_p(T_k(s_p)) - τ(T_k)| ≤ C (1 + k) / √p` (which `lem:marginal` gives through the Jacobi-phase
diagonalization of `s`). -/
theorem base_doublyLog_of_linear
    (hbase : ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p → ∀ k : ℕ,
      |sineCornerTrace p hp (evalChebT (Row5FiniteFieldChart.primeSineCornerS p hp) k) -
        quartetTau (chebT k)| ≤ C * (1 + (k : ℝ)) / Real.sqrt p) (D₁ : ℕ) :
    ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧ ∃ N : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (_hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          ∀ k : ℕ, k ≤ (2 * j + 1) * D₁ →
            |sineCornerTrace p hp (evalChebT (Row5FiniteFieldChart.primeSineCornerS p hp) k) -
              quartetTau (chebT k)| ≤
              (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀) := by
  obtain ⟨C, hC, hall⟩ := hbase
  exact doublyLog_of_linear (fun p _ hp k => sineCornerTrace p hp
    (evalChebT (Row5FiniteFieldChart.primeSineCornerS p hp) k) - quartetTau (chebT k))
    C hC hall D₁

/-- Mellin marginals of `Φ_{a,b}` in the `hmarg_alt` format, from `lem:marginal`
(`Mellin.MellinMarginalStmt`): `|τ_p(Φ_{a,b}) - δ_{(a,b),(0,0)}| ≤ p^{-1/2} exp(C₀ (1 + j))` for
all `a + b ≤ (2 j + 1) D₁`. -/
theorem sineCornerPhi_doublyLog_of_marginal (hmarg : Paley.Mellin.MellinMarginalStmt)
    (D₁ : ℕ) :
    ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧ ∃ N : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (_hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          ∀ a b : ℕ, a + b ≤ (2 * j + 1) * D₁ →
            |sineCornerTrace p hp (Row5SineDiagonalization.sineCornerPhi p hp a b) -
              (if a = 0 ∧ b = 0 then 1 else 0)| ≤
              (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀) := by
  obtain ⟨C, hC, hall⟩ := Row5SineDiagonalization.abs_sineCornerTrace_sineCornerPhi_le_of_marginal
    hmarg
  intro K' _
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨2 * C + 2 * D₁ * Real.log 4 + 1, by positivity, 1, one_pos, 0,
    fun p _ _ hp hp13 j _ _ a b hab => ?_⟩
  have herr : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.exp ((2 * C + 2 * D₁ * Real.log 4 + 1) * (1 + (j : ℝ)) ^ (1 : ℝ)) := by positivity
  by_cases h0 : a = 0 ∧ b = 0
  · rw [ite_eq_left h0, h0.1, h0.2, Row5SineDiagonalization.sineCornerPhi_zero_zero,
      sineCornerTrace_one p hp hp13, sub_self, abs_zero]
    exact herr
  · rw [ite_eq_right h0, sub_zero, rpow_neg_half_mul_exp]
    have hab' : a ≠ 0 ∨ b ≠ 0 := by tauto
    refine (hall p hp a b hab').trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have hx : (1 : ℝ) ≤ 1 + j := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have ha : ((a : ℝ) + 1) ^ 2 ≤ 4 ^ (a + b) := by
      have h := nat_succ_sq_le_four_pow a
      have h' : 4 ^ a ≤ 4 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h.trans h'
    have hb : ((b : ℝ) + 1) ^ 2 ≤ 4 ^ (a + b) := by
      have h := nat_succ_sq_le_four_pow b
      have h' : 4 ^ b ≤ 4 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h.trans h'
    have hpoly : 1 + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2) ≤ 2 * 4 ^ (a + b) := by nlinarith
    calc C * (1 + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) ≤ (2 * C) * 4 ^ (a + b) := by
          nlinarith
      _ ≤ Real.exp ((2 * C + 2 * D₁ * Real.log 4) * (1 + j)) :=
          mul_pow_le_exp (by positivity) (by norm_num) hx (dmax_le j D₁ (a + b) hab)
      _ ≤ Real.exp ((2 * C + 2 * D₁ * Real.log 4 + 1) * (1 + j)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

theorem three_pow_mul_le (C_Q : ℝ) (hCQ : 1 ≤ C_Q) (j a b : ℕ) :
    (3 : ℝ) ^ j * C_Q ^ (6 * j + a + b) ≤ (3 * C_Q ^ 7) ^ (j + a + b) := by
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
    (pow_le_pow_right₀ hCQ (by omega)) (by positivity) (by positivity)

/-- Mellin-side generator marginals in the `hmarg_alt` format, from `thm:open`: every Mellin word
`T_j'(s_p) Φ_{a,b}` with `(a, b) ≠ (0, 0)` and degree `≤ (2 j + 1) D₁` (model value `0`) has
`|τ_p| ≤ p^{-1/2} exp(C₀ (1 + j))`. -/
theorem mellinWord_doublyLog_of_openWord (hopen : Rows6To23.OpenWordCancellationStmt)
    (D₁ : ℕ) :
    ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧ ∃ N : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (_hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          ∀ g : MelWord, (g.2.1 ≠ 0 ∨ g.2.2 ≠ 0) → g.deg ≤ (2 * j + 1) * D₁ →
            |sineCornerTrace p hp (evalChebT (Row5FiniteFieldChart.primeSineCornerS p hp) g.1 *
                Row5SineDiagonalization.sineCornerPhi p hp g.2.1 g.2.2)| ≤
              (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀) := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := abs_sineCornerTrace_mellinWord_le_of_openWord hopen
  intro K' _
  set B : ℝ := 3 * C_Q ^ 7 with hBdef
  have hB : 1 ≤ B := by
    have : 1 ≤ C_Q ^ 7 := one_le_pow₀ hCQ
    linarith
  set A : ℝ := 6 * C * C_Q ^ 13 with hAdef
  have hA : 0 ≤ A := by positivity
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  refine ⟨A + 2 * D₁ * Real.log B + 1, by positivity, 1, one_pos, 0,
    fun p _ _ hp hp13 j _ _ g hg hdeg => ?_⟩
  obtain ⟨j', a, b⟩ := g
  have hab : 0 < a + b := by
    rcases hg with h | h
    · exact Nat.pos_of_ne_zero (by simpa using h) |>.trans_le (Nat.le_add_right _ _)
    · exact Nat.pos_of_ne_zero (by simpa using h) |>.trans_le (Nat.le_add_left _ _)
  rw [rpow_neg_half_mul_exp]
  refine (hall p hp hp13 j' a b hab).trans ?_
  have hsq : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hx : (1 : ℝ) ≤ 1 + j := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hkey : 6 * 3 ^ j' * (C * C_Q ^ (6 * j' + a + b + 13)) ≤ A * B ^ (j' + a + b) := by
    have h := three_pow_mul_le C_Q hCQ j' a b
    rw [pow_add C_Q (6 * j' + a + b) 13]
    calc 6 * 3 ^ j' * (C * (C_Q ^ (6 * j' + a + b) * C_Q ^ 13)) =
          A * ((3 : ℝ) ^ j' * C_Q ^ (6 * j' + a + b)) := by rw [hAdef]; ring
      _ ≤ A * B ^ (j' + a + b) := mul_le_mul_of_nonneg_left h hA
  have hn := dmax_le j D₁ (j' + a + b) (by simpa [MelWord.deg, add_assoc] using hdeg)
  calc 6 * 3 ^ j' * (C * C_Q ^ (6 * j' + a + b + 13) / Real.sqrt p) =
        (6 * 3 ^ j' * (C * C_Q ^ (6 * j' + a + b + 13))) / Real.sqrt p := by ring
    _ ≤ A * B ^ (j' + a + b) / Real.sqrt p := div_le_div_of_nonneg_right hkey hsq
    _ ≤ Real.exp ((A + 2 * D₁ * Real.log B) * (1 + j)) / Real.sqrt p :=
        div_le_div_of_nonneg_right (mul_pow_le_exp hA hB hx hn) hsq
    _ ≤ Real.exp ((A + 2 * D₁ * Real.log B + 1) * (1 + j)) / Real.sqrt p :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))) hsq

end DoublyLog

end Paley.FreeProb.Row5DetAndAltOpenPaths
