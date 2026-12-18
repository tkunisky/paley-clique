/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row5DetRuleAndCenterComplete
public import Paley.Arithmetic.Toolkit.S3AndMCChiStep
public import Paley.Arithmetic.NecklaceSealingComplete
public import Paley.Spectral.OutlierBound
import all Paley.Spectral.OutlierBound
import Mathlib.Tactic

/-!
# Non-retained deterministic paths: the untwisted and the mask-only cases

toward `NonRetainedDetTraceStmt` (`lem:rule`, the manuscript
lines 1236–1259), the last deterministic hypothesis of Row 5
(`paleyCliqueConst_lt_c68634297_of_marginal_open_det`).

Every deterministic path `g` is within `RemBound (22 |g|²)` of its normal form
`T_{a₁} ⋯ T_{a_k} m R_π`, with `T_a = m_a U m_a` and `a_i ≠ a_{i+1}`
(`near_evalDetPath_nfMat`). This module splits the non-retained paths by `π` and `k`.

* Sections 1–2 (`Torus`, `Necklace`): the cyclic word `U m_{D₁} ⋯ U m_{D_k}` on the torus `Kˣ`
 is the compression of the padded affine word of `Spectral.OutlierBound` on `ℙ¹(K)`. Inserting
 the torus projection costs two rank-one pieces per letter (`near_torusProj_mul_torusChain`),
 and the affine trace is the necklace sum (`Spectral.trace_affWord_eq_necklace`). With all
 masks nonzero, `thm:neck` at `B = {0, 1}`, `a = 2`
 (`NecklaceSealingComplete.necklace_estimate_unconditional`) gives
 `|Tr| ≤ C 3^k √q + 2 (k + 1)` (`abs_trace_cyc_le_of_ne_zero`).
* Section 3 (`CyclicReduction`): if only the first mask may vanish, an empty mask lets two
 conference steps cancel (`U² = 1` up to the punctures) and merges its neighbours, so
 `|Tr| ≤ C 3^k √q + 2k + 3` for all `k ≥ 1` (`abs_trace_cyc_le`).
* Section 4 (`Untwisted`): for `π = 1` the trace of `T_w m` is, after merging masks and one
 cyclic rotation, such a cyclic word with `|w|` letters whose interior masks
 `m_{a_i} m_{a_{i+1}}` are nonzero because `w` is reduced (`abs_trace_nfMat_perm_one_le`).
 For `w = []` and `π ≠ 1` the trace of `m R_π` counts at most two fixed points
 (`abs_trace_nfMat_nil_le`).
* Section 5 (`Paths`): **unconditional bounds.** A non-retained path with `π = 1` has
 `|openPathNormTrace| ≤ (2 C + 30) 3^{|g|} / √p` (`abs_openPathNormTrace_le_of_perm_one`); a
 path with no conference letter and `π ≠ 1` has `|openPathNormTrace| ≤ 30 · 3^{|g|} / √p`
 (`abs_openPathNormTrace_le_of_confWord_nil`). The `π = 1` bound does not use that `g` is
 non-retained beyond excluding the identity normal form, so it also covers the retained words
 `U (d₀ U)^{m-1}` on the full torus.
* Section 6 (`Reduction`): `NonRetainedDetTraceStmt` follows from
 `TwistedNonRetainedDetTraceStmt`, its restriction to `π ≠ 1` and at least one conference
 letter (`nonRetainedDetTraceStmt_of_twisted`), and Row 5 follows from `lem:marginal`,
 `thm:open` and that statement
 (`paleyCliqueConst_lt_c68634297_of_marginal_open_twisted`).

What is not proved here. `TwistedNonRetainedDetTraceStmt`: the twisted necklaces
`∑ ∏ m_i(x_i) χ(x_{i+1} - x_i)` with closing condition `x_{k+1} = π(x_1)`, `π ≠ 1`. Already
for one conference letter these are single-variable sums such as
`∑ χ(x) χ(1 - x) χ(2x - 1)` (`π = r`), which need the Weil bound for a curve of positive genus;
for several letters they need the rank induction of the paper with a Möbius-twisted endpoint.
The bounds here do not use primality: `thm:neck` holds for every finite field with
`q ≡ 1 (mod 4)`, so the untwisted bound is not where the case `q = p²` is excluded.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.NonRetainedDetSheafPush

open Paley Paley.Arithmetic Paley.Arithmetic.AppendixAAdmissible
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics Paley.FreeProb.Row5DetRuleAndCenterComplete
open Paley.FreeProb.Row5SineDiagonalization
open scoped Matrix

/-! ## Section 1: from the torus to the projective line -/

section Torus

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The embedding `Kˣ → ℙ¹(K)`, `x ↦ some x`. -/
def torusEmb (x : Kˣ) : Option K := some (x : K)

omit [Fintype K] [DecidableEq K] in
theorem torusEmb_injective : Function.Injective (torusEmb (K := K)) :=
  fun _ _ h => Units.ext (Option.some_injective _ h)

/-- The indicator of the torus `Kˣ` inside `ℙ¹(K)`. -/
def torusInd : Option K → ℝ
  | none => 0
  | some x => if x = 0 then 0 else 1

variable (K) in
/-- The coordinate projection of `ℙ¹(K)` onto the torus. -/
def torusProj : Matrix (Option K) (Option K) ℝ := Matrix.diagonal torusInd

theorem sum_units_eq_sum_torusInd (f : Option K → ℝ) :
    ∑ z : Kˣ, f (torusEmb z) = ∑ u : Option K, torusInd u * f u := by
  rw [Fintype.sum_option]
  simp only [torusInd, zero_mul, zero_add, ite_mul, one_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  refine Finset.sum_bij (fun (x : Kˣ) _ ↦ (x : K))
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.ne_zero x⟩)
    (fun x₁ _ x₂ _ h ↦ Units.ext h)
    (fun a ha ↦ ⟨Units.mk0 a (Finset.mem_filter.mp ha).2, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

theorem submatrix_mul_submatrix_torus (A B : Matrix (Option K) (Option K) ℝ) :
    A.submatrix torusEmb torusEmb * B.submatrix torusEmb torusEmb =
      (A * torusProj K * B).submatrix torusEmb torusEmb := by
  ext x y
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, torusProj, Matrix.mul_diagonal]
  rw [sum_units_eq_sum_torusInd (fun u => A (torusEmb x) u * B u (torusEmb y))]
  exact Finset.sum_congr rfl fun u _ => by ring

variable (K) in
/-- The product `A₁ P A₂ P ⋯ P A_k` with the torus projection `P` between the factors. -/
def torusChain : List (Matrix (Option K) (Option K) ℝ) → Matrix (Option K) (Option K) ℝ
  | [] => 1
  | A :: L => A * torusProj K * torusChain L

theorem prod_submatrix_torus (L : List (Matrix (Option K) (Option K) ℝ)) :
    (L.map fun A => A.submatrix torusEmb torusEmb).prod =
      (torusChain K L).submatrix torusEmb torusEmb := by
  induction L with
  | nil => simp [torusChain, Matrix.submatrix_one _ torusEmb_injective]
  | cons A L ih =>
    rw [List.map_cons, List.prod_cons, ih, submatrix_mul_submatrix_torus]
    rfl

theorem trace_submatrix_torus (M : Matrix (Option K) (Option K) ℝ) :
    (M.submatrix torusEmb torusEmb).trace = (torusProj K * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply, torusProj, Matrix.diagonal_mul]
  exact sum_units_eq_sum_torusInd (fun u => M u u)

theorem matOpNormLe_torusProj : Quartet.matOpNormLe (torusProj K) 1 :=
  Quartet.matOpNormLe_diagonal zero_le_one fun u => by
    rcases u with _ | x
    · simp [torusInd]
    · by_cases hx : x = 0 <;> simp [torusInd, hx]

theorem near_torusProj_one : Near (torusProj K) 1 2 := by
  let e₁ : Option K → ℝ := fun u => if u = none then 1 else 0
  let e₂ : Option K → ℝ := fun u => if u = some 0 then 1 else 0
  have h : torusProj K - 1 = -(Matrix.vecMulVec e₁ e₁ + Matrix.vecMulVec e₂ e₂) := by
    ext u v
    rcases u with _ | x <;> rcases v with _ | y <;>
      simp [torusProj, torusInd, e₁, e₂, Matrix.vecMulVec_apply, Matrix.one_apply,
        Matrix.diagonal_apply]
    by_cases hxy : x = y <;> by_cases hy : y = 0 <;> simp_all
  have h₁ := vecNorm_indicator_le_one (fun u : Option K => u = none)
    (fun x y hx hy => hx.trans hy.symm)
  have h₂ := vecNorm_indicator_le_one (fun u : Option K => u = some 0)
    (fun x y hx hy => hx.trans hy.symm)
  have n₁ := vecNorm_nonneg e₁
  have n₂ := vecNorm_nonneg e₂
  rw [Near, h]
  refine (((remBound_vecMulVec e₁ e₁).add (remBound_vecMulVec e₂ e₂)).neg).mono ?_
  nlinarith

theorem matOpNormLe_torusChain {L : List (Matrix (Option K) (Option K) ℝ)}
    (hL : ∀ A ∈ L, Quartet.matOpNormLe A 1) : Quartet.matOpNormLe (torusChain K L) 1 := by
  induction L with
  | nil => exact Quartet.matOpNormLe_one
  | cons A L ih =>
    have hA := hL A (List.mem_cons_self ..)
    have hR := ih fun B hB => hL B (List.mem_cons_of_mem _ hB)
    rw [torusChain]
    simpa using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul hA matOpNormLe_torusProj) hR

theorem matOpNormLe_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {L : List (Matrix ι ι ℝ)}
    (hL : ∀ A ∈ L, Quartet.matOpNormLe A 1) : Quartet.matOpNormLe L.prod 1 := by
  induction L with
  | nil => exact Quartet.matOpNormLe_one
  | cons A L ih =>
    have hA := hL A (List.mem_cons_self ..)
    have hR := ih fun B hB => hL B (List.mem_cons_of_mem _ hB)
    simpa using Quartet.matOpNormLe_mul hA hR

theorem near_torusProj_mul_torusChain {L : List (Matrix (Option K) (Option K) ℝ)}
    (hL : ∀ A ∈ L, Quartet.matOpNormLe A 1) :
    Near (torusProj K * torusChain K L) L.prod (2 * (L.length + 1)) := by
  induction L with
  | nil =>
    refine (Near.of_eq (by simp [torusChain]) |>.trans near_torusProj_one).mono ?_
    simp
  | cons A L ih =>
    have hA := hL A (List.mem_cons_self ..)
    have hL' : ∀ B ∈ L, Quartet.matOpNormLe B 1 := fun B hB => hL B (List.mem_cons_of_mem _ hB)
    have hX : Quartet.matOpNormLe (torusProj K * torusChain K L) 1 := by
      simpa using Quartet.matOpNormLe_mul matOpNormLe_torusProj (matOpNormLe_torusChain hL')
    have h₁ : Near (torusProj K * A * (torusProj K * torusChain K L))
        (A * (torusProj K * torusChain K L)) 2 := by
      have := (near_torusProj_one (K := K)).mul_right_one hA
      simpa using this.mul_right_one hX
    have h₂ := (ih hL').mul_left_one hA
    refine (Near.eq_trans ?_ (h₁.trans h₂)).mono ?_
    · simp only [torusChain, Matrix.mul_assoc]
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

theorem abs_trace_sub_le_of_near {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {W : ℝ}
    (h : Near A B W) : |A.trace - B.trace| ≤ W := by
  rw [← Matrix.trace_sub]
  exact RemBound.abs_trace_le h

end Torus

/-! ## Section 2: the necklace bound for cyclic words with nonzero masks -/

section Necklace

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The label of the mask of `Spectral.maskFinset t`: `{0} ↦ d₀`, `{1} ↦ d₁`, `{0, 1} ↦ d₀ d₁`. -/
def lab (t : Fin 3) : Fin 4 := ![2, 1, 3] t

/-- The inverse of `lab` on the nonzero labels. -/
def unlab (d : Fin 4) : Fin 3 := ![0, 1, 0, 2] d

theorem lab_unlab {d : Fin 4} (hd : d ≠ 0) : lab (unlab d) = d := by
  fin_cases d <;> simp_all [lab, unlab]

variable (K) in
/-- The cyclic word `U m_{D₁} U m_{D₂} ⋯ U m_{D_k}` on the torus. -/
def cyc (D : List (Fin 4)) : Matrix Kˣ Kˣ ℝ :=
  (D.map fun d => confTorusOp K * maskOf K d).prod

theorem cyc_cons (d : Fin 4) (D : List (Fin 4)) :
    cyc K (d :: D) = confTorusOp K * maskOf K d * cyc K D := by
  simp [cyc]

theorem cyc_append_singleton (D : List (Fin 4)) (d : Fin 4) :
    cyc K (D ++ [d]) = cyc K D * (confTorusOp K * maskOf K d) := by
  simp [cyc]

theorem trace_cyc_append_singleton (D : List (Fin 4)) (d : Fin 4) :
    (cyc K (D ++ [d])).trace = (cyc K (d :: D)).trace := by
  rw [cyc_append_singleton, cyc_cons, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem matOpNormLe_cyc (hq : Fintype.card K % 4 = 1) (D : List (Fin 4)) :
    Quartet.matOpNormLe (cyc K D) 1 := by
  refine matOpNormLe_list_prod fun A hA => ?_
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hA
  simpa using Quartet.matOpNormLe_mul (matOpNormLe_confTorusOp hq) (matOpNormLe_maskOf d)

theorem affLetter_submatrix (hq : Fintype.card K % 4 = 1) (t : Fin 3) :
    (Spectral.affU K * Spectral.affMaskDiag K t).submatrix torusEmb torusEmb =
      confTorusOp K * maskOf K (lab t) := by
  ext x y
  rw [Matrix.submatrix_apply, Spectral.affMaskDiag, Matrix.mul_diagonal, maskOf, maskMat,
    Matrix.mul_diagonal, Paley.FreeProb.Row5PunctureAndRuleCombinatorics.confTorusOp_apply hq]
  simp only [torusEmb, Spectral.affU, Matrix.of_apply]
  rw [Paley.Basic.quadraticChar_sub_comm hq (y : K) (x : K)]
  congr 1
  fin_cases t <;>
    simp [lab, fin4ToMask, maskVal, Spectral.affMaskVal, Spectral.maskFinset,
      Paley.Basic.quadraticChar_sub_comm hq (1 : K)]

theorem matOpNormLe_affLetter (hq : Fintype.card K % 4 = 1) (t : Fin 3) :
    Quartet.matOpNormLe (Spectral.affU K * Spectral.affMaskDiag K t) 1 := by
  have hU : Quartet.matOpNormLe (Spectral.affU K) 1 :=
    ⟨zero_le_one, fun v => by simpa using Spectral.isL2Contraction_affU hq v⟩
  have hD : Quartet.matOpNormLe (Spectral.affMaskDiag K t) 1 :=
    Quartet.matOpNormLe_diagonal zero_le_one fun u => by
      rcases u with _ | x
      · simp
      · exact Spectral.abs_affMaskVal_le_one t x
  simpa using Quartet.matOpNormLe_mul hU hD

/-- The constant of the necklace estimate (`thm:neck`) at `a = 2`, i.e. for masks inside
`B = {0, 1}`. -/
def neckC : ℝ := Classical.choose (NecklaceSealingComplete.necklace_estimate_unconditional 2)

theorem neckC_pos : 0 < neckC :=
  (Classical.choose_spec (NecklaceSealingComplete.necklace_estimate_unconditional 2)).1

theorem rpow_card_eq_sqrt_pow (q k : ℕ) :
    (q : ℝ) ^ (((k : ℝ) + 1) / 2) = Real.sqrt q ^ (k + 1) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

/-- **Cyclic words with nonzero masks.** If every mask of the cyclic word `U m_{D₁} ⋯ U m_{D_k}`
is nonzero, its trace on the torus is the necklace sum of `thm:neck` with masks in `{0, 1}`,
normalized by `q^{-k/2}`, up to the two points `0, ∞` missing from the torus. -/
theorem abs_trace_cyc_le_of_ne_zero (hq : Fintype.card K % 4 = 1) {D : List (Fin 4)}
    (hD : D ≠ []) (hnz : ∀ d ∈ D, d ≠ 0) :
    |(cyc K D).trace| ≤
      neckC * 3 ^ D.length * Real.sqrt (Fintype.card K) + 2 * (D.length + 1) := by
  have hk1 : 1 ≤ D.length := List.length_pos_iff.mpr hD
  let t : Fin D.length → Fin 3 := fun i => unlab (D.get i)
  let L : List (Matrix (Option K) (Option K) ℝ) :=
    List.ofFn fun i => Spectral.affU K * Spectral.affMaskDiag K (t i)
  have hcyc : cyc K D = (L.map fun A => A.submatrix torusEmb torusEmb).prod := by
    rw [cyc]
    congr 1
    conv_lhs => rw [← List.ofFn_get D]
    rw [List.map_ofFn, List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp, t]
    rw [affLetter_submatrix hq, lab_unlab (hnz _ (List.get_mem _ _))]
  have hnorm : ∀ A ∈ L, Quartet.matOpNormLe A 1 := by
    intro A hA
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
    exact matOpNormLe_affLetter hq _
  have hdiff := abs_trace_sub_le_of_near (near_torusProj_mul_torusChain hnorm)
  have htr : (cyc K D).trace = (torusProj K * torusChain K L).trace := by
    rw [hcyc, prod_submatrix_torus, trace_submatrix_torus]
  have hLlen : L.length = D.length := List.length_ofFn
  rw [hLlen] at hdiff
  set s := Real.sqrt (Fintype.card K : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hZ : ∀ i, (Spectral.maskFinset K (t i)).Nonempty ∧
      Spectral.maskFinset K (t i) ⊆ ({0, 1} : Finset K) := by
    intro i
    generalize t i = u
    fin_cases u <;> simp [Spectral.maskFinset]
  have hcard : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
  have hspec := (Classical.choose_spec
    (NecklaceSealingComplete.necklace_estimate_unconditional 2)).2 K hq {0, 1} hcard
    D.length hk1 (fun i => Spectral.maskFinset K (t i)) hZ
  have hneck : |L.prod.trace| ≤ neckC * 3 ^ (D.length - 2) * s := by
    rw [Spectral.trace_affWord_eq_necklace hk1 t, abs_mul,
      abs_of_nonneg (pow_nonneg (by positivity) _)]
    calc (1 / s) ^ D.length * |_|
        ≤ (1 / s) ^ D.length * (neckC * ((((2 : ℕ) : ℝ) + 1) ^ (D.length - 2)) *
            (Fintype.card K : ℝ) ^ (((D.length : ℝ) + 1) / 2)) :=
          mul_le_mul_of_nonneg_left hspec (by positivity)
      _ = neckC * 3 ^ (D.length - 2) * s := by
          rw [rpow_card_eq_sqrt_pow, ← hs, one_div_pow, pow_succ]
          norm_num
          field_simp
  have h32 : (3 : ℝ) ^ (D.length - 2) ≤ 3 ^ D.length :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hC := neckC_pos
  rw [htr]
  have := abs_sub_abs_le_abs_sub (torusProj K * torusChain K L).trace L.prod.trace
  nlinarith [mul_le_mul_of_nonneg_left h32 (mul_nonneg hC.le hs0.le)]

end Necklace

/-! ## Section 3: cyclic reduction -/

section CyclicReduction

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem trace_confTorusOp (hq : Fintype.card K % 4 = 1) : (confTorusOp K).trace = 0 := by
  simp [Matrix.trace, AppendixAS3.confTorusOp_apply_self hq]

/-- A nonzero Klein mask has trace at most one on the torus. -/
theorem abs_trace_maskOf_le (hq : Fintype.card K % 4 = 1) {e : Fin 4} (he : e ≠ 0) :
    |(maskOf K e).trace| ≤ 1 := by
  have hb : (fin4ToMask e).1 = true ∨ (fin4ToMask e).2 = true := by
    fin_cases e <;> simp_all [fin4ToMask]
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have h := AppendixAS3.openPathNormTrace_mask hq _ _ hb
  have hcard : (Fintype.card Kˣ : ℝ) = (Fintype.card K : ℝ) - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]
  have hpos : (0 : ℝ) < (Fintype.card K : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
    linarith
  rw [openPathNormTrace, hcard] at h
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one] at h
  have h' : (maskOf K e).trace = if (fin4ToMask e).2 then -1 else 0 := by
    rw [maskOf]
    exact (div_left_inj₀ hpos.ne').mp h
  rw [h']
  split_ifs <;> norm_num

/-- **Cyclic reduction.** For a cyclic word whose masks are nonzero except possibly the first,
`|Tr(U m_d U m_{E₁} ⋯ U m_{E_n})| ≤ C 3^{n+1} √q + 2n + 5`. An empty first mask lets the
two neighbouring conference steps cancel (`U² = 1` up to the punctures), which merges the
masks on either side and shortens the word by two. -/
theorem abs_trace_cyc_le (hq : Fintype.card K % 4 = 1) :
    ∀ (n : ℕ) (d : Fin 4) (E : List (Fin 4)), E.length = n → (∀ e ∈ E, e ≠ 0) →
      |(cyc K (d :: E)).trace| ≤
        neckC * 3 ^ (n + 1) * Real.sqrt (Fintype.card K) + 2 * n + 5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d E hlen hE
  have hC := neckC_pos
  have hs0 : 0 ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_nonneg _
  by_cases hd : d ≠ 0
  · have h := abs_trace_cyc_le_of_ne_zero hq (D := d :: E) (List.cons_ne_nil _ _) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [hd, hE x hx])
    simp only [List.length_cons, hlen] at h
    push_cast at h ⊢
    linarith
  push Not at hd
  subst hd
  have hU := matOpNormLe_confTorusOp (K := K) hq
  rcases E with _ | ⟨e, E'⟩
  · have h0 : (cyc K [0]).trace = 0 := by
      simp [cyc, maskOf_zero, trace_confTorusOp hq]
    rw [h0, abs_zero]
    positivity
  · have he : e ≠ 0 := hE e (List.mem_cons_self ..)
    rcases List.eq_nil_or_concat E' with rfl | ⟨E'', f, rfl⟩
    · have hM : cyc K [0, e] = confTorusOp K * confTorusOp K * maskOf K e := by
        simp [cyc, maskOf_zero, Matrix.mul_assoc]
      rw [hM, confTorusOp_mul_self hq, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
      have h1 := abs_trace_maskOf_le hq he
      have h2 : |(confRem K * maskOf K e).trace| ≤ 2 := by
        simpa using ((remBound_confRem hq).mul_right (matOpNormLe_maskOf e)).abs_trace_le
      have := abs_sub (maskOf K e).trace (confRem K * maskOf K e).trace
      have hn : n = 1 := by simp at hlen; omega
      subst hn
      have hp : 0 ≤ neckC * 3 ^ 2 * Real.sqrt (Fintype.card K : ℝ) := by positivity
      norm_num
      linarith
    · simp only [List.concat_eq_append] at hlen hE ⊢
      have hf : f ≠ 0 := hE f (by simp)
      have hE'' : ∀ x ∈ E'', x ≠ 0 := fun x hx => hE x (by simp [hx])
      set X := maskOf K e * cyc K E'' * confTorusOp K * maskOf K f with hX
      have hXn : Quartet.matOpNormLe X 1 := by
        simpa using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul
          (Quartet.matOpNormLe_mul (matOpNormLe_maskOf e) (matOpNormLe_cyc hq E'')) hU)
          (matOpNormLe_maskOf f)
      have hM : cyc K (0 :: e :: (E'' ++ [f])) = confTorusOp K * confTorusOp K * X := by
        rw [cyc_cons, cyc_cons, cyc_append_singleton, maskOf_zero, hX]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
      have h1 : |(confRem K * X).trace| ≤ 2 := by
        simpa using ((remBound_confRem hq).mul_right hXn).abs_trace_le
      have hY : Quartet.matOpNormLe (cyc K E'' * confTorusOp K) 1 := by
        simpa using Quartet.matOpNormLe_mul (matOpNormLe_cyc hq E'') hU
      have hnear := (near_maskOf_mul_maskOf (K := K) f e).mul_right_one hY
      have h2 := abs_trace_sub_le_of_near hnear
      have hXtr : X.trace = (maskOf K f * maskOf K e * (cyc K E'' * confTorusOp K)).trace := by
        rw [hX, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      have hcyc : (maskOf K (xorFin4 f e) * (cyc K E'' * confTorusOp K)).trace =
          (cyc K (xorFin4 f e :: E'')).trace := by
        rw [cyc_cons, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      have hn : n = E''.length + 2 := by simp at hlen; omega
      subst hn
      have h3 := ih E''.length (by omega) (xorFin4 f e) E'' rfl hE''
      rw [hM, confTorusOp_mul_self hq, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hXtr]
      rw [hcyc] at h2
      have hpow : (3 : ℝ) ^ (E''.length + 1) ≤ 3 ^ (E''.length + 2 + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have := abs_sub (maskOf K f * maskOf K e * (cyc K E'' * confTorusOp K)).trace
        (confRem K * X).trace
      have hsub := abs_sub_abs_le_abs_sub
        (maskOf K f * maskOf K e * (cyc K E'' * confTorusOp K)).trace
        (cyc K (xorFin4 f e :: E'')).trace
      have hmono := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hC.le) hs0
      push_cast
      linarith

end CyclicReduction

/-! ## Section 4: the untwisted normal forms -/

section Untwisted

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem xorFin4_assoc (a b c : Fin 4) :
    xorFin4 (xorFin4 a b) c = xorFin4 a (xorFin4 b c) := by
  revert a b c
  decide

theorem xorFin4_zero_left (a : Fin 4) : xorFin4 0 a = a := by
  revert a
  decide

theorem xorFin4_ne_zero {a b : Fin 4} (h : a ≠ b) : xorFin4 a b ≠ 0 := by
  revert a b
  decide

variable (K) in
/-- The open chain `m_{b ⊕ a₁} U m_{a₁ ⊕ a₂} U ⋯ U m_{a_k ⊕ m}` obtained from
`m_b T_{a₁} ⋯ T_{a_k} m_m` by merging adjacent masks. -/
def chainMat : Fin 4 → List (Fin 4) → Fin 4 → Matrix Kˣ Kˣ ℝ
  | b, [], m => maskOf K (xorFin4 b m)
  | b, a :: w, m => maskOf K (xorFin4 b a) * confTorusOp K * chainMat a w m

/-- The masks of the cyclic word `U · chainMat b w m`. -/
def cycList : Fin 4 → List (Fin 4) → Fin 4 → List (Fin 4)
  | b, [], m => [xorFin4 b m]
  | b, a :: w, m => xorFin4 b a :: cycList a w m

theorem matOpNormLe_chainMat (hq : Fintype.card K % 4 = 1) :
    ∀ (b : Fin 4) (w : List (Fin 4)) (m : Fin 4), Quartet.matOpNormLe (chainMat K b w m) 1
  | b, [], m => matOpNormLe_maskOf _
  | b, a :: w, m => by
    rw [chainMat]
    simpa using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul (matOpNormLe_maskOf _)
      (matOpNormLe_confTorusOp hq)) (matOpNormLe_chainMat hq a w m)

/-- Merging the masks of `m_b T_w m_m` costs one rank-one remainder per merge. -/
theorem near_chainMat (hq : Fintype.card K % 4 = 1) :
    ∀ (b : Fin 4) (w : List (Fin 4)) (m : Fin 4),
      Near (maskOf K b * confWordMat K w * maskOf K m) (chainMat K b w m) (w.length + 1)
  | b, [], m => by
    refine (Near.eq_trans ?_ (near_maskOf_mul_maskOf b m)).mono (by simp)
    simp [confWordMat]
  | b, a :: w, m => by
    have hU := matOpNormLe_confTorusOp (K := K) hq
    have hR : Quartet.matOpNormLe
        (confTorusOp K * (maskOf K a * confWordMat K w * maskOf K m)) 1 := by
      simpa using Quartet.matOpNormLe_mul hU (Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul
        (matOpNormLe_maskOf a) (matOpNormLe_confWordMat hq w)) (matOpNormLe_maskOf m))
    have h₁ := (near_maskOf_mul_maskOf (K := K) b a).mul_right_one hR
    have h₂ := ((near_chainMat hq a w m).mul_left_one hU).mul_left_one
      (matOpNormLe_maskOf (xorFin4 b a))
    refine (Near.eq_trans ?_ ((h₁.trans h₂).trans_eq ?_)).mono ?_
    · simp only [confWordMat, confLetter, Matrix.mul_assoc]
    · simp only [chainMat, Matrix.mul_assoc]
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

theorem near_chainMat_mul_maskOf (hq : Fintype.card K % 4 = 1) :
    ∀ (b : Fin 4) (w : List (Fin 4)) (m c : Fin 4),
      Near (chainMat K b w m * maskOf K c) (chainMat K b w (xorFin4 m c)) 1
  | b, [], m, c => by
    simpa [chainMat, xorFin4_assoc] using near_maskOf_mul_maskOf (K := K) (xorFin4 b m) c
  | b, a :: w, m, c => by
    have hL : Quartet.matOpNormLe (maskOf K (xorFin4 b a) * confTorusOp K) 1 := by
      simpa using Quartet.matOpNormLe_mul (matOpNormLe_maskOf _) (matOpNormLe_confTorusOp hq)
    have h := (near_chainMat_mul_maskOf hq a w m c).mul_left_one hL
    refine Near.eq_trans ?_ (h.trans_eq ?_)
    · simp only [chainMat, Matrix.mul_assoc]
    · simp only [chainMat]

theorem confTorusOp_mul_chainMat :
    ∀ (b : Fin 4) (w : List (Fin 4)) (m : Fin 4),
      confTorusOp K * chainMat K b w m = cyc K (cycList b w m)
  | b, [], m => by simp [chainMat, cycList, cyc]
  | b, a :: w, m => by
    rw [cycList, cyc_cons, ← confTorusOp_mul_chainMat a w m, chainMat]
    simp only [Matrix.mul_assoc]

theorem cycList_split :
    ∀ (b : Fin 4) (w : List (Fin 4)) (m : Fin 4), ReducedWord (b :: w) →
      ∃ E d, cycList b w m = E ++ [d] ∧ E.length = w.length ∧ ∀ e ∈ E, e ≠ 0
  | b, [], m, _ => ⟨[], xorFin4 b m, rfl, rfl, by simp⟩
  | b, a :: w, m, h => by
    obtain ⟨hab, hred⟩ := h
    have hne : b ≠ a := fun h => hab (by simp [h])
    obtain ⟨E, d, hE, hlen, hnz⟩ := cycList_split a w m hred
    refine ⟨xorFin4 b a :: E, d, by rw [cycList, hE]; rfl, by simp [hlen], ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    exacts [xorFin4_ne_zero hne, hnz e he]

/-- **Untwisted normal forms.** If `π = 1` and the normal form is not the identity, then
`|Tr(T_w m)| ≤ C 3^{|w|} √q + 3 |w| + 5` on the torus, where `C` is the necklace constant. -/
theorem abs_trace_nfMat_perm_one_le (hq : Fintype.card K % 4 = 1) (nf : DetNormalForm)
    (hred : ReducedWord nf.confWord) (hperm : nf.perm = 1) (hnt : nf.confWord ≠ [] ∨ nf.mask ≠ 0) :
    |(nfMat K nf).trace| ≤
      neckC * 3 ^ nf.confWord.length * Real.sqrt (Fintype.card K) +
        3 * nf.confWord.length + 5 := by
  obtain ⟨w, m, π⟩ := nf
  simp only at hred hperm hnt ⊢
  subst hperm
  have hC := neckC_pos
  have hs0 : 0 ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_nonneg _
  rw [nfMat, permTorusMat_one, Matrix.mul_one]
  rcases w with _ | ⟨a, w'⟩
  · have hm : m ≠ 0 := by simpa using hnt
    rw [confWordMat, Matrix.one_mul]
    have := abs_trace_maskOf_le hq hm
    have hp : 0 ≤ neckC * 3 ^ ([] : List (Fin 4)).length * Real.sqrt (Fintype.card K : ℝ) := by
      positivity
    simp only [List.length_nil, Nat.cast_zero, mul_zero] at hp ⊢
    linarith
  · have hU := matOpNormLe_confTorusOp (K := K) hq
    have hN := near_chainMat hq 0 (a :: w') m
    rw [maskOf_zero, Matrix.one_mul, chainMat, xorFin4_zero_left] at hN
    have h₁ := abs_trace_sub_le_of_near hN
    have hcomm : (maskOf K a * confTorusOp K * chainMat K a w' m).trace =
        (confTorusOp K * (chainMat K a w' m * maskOf K a)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have h₂ := abs_trace_sub_le_of_near ((near_chainMat_mul_maskOf hq a w' m a).mul_left_one hU)
    rw [confTorusOp_mul_chainMat] at h₂
    obtain ⟨E, d, hE, hlen, hnz⟩ := cycList_split a w' (xorFin4 m a) hred
    rw [hE, trace_cyc_append_singleton] at h₂
    have h₃ := abs_trace_cyc_le hq E.length d E rfl hnz
    rw [hlen] at h₃
    rw [hcomm] at h₁
    have := abs_sub_abs_le_abs_sub (confWordMat K (a :: w') * maskOf K m).trace
      (confTorusOp K * (chainMat K a w' m * maskOf K a)).trace
    have := abs_sub_abs_le_abs_sub (confTorusOp K * (chainMat K a w' m * maskOf K a)).trace
      (cyc K (d :: E)).trace
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h₁ ⊢
    linarith

/-- **Mask-and-permutation normal forms with `π ≠ 1`.** The trace of `m R_π` on the torus is
at most `2`, the number of fixed points of `π`. -/
theorem abs_trace_nfMat_nil_le (nf : DetNormalForm) (hw : nf.confWord = []) (hπ : nf.perm ≠ 1) :
    |(nfMat K nf).trace| ≤ 2 := by
  obtain ⟨w, m, π⟩ := nf
  simp only at hw hπ
  subst hw
  rw [nfMat, confWordMat, Matrix.one_mul, maskOf, maskMat, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  have hP : ∀ x : Kˣ, 0 ≤ permTorusMat K π x x := fun x => by
    rw [AppendixAS3.permTorusMat_apply]
    split_ifs <;> norm_num
  calc |∑ x : Kˣ, maskVal K (fin4ToMask m).1 (fin4ToMask m).2 x * permTorusMat K π x x|
      ≤ ∑ x : Kˣ, |maskVal K (fin4ToMask m).1 (fin4ToMask m).2 x * permTorusMat K π x x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Kˣ, permTorusMat K π x x := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (hP x), AppendixAS3.maskVal_eq_maskFun]
        exact mul_le_of_le_one_left (hP x) (AppendixAS3.abs_maskFun_le _ _ _)
    _ ≤ 2 := AppendixAS3.sum_permTorusMat_diag_le π hπ

end Untwisted

/-! ## Section 5: normalized traces of deterministic paths -/

section Paths

theorem nat_sq_le_three_pow (k : ℕ) : k ^ 2 ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.lt_pow_self (n := k) (show 1 < 3 by norm_num)
    have e : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    rw [e, pow_succ 3 k]
    linarith

/-- From a torus trace bound `A √p + B` to the normalized bound `(2A + B) / √p`. -/
theorem abs_div_card_units_le {p : ℕ} [Fact p.Prime] (hp13 : 13 ≤ p) {T A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : |T| ≤ A * Real.sqrt p + B) :
    |T / (Fintype.card (ZMod p)ˣ : ℝ)| ≤ (2 * A + B) / Real.sqrt p := by
  have hsu := sqrt_le_card_units p hp13
  have hcard : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out,
      Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
  have hp : (13 : ℝ) ≤ p := by exact_mod_cast hp13
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by positivity)
  have hs0 : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [hcard] at hsu ⊢
  rw [abs_div, abs_of_pos (show (0 : ℝ) < (p : ℝ) - 1 by linarith),
    div_le_div_iff₀ (show (0 : ℝ) < (p : ℝ) - 1 by linarith) hs0]
  have h1 : |T| * Real.sqrt p ≤ (A * Real.sqrt p + B) * Real.sqrt p :=
    mul_le_mul_of_nonneg_right hT hs0.le
  nlinarith [mul_le_mul_of_nonneg_left hsu hB]

theorem not_inPairStabGap_iff {g : List DetLetter} :
    isOutsidePairStabGap g ↔ ¬ inPairStabGap g := Iff.rfl

/-- A non-retained deterministic path with `π = 1` has a nontrivial normal form. -/
theorem nontrivial_of_outside {g : List DetLetter} (hout : isOutsidePairStabGap g)
    (hperm : (detNormalForm g).perm = 1) :
    (detNormalForm g).confWord ≠ [] ∨ (detNormalForm g).mask ≠ 0 := by
  by_contra h
  push Not at h
  exact hout ⟨by rw [hperm]; rfl, Or.inl h.2, by rw [h.1]; rfl⟩

/-- **The untwisted half of `NonRetainedDetTraceStmt`, unconditionally.** Every deterministic
path outside the pair stabilizer whose normal form has trivial mark permutation has normalized
torus trace at most `(2 C + 30) 3^{|g|} / √p`, where `C` is the necklace constant of `thm:neck`
at `a = 2`. -/
theorem abs_openPathNormTrace_le_of_perm_one (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (hp13 : 13 ≤ p) (g : List DetLetter) (hout : isOutsidePairStabGap g)
    (hperm : (detNormalForm g).perm = 1) :
    |openPathNormTrace (ZMod p) (card_zmod_mod_four p hp) (g.map OpenLetter.det)| ≤
      (2 * neckC + 30) * 3 ^ g.length / Real.sqrt p := by
  have hq := card_zmod_mod_four p hp
  have hnf := abs_trace_nfMat_perm_one_le hq (detNormalForm g) (detNormalForm_reduced g) hperm
    (nontrivial_of_outside hout hperm)
  have hnear := abs_trace_sub_le_of_near (near_evalDetPath_nfMat hq g)
  have hw := length_detNormalForm_confWord_le g
  have hwR : ((detNormalForm g).confWord.length : ℝ) ≤ g.length := by exact_mod_cast hw
  have h3 : (3 : ℝ) ^ (detNormalForm g).confWord.length ≤ 3 ^ g.length :=
    pow_le_pow_right₀ (by norm_num) hw
  have hC := neckC_pos
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  rw [hcard] at hnf
  have hs0 : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hk2 : ((g.length : ℝ)) ^ 2 ≤ 3 ^ g.length := by exact_mod_cast nat_sq_le_three_pow _
  have hk1 : (g.length : ℝ) ≤ 3 ^ g.length := by
    exact_mod_cast (Nat.lt_pow_self (n := g.length) (show 1 < 3 by norm_num)).le
  have hk0 : (1 : ℝ) ≤ 3 ^ g.length := one_le_pow₀ (by norm_num)
  have hT : |(evalOpenPath (ZMod p) hq (g.map OpenLetter.det)).trace| ≤
      (neckC * 3 ^ g.length) * Real.sqrt p + 30 * 3 ^ g.length := by
    have := abs_sub_abs_le_abs_sub (evalOpenPath (ZMod p) hq (g.map OpenLetter.det)).trace
      (nfMat (ZMod p) (detNormalForm g)).trace
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC.le) hs0]
  have := abs_div_card_units_le hp13 (by positivity) (by positivity) hT
  rw [openPathNormTrace]
  refine this.trans (le_of_eq ?_)
  ring

/-- **The mask-only half of `NonRetainedDetTraceStmt`, unconditionally.** A deterministic path
whose normal form has no conference letters and a nontrivial mark permutation has normalized
torus trace at most `30 · 3^{|g|} / √p`. -/
theorem abs_openPathNormTrace_le_of_confWord_nil (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (hp13 : 13 ≤ p) (g : List DetLetter) (hw : (detNormalForm g).confWord = [])
    (hperm : (detNormalForm g).perm ≠ 1) :
    |openPathNormTrace (ZMod p) (card_zmod_mod_four p hp) (g.map OpenLetter.det)| ≤
      30 * 3 ^ g.length / Real.sqrt p := by
  have hq := card_zmod_mod_four p hp
  have hnf := abs_trace_nfMat_nil_le (K := ZMod p) (detNormalForm g) hw hperm
  have hnear := abs_trace_sub_le_of_near (near_evalDetPath_nfMat hq g)
  have hk2 : ((g.length : ℝ)) ^ 2 ≤ 3 ^ g.length := by exact_mod_cast nat_sq_le_three_pow _
  have hk0 : (1 : ℝ) ≤ 3 ^ g.length := one_le_pow₀ (by norm_num)
  have hT : |(evalOpenPath (ZMod p) hq (g.map OpenLetter.det)).trace| ≤
      0 * Real.sqrt p + 30 * 3 ^ g.length := by
    have := abs_sub_abs_le_abs_sub (evalOpenPath (ZMod p) hq (g.map OpenLetter.det)).trace
      (nfMat (ZMod p) (detNormalForm g)).trace
    nlinarith
  have := abs_div_card_units_le hp13 le_rfl (by positivity) hT
  rw [openPathNormTrace]
  refine this.trans (le_of_eq ?_)
  ring

end Paths

/-! ## Section 6: the remaining twisted case and Row 5 -/

section Reduction

/-- **The twisted remainder of `lem:rule`.** The `O(C_Q^{|g|} / √p)` trace bound for the
deterministic paths outside the pair stabilizer whose normal form has a nontrivial mark
permutation `π ≠ 1` and at least one conference letter. These are the twisted necklaces
`∑ ∏ m_i(x_i) χ(x_{i+1} - x_i)` with `x_{k+1} = π(x_1)`, which `thm:neck` does not cover. -/
def TwistedNonRetainedDetTraceStmt : Prop :=
  ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
    ∀ g : List DetLetter, isOutsidePairStabGap g → (detNormalForm g).perm ≠ 1 →
      (detNormalForm g).confWord ≠ [] →
      |openPathNormTrace (ZMod p) (card_zmod_mod_four p hp) (g.map OpenLetter.det)| ≤
        C * C_Q ^ g.length / Real.sqrt p

/-- **`NonRetainedDetTraceStmt` reduces to its twisted part.** The untwisted paths
(`π = 1`, via `thm:neck`) and the paths without conference letters are bounded
unconditionally. -/
theorem nonRetainedDetTraceStmt_of_twisted (h : TwistedNonRetainedDetTraceStmt) :
    NonRetainedDetTraceStmt := by
  obtain ⟨C, C_Q, hC, hCQ, hb⟩ := h
  have hN := neckC_pos
  refine ⟨C + 2 * neckC + 30, max C_Q 3, by positivity, le_max_of_le_left hCQ, ?_⟩
  intro p _ hp hp13 g hout
  have hs : 0 < Real.sqrt (p : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have h3 : (3 : ℝ) ^ g.length ≤ max C_Q 3 ^ g.length :=
    pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _
  have hQ : C_Q ^ g.length ≤ max C_Q 3 ^ g.length :=
    pow_le_pow_left₀ (by linarith) (le_max_left _ _) _
  have hM : 0 ≤ max C_Q 3 ^ g.length := pow_nonneg (by positivity) _
  have h30 : 0 ≤ (3 : ℝ) ^ g.length := by positivity
  have hCQ0 : 0 ≤ C_Q ^ g.length := pow_nonneg (by linarith) _
  have key : ∀ X : ℝ, 0 ≤ X → X ≤ (C + 2 * neckC + 30) * max C_Q 3 ^ g.length →
      X / Real.sqrt p ≤ (C + 2 * neckC + 30) * max C_Q 3 ^ g.length / Real.sqrt p :=
    fun X _ hX => div_le_div_of_nonneg_right hX hs.le
  by_cases hperm : (detNormalForm g).perm = 1
  · refine (abs_openPathNormTrace_le_of_perm_one p hp hp13 g hout hperm).trans
      (key _ (by positivity) ?_)
    nlinarith
  · by_cases hw : (detNormalForm g).confWord = []
    · refine (abs_openPathNormTrace_le_of_confWord_nil p hp hp13 g hw hperm).trans
        (key _ (by positivity) ?_)
      nlinarith
    · refine (hb p hp hp13 g hout hperm hw).trans (key _ (by positivity) ?_)
      nlinarith

/-- **Row 5 (`0.68634297`) from `lem:marginal`, `thm:open` and the twisted non-retained
paths.** The untwisted half of `NonRetainedDetTraceStmt` is discharged by `thm:neck`. -/
theorem paleyCliqueConst_lt_c68634297_of_marginal_open_twisted
    (hmarg : Paley.Mellin.MellinMarginalStmt)
    (hopen : Paley.FreeProb.Rows6To23.OpenWordCancellationStmt)
    (htw : TwistedNonRetainedDetTraceStmt) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c68634297_of_marginal_open_det hmarg hopen
    (nonRetainedDetTraceStmt_of_twisted htw)

end Reduction

end Paley.Arithmetic.NonRetainedDetSheafPush
