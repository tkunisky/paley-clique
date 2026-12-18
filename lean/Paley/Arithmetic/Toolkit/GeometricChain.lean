/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.S3AndMCChiStep
public import Paley.Arithmetic.FourierGeometricIrred
public import Paley.Arithmetic.MellinMultConv

/-!
# Appendix C: geometric stages on `Y = 𝔸¹ \ {0, 1}` and the conference step

This module connects the deterministic letters of Appendix C (`paper.tex`, ) and one
conference step to Weil sheaves on the Legendre base `Y = 𝔸¹ \ {0, 1}`.

1. **Explicit `S₃` mask conjugation (`map_traceFunction_openPermSheaf_openMaskSheaf`).** For all
 six mark permutations `π` and all four Klein masks, conjugating a mask by `openPermSheaf π`
 gives the mask with index `actMask π (maskToFin4 b₀ b₁)`, on traces at every point of `Y(K)`
 and on real torus traces (`realTrace_openPermSheaf_openMaskSheaf`). This makes explicit the
 mask that `exists_traceFunction_openPermSheaf_openMaskSheaf` only asserts to exist.
2. **Real torus traces (`realTrace`).** At every point of `Kˣ`, including `x = 1`, masks act on
 the real torus trace by `maskMat`, permutations by `permTorusMat`, and mask-and-permutation
 words by `evalOpenPath (g.map .det)` (`realTrace_openMaskPermSheaf`).
3. **Geometric stages (`TraceStage`).** A stage is a lisse, punctually pure, geometrically
 irreducible sheaf on `Y` of constant rank `r` whose real torus trace is within `ε` of a vector
 `v : Kˣ → ℝ` at every point. Masks, all six permutations and every mask-and-permutation word act
 on stages with no growth of `ε` (`TraceStage.mask`, `.perm`, `.word`).
4. **Ordinary insertions.** The Tate-normalized `Sym^k` of the Legendre sheaf (`normSymPower`) is
 an exact stage (`ε = 0`) of weight `0` and rank `k + 1` with vector `(-1)^k U_k(V/2) 1_Y`
 (`traceStage_normSymPower`), and so is its image under every mask-and-permutation word, with
 vector `(-1)^k evalOpenPath (g ++ [ordinary (k + 1)]) 1_Y` (`traceStage_word_normSymPower`).
5. **The conference step.** Every stage of rank at least two has, unconditionally, a Katz
 middle-convolution partner `E`, with the intermediate Fourier partner, `E` and the normalized
 output geometrically irreducible and pure of the expected weights (`TraceStage.exists_mc`).
 If the intermediate partner has correction rank at most `2r`, the conference kernel applied
 to the stage vector is within `4r/√q + ε √q` of the normalized trace `h_mc E`
 (`TraceStage.abs_conf_sub_h_mc_le`). For an ordinary insertion `k ≥ 1` after any
 mask-and-permutation gap this gives the `4(k + 1)/√q` comparison for the word
 `U g [ordinary (k + 1)]` (`exists_mc_conf_ordinary`).

Not done here:
- The correction-rank bound `correctionRank ≤ 2r` for the intermediate Fourier partner remains a
 hypothesis of the conference comparison. The necklace proof obtains it from its own chain data
 (regular trace expansions and the jump condition), which `Sym^k` of the Legendre sheaf does not
 have; for a tame input on `𝔸¹ \ {0, 1}` it should follow from the Fourier transform being
 lisse on `𝔾_m` and the Euler–Poincaré formula, which is not formalized.
- The `MC_χ` output `E` is lisse on an unspecified dense open, not shown to be lisse on `Y`, and
 its rank is not bounded. So the output is not a stage on `Y`, and a second conference step, a
 second insertion, or an arbitrary word with several `U`s is not covered.
- Pointwise stage errors do not survive the conference step: the comparison loses a factor `√q`
 on `ε`. Only exact stages give the `O(1/√q)` bound.
- The normalized trace of a full open path containing a conference step is not bounded here; the
 result above is a pointwise comparison of the row vector with `h_mc E`, not a trace bound.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace Paley.Arithmetic.AppendixAGeomChain

open TameCurveBound LegendreSheaf LegendreSymPower AppendixAAdmissible AppendixASheaf AppendixAS3

/-! ## Section 1: the explicit `S₃` mask conjugation -/

section ActMask

/-- The Klein mask `(b₀, b₁)` with `maskToFin4` index `m`. -/
def fin4ToMask : Fin 4 → Bool × Bool
  | 0 => (false, false)
  | 1 => (false, true)
  | 2 => (true, false)
  | 3 => (true, true)

theorem fin4ToMask_maskToFin4 (b₀ b₁ : Bool) : fin4ToMask (maskToFin4 b₀ b₁) = (b₀, b₁) := by
  cases b₀ <;> cases b₁ <;> rfl

theorem maskToFin4_fin4ToMask (m : Fin 4) :
    maskToFin4 (fin4ToMask m).1 (fin4ToMask m).2 = m := by
  fin_cases m <;> rfl

/-- The conjugation action `actMask` of a mark permutation, read on Boolean masks. -/
def actMaskBool (π : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool) : Bool × Bool :=
  fin4ToMask (actMask π (maskToFin4 b₀ b₁))

theorem maskToFin4_actMaskBool (π : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool) :
    maskToFin4 (actMaskBool π b₀ b₁).1 (actMaskBool π b₀ b₁).2 = actMask π (maskToFin4 b₀ b₁) :=
  maskToFin4_fin4ToMask _

theorem actMaskBool_one (b₀ b₁ : Bool) : actMaskBool 1 b₀ b₁ = (b₀, b₁) := by
  rw [actMaskBool, actMask_one, fin4ToMask_maskToFin4]

theorem actMaskBool_mul (π₁ π₂ : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool) :
    actMaskBool (π₁ * π₂) b₀ b₁ =
      actMaskBool π₁ (actMaskBool π₂ b₀ b₁).1 (actMaskBool π₂ b₀ b₁).2 := by
  rw [actMaskBool, actMaskBool, maskToFin4_actMaskBool, actMask_mul]

theorem actMaskBool_permRr (b₀ b₁ : Bool) : actMaskBool permRr b₀ b₁ = (b₁, b₀) := by
  cases b₀ <;> cases b₁ <;> decide

theorem actMaskBool_permRj (b₀ b₁ : Bool) : actMaskBool permRj b₀ b₁ = (xor b₀ b₁, b₁) := by
  cases b₀ <;> cases b₁ <;> decide

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]

/-- `π` moves the mask `(b₀, b₁)` at `z ∈ Y` to the mask `actMask π (b₀, b₁)` at `π(z)`. -/
def MaskActs (π : Equiv.Perm (Fin 3)) : Prop :=
  ∀ (b₀ b₁ : Bool) (z x : K), z ∉ punctures K →
    Spectral.pgl2Act (Quartet.permPGL π) (some z) = some x →
      maskFun b₀ b₁ z = maskFun (actMaskBool π b₀ b₁).1 (actMaskBool π b₀ b₁).2 x

theorem maskActs_one : MaskActs (K := K) 1 := by
  intro b₀ b₁ z x _ h
  rw [pgl2Act_permPGL_one, Option.some_inj] at h
  rw [h, actMaskBool_one]

theorem maskActs_mul {π₁ π₂ : Equiv.Perm (Fin 3)} (h₁ : MaskActs (K := K) π₁)
    (h₂ : MaskActs (K := K) π₂) : MaskActs (K := K) (π₁ * π₂) := by
  intro b₀ b₁ z x hz h
  obtain ⟨w, hw, hzw⟩ := exists_pgl2Act_some π₂ hz
  rw [pgl2Act_permPGL_mul, hzw] at h
  rw [h₂ b₀ b₁ z w hz hzw, h₁ _ _ w x hw h, actMaskBool_mul]

theorem maskActs_permRr : MaskActs (K := K) permRr := by
  intro b₀ b₁ z x _ h
  rw [pgl2Act_permPGL_permRr, Option.some_inj] at h
  subst h
  rw [actMaskBool_permRr]
  cases b₀ <;> cases b₁ <;> simp [maskFun, mul_comm]

theorem maskActs_permRj (hq : Fintype.card K % 4 = 1) : MaskActs (K := K) permRj := by
  intro b₀ b₁ z x hz h
  rw [pgl2Act_permPGL_permRj (ne_zero_of_not_mem_punctures hz), Option.some_inj] at h
  subst h
  rw [actMaskBool_permRj]
  exact maskFun_inv hq hz b₀ b₁

theorem maskActs_toPerm (hq : Fintype.card K % 4 = 1) (a : S3Word) :
    MaskActs (K := K) a.toPerm := by
  cases a
  · exact maskActs_one
  · exact maskActs_permRr
  · exact maskActs_permRj hq
  · exact maskActs_mul (maskActs_permRj hq) maskActs_permRr
  · exact maskActs_mul maskActs_permRr (maskActs_permRj hq)
  · exact maskActs_mul (maskActs_mul (maskActs_permRj hq) maskActs_permRr) (maskActs_permRj hq)

/-- **Every mark permutation moves masks by `actMask`.** -/
theorem maskActs (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3)) : MaskActs (K := K) π := by
  obtain ⟨a, rfl⟩ := S3Word.equivPerm.surjective π
  exact maskActs_toPerm hq a

variable [Fact (ringChar K ≠ 2)] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

local notation "pt" => puncturedAffineLinePoint K (punctures K)

omit [DecidableEq K] in
/-- **Exact `S₃` mask conjugation on sheaves, on traces.** For every mark permutation `π`, every
mask `(b₀, b₁)`, every sheaf `F` on `Y` and every `x ∈ Y(K)`,
`Tr(openPermSheaf π (openMaskSheaf b₀ b₁ F))(x) = Tr(openMaskSheaf c₀ c₁ (openPermSheaf π F))(x)`
with `(c₀, c₁)` the mask whose index is `actMask π (maskToFin4 b₀ b₁)`. This makes the
existential mask of `exists_traceFunction_openPermSheaf_openMaskSheaf` explicit. -/
theorem map_traceFunction_openPermSheaf_openMaskSheaf (hq : Fintype.card K % 4 = 1)
    (π : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool) (ι : PadicAlgCl l →+* ℂ)
    (F : WeilSheaf K l (legendreBase K)) (x : K) (hx : x ∉ punctures K) :
    ι ((openPermSheaf π (openMaskSheaf b₀ b₁ F)).traceFunction 1 (pt x hx)) =
      ι ((openMaskSheaf (actMaskBool π b₀ b₁).1 (actMaskBool π b₀ b₁).2
        (openPermSheaf π F)).traceFunction 1 (pt x hx)) := by
  classical
  obtain ⟨y, hy, hxy⟩ := exists_pgl2Act_some π⁻¹ hx
  rw [pgl2Act_permPGL_inv_iff] at hxy
  rw [traceFunction_openPermSheaf π _ x hx y hy hxy, map_traceFunction_openMaskSheaf hq,
    map_traceFunction_openMaskSheaf hq, traceFunction_openPermSheaf π _ x hx y hy hxy,
    maskVal_eq_maskFun, maskVal_eq_maskFun, torusUnit_val, torusUnit_val,
    maskActs hq π b₀ b₁ y x hy hxy]

end ActMask

/-! ## Section 2: real torus traces of mask and permutation operators -/

section RealTrace

open Matrix

theorem torusUnit_coe {K : Type u} [Field K] {x : Kˣ} (hx : (x : K) ∉ punctures K) :
    torusUnit hx = x :=
  Units.ext rfl

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- The real part of the torus trace of a sheaf on `Y`, extended by zero at `x = 1`. -/
def realTrace (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K)) (x : Kˣ) : ℝ :=
  (torusTrace ι F x).re

theorem torusTrace_of_mem (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K)) {x : Kˣ}
    (hx : (x : K) ∈ punctures K) : torusTrace ι F x = 0 :=
  dite_eq_right_of_eq_false (eq_false (not_not.mpr hx)) ..

theorem torusTrace_of_not_mem (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K))
    {x : Kˣ} (hx : (x : K) ∉ punctures K) :
    torusTrace ι F x =
      ι (F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) x hx)) :=
  dite_eq_left hx

/-- At a puncture of the torus, every entry of a permutation row meets a puncture. -/
theorem permTorusMat_eq_zero_of_mem (π : Equiv.Perm (Fin 3)) {x z : Kˣ}
    (hx : (x : K) ∈ punctures K) (hz : (z : K) ∉ punctures K) : permTorusMat K π x z = 0 := by
  rw [permTorusMat_apply]
  refine ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ ?_)
  have hm : IsMark (some (x : K)) := (isMark_some_iff_mem_punctures _).mpr hx
  rw [← h, isMark_pgl2Act_iff] at hm
  exact hz ((isMark_some_iff_mem_punctures _).mp hm)

variable [Fact (ringChar K ≠ 2)]

/-- The mask operator multiplies the torus trace by the mask, at every point of the torus. -/
theorem torusTrace_openMaskSheaf (hq : Fintype.card K % 4 = 1) (ι : PadicAlgCl l →+* ℂ)
    (b₀ b₁ : Bool) (F : WeilSheaf K l (legendreBase K)) (x : Kˣ) :
    torusTrace ι (openMaskSheaf b₀ b₁ F) x = (maskVal K b₀ b₁ x : ℂ) * torusTrace ι F x := by
  by_cases hx : (x : K) ∈ punctures K
  · rw [torusTrace_of_mem ι _ hx, torusTrace_of_mem ι _ hx, mul_zero]
  · rw [torusTrace_of_not_mem ι _ hx, torusTrace_of_not_mem ι _ hx,
      map_traceFunction_openMaskSheaf hq, torusUnit_coe]

omit [Fact (ringChar K ≠ 2)] in
/-- The permutation operator acts on the torus trace by `permTorusMat`, at every point of the
torus (at `x = 1` both sides vanish). -/
theorem torusTrace_openPermSheaf (ι : PadicAlgCl l →+* ℂ) (π : Equiv.Perm (Fin 3))
    (F : WeilSheaf K l (legendreBase K)) (x : Kˣ) :
    torusTrace ι (openPermSheaf π F) x =
      ∑ y : Kˣ, (permTorusMat K π x y : ℂ) * torusTrace ι F y := by
  by_cases hx : (x : K) ∈ punctures K
  · rw [torusTrace_of_mem ι _ hx]
    refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm
    by_cases hz : (z : K) ∈ punctures K
    · rw [torusTrace_of_mem ι _ hz, mul_zero]
    · rw [permTorusMat_eq_zero_of_mem π hx hz, Complex.ofReal_zero, zero_mul]
  · rw [torusTrace_of_not_mem ι _ hx, map_traceFunction_openPermSheaf, torusUnit_coe]

theorem realTrace_openMaskSheaf (hq : Fintype.card K % 4 = 1) (ι : PadicAlgCl l →+* ℂ)
    (b₀ b₁ : Bool) (F : WeilSheaf K l (legendreBase K)) :
    realTrace ι (openMaskSheaf b₀ b₁ F) = maskMat K b₀ b₁ *ᵥ realTrace ι F := by
  funext x
  rw [realTrace, torusTrace_openMaskSheaf hq, Complex.re_ofReal_mul, maskMat,
    Matrix.mulVec_diagonal, realTrace]

omit [Fact (ringChar K ≠ 2)] in
theorem realTrace_openPermSheaf (ι : PadicAlgCl l →+* ℂ) (π : Equiv.Perm (Fin 3))
    (F : WeilSheaf K l (legendreBase K)) :
    realTrace ι (openPermSheaf π F) = permTorusMat K π *ᵥ realTrace ι F := by
  funext x
  rw [realTrace, torusTrace_openPermSheaf, Complex.re_sum, Matrix.mulVec, dotProduct]
  simp_rw [Complex.re_ofReal_mul, realTrace]

/-- **Mask-and-permutation words act on real torus traces by their matrices**, at every point
of the torus, including `x = 1`. -/
theorem realTrace_openMaskPermSheaf (hq : Fintype.card K % 4 = 1) (ι : PadicAlgCl l →+* ℂ)
    (F : WeilSheaf K l (legendreBase K)) :
    ∀ g : List DetLetter, IsMaskPermWord g →
      realTrace ι (openMaskPermSheaf g F) = evalOpenPath K hq (g.map .det) *ᵥ realTrace ι F
  | [], _ => by simp [openMaskPermSheaf]
  | l :: g, hg => by
    have ih := realTrace_openMaskPermSheaf hq ι F g fun l' hl' ↦ hg l' (List.mem_cons_of_mem _ hl')
    have hl : l ≠ .confStep := hg l List.mem_cons_self
    rw [List.map_cons, evalOpenPath, ← Matrix.mulVec_mulVec, ← ih]
    cases l with
    | mask b₀ b₁ => exact realTrace_openMaskSheaf hq ι b₀ b₁ _
    | perm π => exact realTrace_openPermSheaf ι π _
    | confStep => exact absurd rfl hl

/-- **`S₃` mask conjugation on real torus traces.** -/
theorem realTrace_openPermSheaf_openMaskSheaf (hq : Fintype.card K % 4 = 1)
    (ι : PadicAlgCl l →+* ℂ) (π : Equiv.Perm (Fin 3)) (b₀ b₁ : Bool)
    (F : WeilSheaf K l (legendreBase K)) :
    realTrace ι (openPermSheaf π (openMaskSheaf b₀ b₁ F)) =
      realTrace ι (openMaskSheaf (actMaskBool π b₀ b₁).1 (actMaskBool π b₀ b₁).2
        (openPermSheaf π F)) := by
  funext x
  by_cases hx : (x : K) ∈ punctures K
  · rw [realTrace, realTrace, torusTrace_of_mem ι _ hx, torusTrace_of_mem ι _ hx]
  · rw [realTrace, realTrace, torusTrace_of_not_mem ι _ hx, torusTrace_of_not_mem ι _ hx,
      map_traceFunction_openPermSheaf_openMaskSheaf hq]

end RealTrace

/-! ## Section 3: geometric stages on `Y` and their deterministic transitions -/

section Stage

open Matrix

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]

/-- A matrix with row sums of absolute values at most one moves a uniform approximation by at
most its size. -/
theorem abs_mulVec_sub_le {M : Matrix Kˣ Kˣ ℝ} (hM : RowBound M) {a b : Kˣ → ℝ} {ε : ℝ}
    (h : ∀ y, |a y - b y| ≤ ε) (x : Kˣ) : |(M *ᵥ a) x - (M *ᵥ b) x| ≤ ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h 1)
  rw [mulVec, mulVec, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  calc |∑ y, (M x y * a y - M x y * b y)| ≤ ∑ y, |M x y| * ε := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (h y) (abs_nonneg _)
    _ = (∑ y, |M x y|) * ε := (Finset.sum_mul ..).symm
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (hM x) hε
    _ = ε := one_mul ε

/-- Mask-and-permutation words have row sums of absolute values at most one. -/
theorem rowBound_evalOpenPath_maskPerm (hq : Fintype.card K % 4 = 1) :
    ∀ g : List DetLetter, IsMaskPermWord g → RowBound (evalOpenPath K hq (g.map .det))
  | [], _ => rowBound_one
  | l :: g, hg => by
    have ih := rowBound_evalOpenPath_maskPerm hq g fun l' hl' ↦
      hg l' (List.mem_cons_of_mem _ hl')
    have hl : l ≠ .confStep := hg l List.mem_cons_self
    rw [List.map_cons, evalOpenPath]
    refine rowBound_mul ?_ ih
    cases l with
    | mask b₀ b₁ => exact rowBound_maskMat b₀ b₁
    | perm π => exact rowBound_permTorusMat π
    | confStep => exact absurd rfl hl

variable [Fact (ringChar K ≠ 2)] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- **A geometric stage on `Y = 𝔸¹ \ {0, 1}`.** The sheaf `F` is lisse, punctually pure of weight
`w`, geometrically irreducible, of constant stalk rank `r`, and its real torus trace (extended by
zero at `x = 1`) is within `ε` of the finite-field vector `v` at every point of `Kˣ`. -/
structure TraceStage (ι : PadicAlgCl l →+* ℂ) (F : WeilSheaf K l (legendreBase K)) (w : ℝ)
    (r : ℕ) (v : Kˣ → ℝ) (ε : ℝ) : Prop where
  lisse : F.IsLisse
  pure : F.IsPunctuallyPureOfWeight ι w
  geom : F.IsGeometricallyIrreducible
  rank : ∀ y, Module.finrank (PadicAlgCl l) (F.stalk y).carrier = r
  approx : ∀ x, |realTrace ι F x - v x| ≤ ε

namespace TraceStage

variable {ι : PadicAlgCl l →+* ℂ} {F : WeilSheaf K l (legendreBase K)} {w : ℝ} {r : ℕ}
  {v : Kˣ → ℝ} {ε : ℝ}

/-- **Masks act on stages with no error growth.** -/
theorem mask (hq : Fintype.card K % 4 = 1) (p : TraceStage ι F w r v ε) (b₀ b₁ : Bool) :
    TraceStage ι (openMaskSheaf b₀ b₁ F) w r (maskMat K b₀ b₁ *ᵥ v) ε where
  lisse := isLisse_openMaskSheaf b₀ b₁ p.lisse
  pure := isPunctuallyPureOfWeight_openMaskSheaf b₀ b₁ p.pure
  geom := isGeometricallyIrreducible_openMaskSheaf b₀ b₁ p.geom
  rank y := by rw [finrank_stalk_openMaskSheaf, p.rank]
  approx x := by
    rw [realTrace_openMaskSheaf hq]
    exact abs_mulVec_sub_le (rowBound_maskMat b₀ b₁) p.approx x

omit [Fact (ringChar K ≠ 2)] in
/-- **All six mark permutations act on stages with no error growth.** -/
theorem perm (p : TraceStage ι F w r v ε) (π : Equiv.Perm (Fin 3)) :
    TraceStage ι (openPermSheaf π F) w r (permTorusMat K π *ᵥ v) ε where
  lisse := isLisse_openPermSheaf π p.lisse
  pure := isPunctuallyPureOfWeight_openPermSheaf π p.pure
  geom := isGeometricallyIrreducible_openPermSheaf π p.geom
  rank := finrank_stalk_openPermSheaf π p.rank
  approx x := by
    rw [realTrace_openPermSheaf]
    exact abs_mulVec_sub_le (rowBound_permTorusMat π) p.approx x

/-- **Mask-and-permutation words act on stages with no error growth.** -/
theorem word (hq : Fintype.card K % 4 = 1) (p : TraceStage ι F w r v ε) (g : List DetLetter)
    (hg : IsMaskPermWord g) :
    TraceStage ι (openMaskPermSheaf g F) w r (evalOpenPath K hq (g.map .det) *ᵥ v) ε where
  lisse := isLisse_openMaskPermSheaf g p.lisse
  pure := isPunctuallyPureOfWeight_openMaskPermSheaf g p.pure
  geom := isGeometricallyIrreducible_openMaskPermSheaf g p.geom
  rank := finrank_stalk_openMaskPermSheaf g p.rank
  approx x := by
    rw [realTrace_openMaskPermSheaf hq ι F g hg]
    exact abs_mulVec_sub_le (rowBound_evalOpenPath_maskPerm hq g hg) p.approx x

omit [Fact (ringChar K ≠ 2)] in
/-- An exact stage (`ε = 0`) has real torus trace equal to its vector. -/
theorem realTrace_eq (p : TraceStage ι F w r v 0) : realTrace ι F = v :=
  funext fun x ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (p.approx x))

end TraceStage

end Stage

/-! ## Section 4: the Tate-normalized symmetric powers of the Legendre sheaf -/

section SymPower

open Matrix Polynomial Chebyshev

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- The indicator of `Y(K) = K \ {0, 1}` on the torus `Kˣ`. -/
def yInd (K : Type*) [Field K] [DecidableEq K] (x : Kˣ) : ℝ :=
  if (x : K) ∈ punctures K then 0 else 1

omit [Fact (ringChar K ≠ 2)] in
theorem evalOpenPath_singleton_ordinary (hq : Fintype.card K % 4 = 1) (d : ℕ) :
    evalOpenPath K hq [.ordinary d] = ordinaryOp K d := by
  simp [evalOpenPath, evalOpenLetter]

/-- `Sym^k` of the Legendre sheaf, Tate-normalized to weight `0` by `q^{-k/2}`. -/
def normSymPower (ι : PadicAlgCl l →+* ℂ) (k : ℕ) : WeilSheaf K l (legendreBase K) :=
  (legendreSymPower K l k).constantTwist (MellinMultConv.halfTwist K l ι ^ k)

variable (ι : PadicAlgCl l →+* ℂ) (k : ℕ)

omit [DecidableEq K] in
theorem isLisse_normSymPower : (normSymPower (K := K) ι k).IsLisse :=
  WeilSheaf.isLisse_constantTwist.mpr (isLisse_legendreSymPower K l k)

omit [DecidableEq K] in
theorem isGeometricallyIrreducible_normSymPower :
    (normSymPower (K := K) ι k).IsGeometricallyIrreducible :=
  LegendreSymIrred.isGeometricallyIrreducible_legendreSymPower K l k

omit [DecidableEq K] in
theorem finrank_stalk_normSymPower (y : (legendreBase K).finitePoints) :
    Module.finrank (PadicAlgCl l) ((normSymPower (K := K) ι k).stalk y).carrier = k + 1 := by
  obtain ⟨e⟩ := (legendreSymPower K l k).nonempty_equiv_stalk_constantTwist
    (MellinMultConv.halfTwist K l ι ^ k) y
  exact e.toLinearEquiv.finrank_eq.trans (finrank_stalk_legendreSymPower K l k y)

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] [Fact (ringChar K ≠ l)] in
theorem norm_map_halfTwist_pow :
    ‖ι ((MellinMultConv.halfTwist K l ι ^ k : (PadicAlgCl l)ˣ) : PadicAlgCl l)‖ =
      (Nat.card K : ℝ) ^ (-(k : ℝ) / 2) := by
  rw [Units.val_pow_eq_pow_val, map_pow, MellinMultConv.map_halfTwist, norm_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Nat.card_eq_fintype_card, Real.sqrt_eq_rpow, neg_div, Real.rpow_neg (by positivity),
    inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 2
  ring

omit [DecidableEq K] in
theorem isPunctuallyPureOfWeight_normSymPower :
    (normSymPower (K := K) ι k).IsPunctuallyPureOfWeight ι 0 :=
  (isPunctuallyPureOfWeight_legendreSymPower K l ι k).constantTwist_zero
    (norm_map_halfTwist_pow ι k)

/-- **Exact trace of the normalized symmetric power.** On the torus its real trace is
`(-1)^k U_k(V/2)` on `Y(K)` and `0` at `x = 1`, that is `(-1)^k` times `ordinaryOp K (k + 1)`
applied to the indicator of `Y(K)`. -/
theorem realTrace_normSymPower (hq : Fintype.card K % 4 = 1) :
    realTrace ι (normSymPower ι k) = (-1 : ℝ) ^ k • (ordinaryOp K (k + 1) *ᵥ yInd K) := by
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ordinaryOp, mulVec_diagonal, yInd]
  by_cases hx : (x : K) ∈ punctures K
  · rw [realTrace, torusTrace_of_mem ι _ hx, ite_eq_left_of_eq_true _ _ (eq_true hx)]
    simp
  · rw [realTrace, torusTrace_of_not_mem ι _ hx, ite_eq_right_of_eq_false _ _ (eq_false hx),
      normSymPower,
      WeilSheaf.traceFunction_constantTwist, pow_one, map_mul, ← legendreBasePoint_eq hx,
      map_traceFunction_legendreSymPower_signed ι k (x : K), Units.val_pow_eq_pow_val, map_pow,
      MellinMultConv.map_halfTwist, ← torusVertexV_eq_legendreV hq]
    have hs : (Real.sqrt (Fintype.card K)) ^ k = (Fintype.card K : ℝ) ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    have hpos : 0 < (Real.sqrt (Fintype.card K)) ^ k := by
      have : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
      positivity
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← hs]
    simp only [Nat.add_sub_cancel, Complex.ofReal_re, inv_pow]
    field_simp

/-- **The ordinary insertion as a stage.** For every `k`, the normalized `Sym^k` is an exact
stage of weight `0` and rank `k + 1` with vector `(-1)^k U_k(V/2) · 1_Y`. -/
theorem traceStage_normSymPower (hq : Fintype.card K % 4 = 1) :
    TraceStage ι (normSymPower ι k) 0 (k + 1)
      ((-1 : ℝ) ^ k • (ordinaryOp K (k + 1) *ᵥ yInd K)) 0 where
  lisse := isLisse_normSymPower ι k
  pure := isPunctuallyPureOfWeight_normSymPower ι k
  geom := isGeometricallyIrreducible_normSymPower ι k
  rank := finrank_stalk_normSymPower ι k
  approx x := by rw [realTrace_normSymPower ι k hq, sub_self, abs_zero]

/-- **Deterministic gaps after an ordinary insertion, as exact stages.** For every mask-and-
permutation word `g` the sheaf `openMaskPermSheaf g (normSymPower ι k)` is an exact stage whose
vector is `(-1)^k` times the open-path matrix of `g ++ [.ordinary (k + 1)]` applied to `1_Y`. -/
theorem traceStage_word_normSymPower (hq : Fintype.card K % 4 = 1) (g : List DetLetter)
    (hg : IsMaskPermWord g) :
    TraceStage ι (openMaskPermSheaf g (normSymPower ι k)) 0 (k + 1)
      ((-1 : ℝ) ^ k • (evalOpenPath K hq (g.map .det ++ [.ordinary (k + 1)]) *ᵥ yInd K)) 0 := by
  have h := (traceStage_normSymPower ι k hq).word hq g hg
  rwa [mulVec_smul, mulVec_mulVec, ← evalOpenPath_singleton_ordinary hq,
    ← evalOpenPath_append] at h

end SymPower

/-! ## Section 5: the conference step `MC_χ` on a stage -/

section Conference

open Matrix

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] in
/-- Any property of sheaves on punctured lines is carried along `transportPunctures`. -/
theorem transportPunctures_of {S S' : Finset K} (e : S = S')
    (P : ∀ T : Finset K, WeilSheaf K l (puncturedAffineLine K T) → Prop)
    {F : WeilSheaf K l (puncturedAffineLine K S)} (h : P S F) :
    P S' (transportPunctures e F) := by
  subst e
  exact h

/-- The Katz input datum of a sheaf on `Y`, on `𝔸¹ \ insert 0 {1}` with the empty mask. -/
abbrev katzDatum (F : WeilSheaf K l (legendreBase K))
    (hF : (transportPunctures (punctures_eq K) F).IsLisse) : WeilSheaf.LisseOnDenseOpen K l :=
  NecklaceMC.maskedDatum _ ∅ (Finset.empty_subset _) (transportPunctures (punctures_eq K) F) hF

omit [Fact (ringChar K ≠ 2)] in
/-- Each row of the conference kernel has absolute sum at most `√q`. -/
theorem sum_abs_confTorusOp_le (hq : Fintype.card K % 4 = 1) (x : Kˣ) :
    ∑ y : Kˣ, |confTorusOp K x y| ≤ Real.sqrt (Fintype.card K) := by
  have hq0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hs : 0 < Real.sqrt (Fintype.card K) := Real.sqrt_pos.mpr hq0
  have hy : ∀ y : Kˣ, |confTorusOp K x y| ≤ (Real.sqrt (Fintype.card K))⁻¹ := by
    intro y
    rw [confTorusOp_apply hq, abs_mul, abs_inv, abs_of_pos hs]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hs.le) (abs_quadraticChar_le_one _)
  calc ∑ y : Kˣ, |confTorusOp K x y| ≤ ∑ _y : Kˣ, (Real.sqrt (Fintype.card K))⁻¹ :=
        Finset.sum_le_sum fun y _ ↦ hy y
    _ = (Fintype.card Kˣ : ℝ) * (Real.sqrt (Fintype.card K))⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card K : ℝ) * (Real.sqrt (Fintype.card K))⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hs.le)
        have h : Fintype.card Kˣ ≤ Fintype.card K := by
          rw [Fintype.card_units]
          exact Nat.sub_le _ _
        exact_mod_cast h
    _ = Real.sqrt (Fintype.card K) := by
        rw [← div_eq_mul_inv, Real.div_sqrt]

namespace TraceStage

variable {ι : PadicAlgCl l →+* ℂ} {F : WeilSheaf K l (legendreBase K)} {w : ℝ} {r : ℕ}
  {v : Kˣ → ℝ} {ε : ℝ}

omit [Fact (ringChar K ≠ 2)] in
theorem lisse_transport (p : TraceStage ι F w r v ε) :
    (transportPunctures (punctures_eq K) F).IsLisse :=
  transportPunctures_of (punctures_eq K) (fun _ G ↦ G.IsLisse) p.lisse

/-- **Unconditional `MC_χ` partner of a stage.** Every stage of rank at least two has a Katz
middle-convolution partner `E` (input: the stage sheaf on `𝔸¹ \ {0, 1}` with the empty mask). The
intermediate Fourier partner `hP.choose` and the output `E` are geometrically irreducible and pure
of weights `w + 1` and `w + 2`, and the Tate-normalized output `normalize E` is geometrically
irreducible and pure of weight `w`. No nonexceptionality, rank or monodromy hypothesis is used:
the input rank `r ≥ 2` excludes the punctual and Artin–Schreier obstructions
(`FourierGeom.exists_middleConvolution_geometricallyIrreducible`). -/
theorem exists_mc (p : TraceStage ι F w r v ε) (hr : 2 ≤ r) {ψ : AddChar K (PadicAlgCl l)}
    (hψ : ψ ≠ 1) :
    ∃ (E : WeilSheaf.LisseOnDenseOpen K l)
      (hP : KatzMC.IsMiddleConvolutionPartner ψ (katzDatum F p.lisse_transport) E),
      hP.choose.sheaf.IsGeometricallyIrreducible ∧
      hP.choose.sheaf.IsPunctuallyPureOfWeight ι (w + 1) ∧
      E.sheaf.IsGeometricallyIrreducible ∧ E.sheaf.IsPunctuallyPureOfWeight ι (w + 2) ∧
      (KatzMC.normalize E).sheaf.IsGeometricallyIrreducible ∧
      (KatzMC.normalize E).sheaf.IsPunctuallyPureOfWeight ι w := by
  set D := katzDatum F p.lisse_transport
  have hg : D.sheaf.IsGeometricallyIrreducible :=
    NecklaceMC.isGeometricallyIrreducible_maskTwistOnPunctured _ _ _
      (transportPunctures_of (punctures_eq K) (fun _ G ↦ G.IsGeometricallyIrreducible) p.geom)
  have hw : D.sheaf.IsPunctuallyPureOfWeight ι w :=
    NecklaceMC.isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ _
      (transportPunctures_of (punctures_eq K) (fun _ G ↦ G.IsPunctuallyPureOfWeight ι w) p.pure)
  have hrk : ∀ a, Module.finrank (PadicAlgCl l)
      ((transportPunctures (punctures_eq K) F).stalk a).carrier = r :=
    transportPunctures_of (punctures_eq K)
      (fun _ G ↦ ∀ a, Module.finrank (PadicAlgCl l) (G.stalk a).carrier = r) p.rank
  obtain ⟨z, hz⟩ := (D.U ↘ Spec (.of K)).exists_mem_finitePoints
  have hr' : 2 ≤ Module.finrank (PadicAlgCl l) (D.sheaf.stalk ⟨z, hz⟩).carrier :=
    (hrk ⟨z, hz⟩ ▸ hr).trans_eq (NecklaceMC.finrank_stalk_maskTwistOnPunctured (insert 0 {1}) ∅
      (Finset.empty_subset _) (transportPunctures (punctures_eq K) F) ⟨z, hz⟩).symm
  obtain ⟨-, E, -, -, -, -, -, -, hmc, hE, hwE, hN, hwN⟩ :=
    FourierGeom.exists_middleConvolution_geometricallyIrreducible hψ hg hr' hw
  obtain ⟨hFT, -⟩ := hmc.choose_spec
  have hPg := FourierGeom.isGeometricallyIrreducible_fourierPartner hψ hg hFT
  have hPw := NecklaceMC.pure_fourierPartner hψ
    (NecklaceMC.isIrreducibleLisse_of_geometricallyIrreducible hg) hw hFT
  exact ⟨E, hmc, hPg, hPw, hE, hwE, hN, hwN⟩

/-- **Conference step on a stage of weight `0`.** If the intermediate Fourier partner of a Katz
partner `E` has correction rank at most `2r`, then at every `x ∈ Kˣ` the conference kernel applied
to the stage vector `v` is within `4r/√q + ε √q` of the normalized `MC_χ` trace `h_mc E`. For an
exact stage (`ε = 0`) this is `4r/√q`; for `ε > 0` the pointwise error is amplified by `√q`,
since a row of the conference kernel has absolute sum about `√q`. -/
theorem abs_conf_sub_h_mc_le (hq : Fintype.card K % 4 = 1) (p : TraceStage ι F 0 r v ε)
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) {E : WeilSheaf.LisseOnDenseOpen K l}
    (hP : KatzMC.IsMiddleConvolutionPartner ψ (katzDatum F p.lisse_transport) E)
    (hc : NecklaceMC.correctionRank hP.choose ≤ 2 * r) (x : Kˣ) :
    |(confTorusOp K *ᵥ v) x - NecklaceMC.h_mc ι ψ E x| ≤
      4 * r / Real.sqrt (Fintype.card K) + ε * Real.sqrt (Fintype.card K) := by
  have hw : (transportPunctures (punctures_eq K) F).IsPunctuallyPureOfWeight ι 0 :=
    transportPunctures_of (punctures_eq K) (fun _ G ↦ G.IsPunctuallyPureOfWeight ι 0) p.pure
  obtain ⟨a, ha⟩ := (puncturedAffineLine K (insert 0 {1}) ↘ Spec (.of K)).exists_mem_finitePoints
  have hrk : Module.finrank (PadicAlgCl l)
      ((transportPunctures (punctures_eq K) F).stalk ⟨a, ha⟩).carrier ≤ r :=
    (transportPunctures_of (punctures_eq K)
      (fun _ G ↦ ∀ a, Module.finrank (PadicAlgCl l) (G.stalk a).carrier = r) p.rank _).le
  have hmc := abs_sum_confTorusOp_re_torusTrace_sub_h_mc_le hq hψ hw hP hrk hc x
  have hε : 0 ≤ ε := (abs_nonneg _).trans (p.approx 1)
  have herr : |(confTorusOp K *ᵥ v) x - ∑ y : Kˣ, confTorusOp K x y * (torusTrace ι F y).re| ≤
      ε * Real.sqrt (Fintype.card K) := by
    rw [mulVec, dotProduct, ← Finset.sum_sub_distrib]
    calc |∑ y, (confTorusOp K x y * v y - confTorusOp K x y * (torusTrace ι F y).re)|
        ≤ ∑ y, |confTorusOp K x y| * ε := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
          rw [← mul_sub, abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (p.approx y) (abs_nonneg _)
      _ = (∑ y, |confTorusOp K x y|) * ε := (Finset.sum_mul ..).symm
      _ ≤ Real.sqrt (Fintype.card K) * ε := mul_le_mul_of_nonneg_right
          (sum_abs_confTorusOp_le hq x) hε
      _ = ε * Real.sqrt (Fintype.card K) := mul_comm _ _
  calc |(confTorusOp K *ᵥ v) x - NecklaceMC.h_mc ι ψ E x|
      ≤ |(confTorusOp K *ᵥ v) x - ∑ y : Kˣ, confTorusOp K x y * (torusTrace ι F y).re| +
        |∑ y : Kˣ, confTorusOp K x y * (torusTrace ι F y).re - NecklaceMC.h_mc ι ψ E x| :=
        abs_sub_le _ _ _
    _ ≤ _ := by
        rw [add_comm (4 * (r : ℝ) / _)]
        exact add_le_add herr hmc

end TraceStage

end Conference

/-! ## Section 6: one conference step after an ordinary insertion -/

section Payoff

open Matrix

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- **A conference step after an ordinary insertion and a deterministic gap.** For every
`k ≥ 1`, every mask-and-permutation word `g` and every nontrivial `ψ`, the sheaf
`F = openMaskPermSheaf g (normSymPower ι k)` on `Y` has, unconditionally, a Katz `MC_χ` partner
`E` with `E` and `normalize E` geometrically irreducible and `normalize E` pure of weight `0`.
If the intermediate Fourier partner has correction rank at most `2(k + 1)`, then at every
`x ∈ Kˣ` the open-path vector
`(-1)^k (evalOpenPath (U :: g ++ [ordinary (k + 1)]) 1_Y)(x)` is within `4(k + 1)/√q` of the
normalized `MC_χ` trace `h_mc E x`. -/
theorem exists_mc_conf_ordinary (hq : Fintype.card K % 4 = 1) (ι : PadicAlgCl l →+* ℂ)
    {k : ℕ} (hk : 1 ≤ k) (g : List DetLetter) (hg : IsMaskPermWord g)
    {ψ : AddChar K (PadicAlgCl l)} (hψ : ψ ≠ 1) :
    ∃ (E : WeilSheaf.LisseOnDenseOpen K l)
      (hP : KatzMC.IsMiddleConvolutionPartner ψ
        (katzDatum (openMaskPermSheaf g (normSymPower ι k))
          ((traceStage_word_normSymPower ι k hq g hg).lisse_transport)) E),
      E.sheaf.IsGeometricallyIrreducible ∧
      (KatzMC.normalize E).sheaf.IsGeometricallyIrreducible ∧
      (KatzMC.normalize E).sheaf.IsPunctuallyPureOfWeight ι 0 ∧
      (NecklaceMC.correctionRank hP.choose ≤ 2 * (k + 1) → ∀ x : Kˣ,
        |(-1 : ℝ) ^ k * (evalOpenPath K hq
            (.det .confStep :: (g.map .det ++ [.ordinary (k + 1)])) *ᵥ yInd K) x -
          NecklaceMC.h_mc ι ψ E x| ≤ 4 * (k + 1) / Real.sqrt (Fintype.card K)) := by
  have p := traceStage_word_normSymPower ι k hq g hg
  obtain ⟨E, hP, -, -, hE, -, hN, hwN⟩ := p.exists_mc (by omega) hψ
  refine ⟨E, hP, hE, hN, by simpa using hwN, fun hc x ↦ ?_⟩
  have h := p.abs_conf_sub_h_mc_le hq hψ hP hc x
  rw [zero_mul, add_zero, mulVec_smul, Pi.smul_apply, smul_eq_mul] at h
  rw [evalOpenPath, evalOpenLetter, evalDetLetter, ← mulVec_mulVec]
  push_cast at h ⊢
  exact h

end Payoff

end Paley.Arithmetic.AppendixAGeomChain
