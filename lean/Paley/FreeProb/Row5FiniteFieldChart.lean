/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row5SineSpaceModel
public import Paley.FreeProb.QuartetUnconditionalMellin
public import Paley.FreeProb.SignChartAndCliqueFaces
public import Paley.FreeProb.TwoCopiesRowLimitBridge
import Mathlib.Tactic

/-!
# Concrete finite-field chart for the Row 5 sine-space model

: the concrete finite-field realization of the base generator `s` of the Row 5 quartet
algebra on the sine corner `PrimeSineCorner p hp` (the manuscript
lines 1208–1335), with exact generator identities and finite-field marginal trace bounds.

* Section 1 (`SquareChart`): the square-chart conference operator `sqChartU K`
 (`s = Q₊ U Q₊`, `paper.tex:1219-1223`) is invariant under simultaneous inversion
 (`projConfR_invSquare`, via the switching identity for `permPGL (swap 0 1)`), hence commutes
 with the sine projection (`sineProj_mul_sqChartU`); `sineCornerS K hq = e_q s` is the base
 generator in `SineCorner K hq`.
* Section 2 (`ChebyshevTwo`): from `U² = 1` on `ℙ¹(K)` and `1_Q = (1 + χ)/2 - δ₀/2`, the exact
 identity `2 s² - 1 = 4 B₀^{pair} - (2/q) J - (1/q) I` on `Q_q` (`two_sqChartU_sq_sub_one`),
 where `B₀^{pair} = unsignedPairKernel`; the all-ones `J` is inversion-even and dies on the sine
 space, giving `T₂(s) + (1/q) 1 = 4 e B₀^{pair} e` in the corner (`evalChebT_two_sineCornerS`).
* Section 3 (`SignCompression`): the unsigned 3-pair compression `P B₀ P = 3 P B₀^{pair} P`
 (`signProj_mul_opB0_mul_signProj`) and the centered-square replacement give the **exact**
 identity `P T₂(s) P = sineCornerPT2P` (`sineCornerSignProj_mul_T2_mul_signProj`), with no
 `O(1/q)` correction, and `P s P = embed(P X P)`.
* Section 4 (`PrimeTraces`): for primes `p ≡ 1 (mod 4)`, `13 ≤ p`, unconditional finite-field
 trace bounds against the model values `quartetTau (chebT k)` and
 `quartetTau (E (P T_k(s) P))`: `T₀` exact; `T₁` within `3/(2√p)`; `T₂` within `3/√p + 1/p`;
 `P` and `P T₀ P` within `5/(3|D_p|)`; `P T₁ P` within `5/(6√p)`; `P T₂ P` within `14/(3√p)`;
 and the Mellin generator `Φ_{1,0}` within `3/(2√p)` of its semicircular marginal `0`.
* Section 5 (`GeneralWordRule`): the deterministic expectation of an arbitrary-length word
 `T_{j₀}(s) P T_{j₁}(s) ⋯ P T_{j_k}(s)` on the `s`-dependent model `quartetSymModel`, reduced to
 the tree spine expectation of the product of pair averages (`quartetSymE_evalDetWord`).

Not covered here: base traces of `T_k(s)` for `k ≥ 3`, the general uncompressed Mellin
generators `Φ_{a,b}` and their reduction to `Mellin.MellinMarginalStmt` (these need the
character diagonalization of the pair kernels on the sine space, which is not yet formalized),
and a closed-form Chebyshev expansion of the spine expectation in Section 5.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row5FiniteFieldChart

open Paley.FreeProb.Row5SineSpaceModel Paley.FreeProb.AmalgamatedCentering
open scoped Matrix

/-! ## Section 1: Inversion on the square chart and the base generator `s` -/

section SquareChart

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem squareSet_ne_zero (x : Quartet.squareSet K) : x.val ≠ 0 := by
  intro h
  have hx : quadraticChar K x.val = 1 := (Finset.mem_filter.mp x.property).2
  rw [h, quadraticChar_zero] at hx
  exact zero_ne_one hx

theorem quadraticChar_squareSet (x : Quartet.squareSet K) : quadraticChar K x.val = 1 :=
  (Finset.mem_filter.mp x.property).2

theorem invPermMat_mul_apply (hq : Fintype.card K % 4 = 1)
    (M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) (x y : Quartet.squareSet K) :
    (invPermMat K hq * M) x y = M (invSquare hq x) y := by
  simp only [Matrix.mul_apply, invPermMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (invSquare hq x)]
  · simp [invSquare_invSquare hq]
  · intro z _ hz
    have hne : invSquare hq z ≠ x := fun h => hz (by rw [← h, invSquare_invSquare hq])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_invPermMat_apply (hq : Fintype.card K % 4 = 1)
    (M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) (x y : Quartet.squareSet K) :
    (M * invPermMat K hq) x y = M x (invSquare hq y) := by
  simp only [Matrix.mul_apply, invPermMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (invSquare hq y)]
  · simp
  · intro z _ hz
    have hne : invSquare hq y ≠ z := fun h => hz h.symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A matrix on `Q_q` invariant under simultaneous inversion commutes with `invPermMat`. -/
theorem invPermMat_comm_of_invariant (hq : Fintype.card K % 4 = 1)
    {M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ}
    (hM : ∀ x y, M (invSquare hq x) (invSquare hq y) = M x y) :
    invPermMat K hq * M = M * invPermMat K hq := by
  ext x y
  rw [invPermMat_mul_apply, mul_invPermMat_apply, ← hM x (invSquare hq y),
    invSquare_invSquare hq]

theorem sineProj_comm_of_invariant (hq : Fintype.card K % 4 = 1)
    {M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ}
    (hM : ∀ x y, M (invSquare hq x) (invSquare hq y) = M x y) :
    sineProj K hq * M = M * sineProj K hq := by
  rw [sineProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, one_mul,
    mul_one, invPermMat_comm_of_invariant hq hM]

/-- Restriction `s = Q₊ U Q₊` of the normalized projective conference operator `U = C / √q` to
the square chart `Q_q` (`paper.tex:1219-1223`). -/
def sqChartU (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ :=
  Matrix.of fun x y => Spectral.projU K (some x.val) (some y.val)

theorem sqChartU_apply (hq : Fintype.card K % 4 = 1) (x y : Quartet.squareSet K) :
    sqChartU K x y =
      (1 / Real.sqrt (Fintype.card K : ℝ)) * (quadraticChar K (x.val - y.val) : ℝ) := by
  simp only [sqChartU, Matrix.of_apply, Spectral.projU, Matrix.smul_apply, smul_eq_mul,
    Spectral.projConfR_some_some hq]

/-- Simultaneous inversion preserves the conference matrix on the square chart, by the
switching identity for `permPGL (swap 0 1)`. -/
theorem projConfR_invSquare (hq : Fintype.card K % 4 = 1) (x y : Quartet.squareSet K) :
    Spectral.projConfR K (some (invSquare hq x).val) (some (invSquare hq y).val) =
      Spectral.projConfR K (some x.val) (some y.val) := by
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective
    (Quartet.permPGL (K := K) (Equiv.swap (0 : Fin 3) 1))
  have hd : (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det : ℝ) = 1 :=
    (Quartet.permPGL_switch_const hq _ G hG).1
  have hspec : ∀ z : Quartet.squareSet K,
      Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) (some z.val) =
        some (invSquare hq z).val := fun z => by
    rw [hG]
    exact Classical.choose_spec (permPGL_swap01_maps_squareSet hq z)
  have hnone : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) none = some 0 := by
    rw [hG]
    have h := Quartet.pgl2Act_permPGL (K := K) (Equiv.swap (0 : Fin 3) 1) 0
    rw [show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide] at h
    simpa [Quartet.refMark] using h
  have hsq : (quadraticChar K (Spectral.switchScale G none : K) : ℝ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one (Spectral.switchScale G none).ne_zero
  have hscale : ∀ z : Quartet.squareSet K,
      (quadraticChar K (Spectral.switchScale G (some z.val) : K) : ℝ) =
        (quadraticChar K (Spectral.switchScale G none : K) : ℝ) := fun z => by
    have hsw := Spectral.projConfR_switching hq G none (some z.val)
    rw [hnone, hspec z, Spectral.projConfR_some_some hq, Spectral.projConfR_none_some hq,
      Paley.Basic.quadraticChar_sub_comm hq, sub_zero, quadraticChar_squareSet, hd, one_mul,
      mul_one] at hsw
    push_cast at hsw
    linear_combination
      (-(quadraticChar K (Spectral.switchScale G none : K) : ℝ)) * hsw +
      (-(quadraticChar K (Spectral.switchScale G (some z.val) : K) : ℝ)) * hsq
  have hsw := Spectral.projConfR_switching hq G (some x.val) (some y.val)
  rw [hspec x, hspec y, hd, one_mul, hscale x, hscale y, ← sq, hsq, one_mul] at hsw
  exact hsw

theorem sqChartU_invSquare (hq : Fintype.card K % 4 = 1) (x y : Quartet.squareSet K) :
    sqChartU K (invSquare hq x) (invSquare hq y) = sqChartU K x y := by
  simp only [sqChartU, Matrix.of_apply, Spectral.projU, Matrix.smul_apply, smul_eq_mul,
    projConfR_invSquare hq]

/-- The square-chart conference operator commutes with the sine projection. -/
theorem sineProj_mul_sqChartU (hq : Fintype.card K % 4 = 1) :
    sineProj K hq * sqChartU K = sqChartU K * sineProj K hq :=
  sineProj_comm_of_invariant hq (sqChartU_invSquare hq)

/-- The concrete base generator `s ∈ e_q M_{Q_q}(ℝ) e_q`: the square-chart conference operator
on the sine space. -/
def sineCornerS (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) : SineCorner K hq :=
  ⟨sineProj K hq * sqChartU K,
    by rw [← Matrix.mul_assoc, sineProj_mul_self hq],
    by rw [Matrix.mul_assoc, ← sineProj_mul_sqChartU hq, ← Matrix.mul_assoc,
      sineProj_mul_self hq]⟩

theorem sineCornerS_val (hq : Fintype.card K % 4 = 1) :
    (sineCornerS K hq).val = sineProj K hq * sqChartU K := rfl

end SquareChart

/-! ## Section 2: Exact `T₂(s)` identity on the square chart -/

section ChebyshevTwo

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- All-ones matrix on the square chart `Q_q`. -/
def sqOnes (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ :=
  Matrix.of fun _ _ => 1

omit [Fintype K] [DecidableEq K] in
theorem abs_quadraticChar_le_one [Fintype K] [DecidableEq K] (a : K) :
    |(quadraticChar K a : ℝ)| ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · rcases quadraticChar_dichotomy ha with h | h <;> simp [h]

/-- The cubic character sum `S(a, b) = ∑_z χ(z) χ(a - z) χ(z - b)`. -/
def sqCubicSum (a b : K) : ℝ :=
  ∑ z : K, (quadraticChar K z : ℝ) * (quadraticChar K (a - z) : ℝ) *
    (quadraticChar K (z - b) : ℝ)

theorem quartetV_none_zero_eq (hq : Fintype.card K % 4 = 1) (a b : K) :
    Quartet.quartetV K none (some 0) (some a) (some b) =
      (1 / Real.sqrt (Fintype.card K : ℝ)) * sqCubicSum a b := by
  rw [Quartet.quartetV, Fintype.sum_option]
  simp only [Spectral.projConfR_diag hq, zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Spectral.projConfR_none_some hq, Spectral.projConfR_some_some hq,
    Spectral.projConfR_some_some hq, Spectral.projConfR_some_some hq,
    Paley.Basic.quadraticChar_sub_comm hq 0 z, sub_zero,
    Paley.Basic.quadraticChar_sub_comm hq b z]
  ring

/-- Diagonal value `S(a, a) = -1` of the cubic sum at a nonzero square. -/
theorem sqCubicSum_self (hq : Fintype.card K % 4 = 1) (a : Quartet.squareSet K) :
    sqCubicSum a.val a.val = -1 := by
  have h2 : ringChar K ≠ 2 := Paley.Basic.ringChar_ne_two_of_card_mod_four hq
  have hterm : ∀ z : K, (quadraticChar K z : ℝ) * (quadraticChar K (a.val - z) : ℝ) *
      (quadraticChar K (z - a.val) : ℝ) =
        (quadraticChar K z : ℝ) - if z = a.val then (quadraticChar K z : ℝ) else 0 := by
    intro z
    by_cases hz : z = a.val
    · subst hz
      simp
    · have hne : a.val - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
      have hsq : (quadraticChar K (a.val - z) : ℝ) ^ 2 = 1 := by
        exact_mod_cast quadraticChar_sq_one hne
      rw [Paley.Basic.quadraticChar_sub_comm hq z a.val,
        ite_eq_right_iff.mpr (fun h => absurd h hz), sub_zero, mul_assoc, ← sq, hsq, mul_one]
  have hsum : ∑ z : K, (quadraticChar K z : ℝ) = 0 := by
    exact_mod_cast quadraticChar_sum_zero h2
  rw [sqCubicSum, Finset.sum_congr rfl fun z _ => hterm z, Finset.sum_sub_distrib, hsum,
    Finset.sum_ite_eq' Finset.univ a.val,
    ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ _) h), quadraticChar_squareSet]
  norm_num

/-- Entry formula `(s²)(a, b) = δ_{ab} / 2 - 1 / q + S(a, b) / (2 q)` on the square chart,
obtained from `U² = 1` on `ℙ¹(K)` and the indicator `1_Q = (1 + χ) / 2 - δ₀ / 2`. -/
theorem sqChartU_mul_self_apply (hq : Fintype.card K % 4 = 1) (a b : Quartet.squareSet K) :
    (sqChartU K * sqChartU K) a b =
      (if a = b then (1 / 2 : ℝ) else 0) - 1 / (Fintype.card K : ℝ) +
        sqCubicSum a.val b.val / (2 * (Fintype.card K : ℝ)) := by
  have hq0 : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinvq : 1 / (Fintype.card K : ℝ) =
      (1 / Real.sqrt (Fintype.card K : ℝ)) * (1 / Real.sqrt (Fintype.card K : ℝ)) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hq0.le]
  let G : K → ℝ := fun z =>
    Spectral.projU K (some a.val) (some z) * Spectral.projU K (some z) (some b.val)
  have hG : ∀ z : K, G z = (1 / (Fintype.card K : ℝ)) *
      ((quadraticChar K (a.val - z) : ℝ) * (quadraticChar K (z - b.val) : ℝ)) := fun z => by
    simp only [G, Spectral.projU, Matrix.smul_apply, smul_eq_mul,
      Spectral.projConfR_some_some hq]
    rw [hinvq]
    ring
  -- Full-chart sum from `U² = 1`.
  have hfull : ∑ z : K, G z = (if a = b then 1 else 0) - 1 / (Fintype.card K : ℝ) := by
    have h := congrFun (congrFun (Spectral.projU_mul_self hq) (some a.val)) (some b.val)
    simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_option] at h
    have hnone : Spectral.projU K (some a.val) none * Spectral.projU K none (some b.val) =
        1 / (Fintype.card K : ℝ) := by
      simp only [Spectral.projU, Matrix.smul_apply, smul_eq_mul,
        Spectral.projConfR_some_none hq, Spectral.projConfR_none_some hq]
      rw [hinvq]
      ring
    have hab : (some a.val = some b.val) ↔ a = b := by
      rw [Option.some_inj, Subtype.ext_iff]
    rw [hnone] at h
    simp only [hab] at h
    change 1 / (Fintype.card K : ℝ) + ∑ z : K, G z = _ at h
    linarith
  -- Twisted sum is the cubic character sum.
  have htw : ∑ z : K, (quadraticChar K z : ℝ) * G z =
      sqCubicSum a.val b.val / (Fintype.card K : ℝ) := by
    rw [sqCubicSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hG z]
    ring
  have hG0 : G 0 = 1 / (Fintype.card K : ℝ) := by
    rw [hG 0, sub_zero, Paley.Basic.quadraticChar_sub_comm hq 0 b.val, sub_zero,
      quadraticChar_squareSet, quadraticChar_squareSet]
    push_cast
    ring
  have hind : ∀ z : K, (if quadraticChar K z = 1 then G z else 0) =
      (1 / 2) * G z + (1 / 2) * ((quadraticChar K z : ℝ) * G z) -
        if z = 0 then G z / 2 else 0 := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp only [quadraticChar_zero, Int.cast_zero]
      norm_num
      ring
    · rcases quadraticChar_dichotomy hz with h | h
      · simp only [h, hz, Int.cast_one]
        norm_num
        ring
      · simp only [h, hz, Int.cast_neg, Int.cast_one]
        norm_num
  have hsq : (sqChartU K * sqChartU K) a b = ∑ z ∈ Quartet.squareSet K, G z := by
    rw [Matrix.mul_apply, ← Finset.sum_coe_sort (Quartet.squareSet K)]
    rfl
  have hfilt : ∑ z ∈ Quartet.squareSet K, G z =
      ∑ z : K, if quadraticChar K z = 1 then G z else 0 :=
    Finset.sum_filter (fun x => quadraticChar K x = 1) G
  rw [hsq, hfilt, Finset.sum_congr rfl fun z _ => hind z,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ (0 : K),
    ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ _) h), hfull, htw, hG0]
  split_ifs <;> field_simp <;> ring

/-- Exact `T₂` identity on the square chart (`paper.tex:1262-1265`):
`2 s² - 1 = 4 B₀^{pair} - (2 / q) J - (1 / q) I`, where `B₀^{pair}` is the unsigned single-pair
kernel `unsignedPairKernel` and `J` is the all-ones matrix. -/
theorem two_sqChartU_sq_sub_one (hq : Fintype.card K % 4 = 1) :
    (2 : ℝ) • (sqChartU K * sqChartU K) - 1 =
      (4 : ℝ) • Quartet.unsignedPairKernel K - (2 / (Fintype.card K : ℝ)) • sqOnes K -
        (1 / (Fintype.card K : ℝ)) • 1 := by
  have hq0 : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinvq : 1 / (Fintype.card K : ℝ) =
      (1 / Real.sqrt (Fintype.card K : ℝ)) * (1 / Real.sqrt (Fintype.card K : ℝ)) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hq0.le]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    sqChartU_mul_self_apply hq, sqOnes, Matrix.of_apply, Quartet.unsignedPairKernel]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, sqCubicSum_self hq]
    field_simp
    ring
  · simp only [hab, ↓reduceIte]
    rw [quartetV_none_zero_eq hq]
    have hr := Real.sq_sqrt hq0.le
    have hr0 : Real.sqrt (Fintype.card K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
    set r := Real.sqrt (Fintype.card K : ℝ)
    rw [← hr]
    field_simp
    ring

/-- The sine projection kills the (inversion-even) all-ones matrix on the left. -/
theorem sineProj_mul_sqOnes (hq : Fintype.card K % 4 = 1) :
    sineProj K hq * sqOnes K = 0 := by
  ext x y
  rw [sineProj, Matrix.smul_mul, Matrix.sub_mul, one_mul, Matrix.smul_apply, Matrix.sub_apply,
    invPermMat_mul_apply]
  simp [sqOnes]

/-- The sine projection kills the all-ones matrix on the right. -/
theorem sqOnes_mul_sineProj (hq : Fintype.card K % 4 = 1) :
    sqOnes K * sineProj K hq = 0 := by
  ext x y
  rw [sineProj, Matrix.mul_smul, Matrix.mul_sub, mul_one, Matrix.smul_apply, Matrix.sub_apply,
    mul_invPermMat_apply]
  simp [sqOnes]

/-- The unsigned single-pair kernel compressed to the sine space, as an element of the sine
corner algebra. -/
def sineCornerPair (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) : SineCorner K hq :=
  ⟨sineProj K hq * Quartet.unsignedPairKernel K * sineProj K hq,
    by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sineProj_mul_self hq],
    by rw [Matrix.mul_assoc, sineProj_mul_self hq]⟩

omit [Fintype K] [DecidableEq K] in
theorem evalChebT_one' {A : Type*} [Ring A] [Algebra ℝ A] (s : A) : evalChebT s 1 = s := by
  simp [evalChebT, Polynomial.Chebyshev.T_one]

omit [Fintype K] [DecidableEq K] in
theorem evalChebT_two' {A : Type*} [Ring A] [Algebra ℝ A] (s : A) :
    evalChebT s 2 = (2 : ℝ) • (s * s) - 1 := by
  have h : ((2 : ℕ) : ℤ) = 2 := rfl
  rw [evalChebT, h, Polynomial.Chebyshev.T_two]
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, map_one, map_ofNat]
  rw [sq, Algebra.smul_def, map_ofNat]

theorem sineCornerS_mul_self_val (hq : Fintype.card K % 4 = 1) :
    (sineCornerS K hq * sineCornerS K hq).val = sineProj K hq * (sqChartU K * sqChartU K) := by
  change (sineProj K hq * sqChartU K) * (sineProj K hq * sqChartU K) = _
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (sqChartU K), ← sineProj_mul_sqChartU hq,
    Matrix.mul_assoc, ← Matrix.mul_assoc (sineProj K hq), sineProj_mul_self hq]

/-- Exact sine-corner form of the `T₂` identity: `T₂(s) + (1 / q) 1 = 4 e B₀^{pair} e`. -/
theorem evalChebT_two_sineCornerS (hq : Fintype.card K % 4 = 1) :
    evalChebT (sineCornerS K hq) 2 + (1 / (Fintype.card K : ℝ)) • 1 =
      (4 : ℝ) • sineCornerPair K hq := by
  set q : ℝ := (Fintype.card K : ℝ) with hqdef
  set J := sineProj K hq
  have hJ : J * J = J := sineProj_mul_self hq
  have hcomp : J * ((2 : ℝ) • (sqChartU K * sqChartU K) - 1) * J =
      (2 : ℝ) • (J * (sqChartU K * sqChartU K)) - J := by
    have hc : (sqChartU K * sqChartU K) * J = J * (sqChartU K * sqChartU K) := by
      rw [Matrix.mul_assoc, ← sineProj_mul_sqChartU hq, ← Matrix.mul_assoc,
        ← sineProj_mul_sqChartU hq, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hJ]
  have hrhs : J * ((4 : ℝ) • Quartet.unsignedPairKernel K - (2 / q) • sqOnes K -
      (1 / q) • 1) * J = (4 : ℝ) • (J * Quartet.unsignedPairKernel K * J) - (1 / q) • J := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      sineProj_mul_sqOnes hq, Matrix.zero_mul, smul_zero, sub_zero, mul_one, hJ]
  have hkey : J * ((2 : ℝ) • (sqChartU K * sqChartU K) - 1) * J =
      J * ((4 : ℝ) • Quartet.unsignedPairKernel K - (2 / q) • sqOnes K - (1 / q) • 1) * J := by
    rw [two_sqChartU_sq_sub_one hq]
  rw [hcomp, hrhs] at hkey
  apply SineCorner.ext
  rw [evalChebT_two', SineCorner.val_add, SineCorner.val_sub, SineCorner.val_smul,
    SineCorner.val_smul, SineCorner.val_one, sineCornerS_mul_self_val hq]
  change (2 : ℝ) • (J * (sqChartU K * sqChartU K)) - J + (1 / q) • J =
    (4 : ℝ) • (J * Quartet.unsignedPairKernel K * J)
  rw [hkey]
  abel

end ChebyshevTwo

/-! ## Section 3: Sign compression of `s` and `T₂(s)` -/

section SignCompression

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem permLocal_injective (hq : Fintype.card K % 4 = 1) (σ : Equiv.Perm (Fin 3)) :
    Function.Injective (Quartet.permLocal hq σ) := by
  intro x y h
  have hx := Quartet.permLocal_spec hq σ x
  have hy := Quartet.permLocal_spec hq σ y
  rw [h] at hx
  exact Subtype.ext (Option.some_injective _
    ((Spectral.pgl2Act_bijective _).1 (hx.trans hy.symm)))

private lemma rotated_unsignedPairKernel_apply (hq : Fintype.card K % 4 = 1)
    (σ : Equiv.Perm (Fin 3)) (x y : Spectral.localSet K) :
    ((Quartet.unsignedPairKernel K).submatrix inclLocalToSquare inclLocalToSquare).submatrix
        (Quartet.permLocal hq σ) (Quartet.permLocal hq σ) x y =
      if x = y then 0
      else (1 / (4 * Real.sqrt (Fintype.card K : ℝ))) *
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
  simp only [Matrix.submatrix_apply, Quartet.unsignedPairKernel, Matrix.of_apply]
  simp only [inclLocalToSquare_injective.eq_iff, (permLocal_injective hq σ).eq_iff]
  change (if x = y then 0
        else 1 / (4 * Real.sqrt (Fintype.card K : ℝ)) *
          Quartet.quartetV K none (some 0) (some (Quartet.permLocal hq σ x).val)
            (some (Quartet.permLocal hq σ y).val)) = _
  have hv' : Quartet.quartetV K none (some 0)
      (some (Quartet.permLocal hq σ x).val) (some (Quartet.permLocal hq σ y).val) =
      Quartet.quartetV K (Quartet.refMark (σ⁻¹ 0)) (Quartet.refMark (σ⁻¹ 1))
        (some x.val) (some y.val) := hv
  rw [hv']

/-- Unsigned 3-pair compression (`paper.tex:1262-1267`, "all three pair compressions agree on
the sign representation"): `P B₀ P = 3 P B₀^{pair} P` on `D_q`. -/
theorem signProj_mul_opB0_mul_signProj (hq : Fintype.card K % 4 = 1) :
    Quartet.signProj K * Quartet.opB0 K * Quartet.signProj K =
      (3 : ℝ) • (Quartet.signProj K *
        (Quartet.unsignedPairKernel K).submatrix inclLocalToSquare inclLocalToSquare *
        Quartet.signProj K) := by
  let D := (Quartet.unsignedPairKernel K).submatrix inclLocalToSquare inclLocalToSquare
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let σ₃ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have hop : Quartet.opB0 K =
      D + D.submatrix (Quartet.permLocal hq σ₂) (Quartet.permLocal hq σ₂) +
        D.submatrix (Quartet.permLocal hq σ₃) (Quartet.permLocal hq σ₃) := by
    ext x y
    have hD1 : D x y = if x = y then 0 else
        (1 / (4 * Real.sqrt (Fintype.card K : ℝ))) *
          Quartet.quartetV K none (some 0) (some x.val) (some y.val) := by
      simp only [D, Matrix.submatrix_apply, Quartet.unsignedPairKernel, Matrix.of_apply]
      simp only [inclLocalToSquare_injective.eq_iff]
      rfl
    have hD2 := rotated_unsignedPairKernel_apply hq σ₂ x y
    have hD3 := rotated_unsignedPairKernel_apply hq σ₃ x y
    simp only [Matrix.add_apply]
    rw [hD1, hD2, hD3, show σ₂⁻¹ 0 = 0 by decide, show σ₂⁻¹ 1 = 2 by decide,
      show σ₃⁻¹ 0 = 1 by decide, show σ₃⁻¹ 1 = 2 by decide]
    simp only [Quartet.opB0, Matrix.of_apply, Quartet.refMark]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      ring
  rw [hop, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    signProj_mul_submatrix_permLocal_mul_signProj hq σ₂ D,
    signProj_mul_submatrix_permLocal_mul_signProj hq σ₃ D]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Sign compression of the centered-square replacement: `P B₀ P = P (X² - 1/4) P + 3/(4q) P`. -/
theorem signProj_mul_opB0_mul_signProj_eq (hq : Fintype.card K % 4 = 1) :
    Quartet.signProj K * Quartet.opB0 K * Quartet.signProj K =
      Quartet.signProj K * (Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1) * Quartet.signProj K +
        (3 / (4 * Fintype.card K : ℝ)) • Quartet.signProj K := by
  rw [sub_eq_iff_eq_add'.mp (Paley.FreeProb.opB0_sub_centered_sq hq)]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    QuartetWordExpansion.signProj_mul_allOnes_eq_zero hq, smul_zero, add_zero,
    Quartet.signProj_mul_self hq]

/-- Sign compression of the sine-space pair element:
`P (e B₀^{pair} e) P = (1/4) P T₂ P + 1/(4q) P` in the sine corner algebra. -/
theorem sineCornerSignProj_mul_pair_mul_signProj (hq : Fintype.card K % 4 = 1) :
    sineCornerSignProj K hq * sineCornerPair K hq * sineCornerSignProj K hq =
      (1 / 4 : ℝ) • sineCornerPT2P K hq +
        (1 / (4 * Fintype.card K : ℝ)) • sineCornerSignProj K hq := by
  set D := (Quartet.unsignedPairKernel K).submatrix inclLocalToSquare inclLocalToSquare
  set Xc := Spectral.localX K ^ 2 - (1 / 4 : ℝ) • 1
  have hinner : Quartet.signProj K * D * Quartet.signProj K =
      (1 / 3 : ℝ) • (Quartet.signProj K * Xc * Quartet.signProj K) +
        (1 / (4 * Fintype.card K : ℝ)) • Quartet.signProj K := by
    have h3 := (signProj_mul_opB0_mul_signProj hq).symm.trans
      (signProj_mul_opB0_mul_signProj_eq hq)
    ext i j
    have hij := congrFun (congrFun h3 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linear_combination (1 / 3 : ℝ) * hij
  apply SineCorner.ext
  change ambientSignProj K * (sineProj K hq * Quartet.unsignedPairKernel K * sineProj K hq) *
      ambientSignProj K =
    (1 / 4 : ℝ) • ((4 / 3 : ℝ) • ambientCleanA K 0) +
      (1 / (4 * Fintype.card K : ℝ)) • ambientSignProj K
  have hlhs : ambientSignProj K * (sineProj K hq * Quartet.unsignedPairKernel K * sineProj K hq) *
      ambientSignProj K = ambientSignProj K * Quartet.unsignedPairKernel K * ambientSignProj K := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ambientSignProj_mul_sineProj hq,
      Matrix.mul_assoc, sineProj_mul_ambientSignProj hq]
  rw [hlhs, ambientSignProj, embedLocalToSquare_mul_right_mul_embedLocalToSquare, hinner,
    ambientCleanA, QuartetWordExpansion.cleanQuartetA, sub_zero, one_smul, smul_smul,
    embedLocalToSquare_add, embedLocalToSquare_smul, embedLocalToSquare_smul]
  norm_num
  rfl

/-- **Exact deterministic generator identity** (`paper.tex:1260-1267`): in the sine corner
algebra, `P T₂(s) P` equals the unscaled quartet generator `sineCornerPT2P` exactly, with no
`O(1/q)` correction. -/
theorem sineCornerSignProj_mul_T2_mul_signProj (hq : Fintype.card K % 4 = 1) :
    sineCornerSignProj K hq * evalChebT (sineCornerS K hq) 2 * sineCornerSignProj K hq =
      sineCornerPT2P K hq := by
  have hT2 := eq_sub_of_add_eq (evalChebT_two_sineCornerS hq)
  rw [hT2, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_one, sineCornerSignProj_mul_self hq, sineCornerSignProj_mul_pair_mul_signProj hq]
  module

/-- Sign compression of the base generator: `P s P` is the zero-extension of `P X P`. -/
theorem sineCornerSignProj_mul_S_mul_signProj_val (hq : Fintype.card K % 4 = 1) :
    (sineCornerSignProj K hq * sineCornerS K hq * sineCornerSignProj K hq).val =
      embedLocalToSquare (Quartet.signProj K * Spectral.localX K * Quartet.signProj K) := by
  change ambientSignProj K * (sineProj K hq * sqChartU K) * ambientSignProj K = _
  rw [← Matrix.mul_assoc (ambientSignProj K), ambientSignProj_mul_sineProj hq, ambientSignProj,
    embedLocalToSquare_mul_right_mul_embedLocalToSquare]
  rfl

/-- `P T₂(s) P` in the sine corner is the zero-extension of `(4/3) P (X² - 1/4) P`. -/
theorem sineCornerSignProj_mul_T2_mul_signProj_val (hq : Fintype.card K % 4 = 1) :
    (sineCornerSignProj K hq * evalChebT (sineCornerS K hq) 2 * sineCornerSignProj K hq).val =
      embedLocalToSquare ((4 / 3 : ℝ) • QuartetWordExpansion.cleanQuartetA K 0) := by
  rw [sineCornerSignProj_mul_T2_mul_signProj hq, embedLocalToSquare_smul]
  rfl

end SignCompression

/-! ## Section 4: Finite-field base, deterministic and Mellin marginal trace bounds -/

section TraceHelpers

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem trace_sineProj_mul (hq : Fintype.card K % 4 = 1)
    (M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) :
    (sineProj K hq * M).trace = 1 / 2 * M.trace - 1 / 2 * (invPermMat K hq * M).trace := by
  rw [sineProj, Matrix.smul_mul, Matrix.sub_mul, one_mul, Matrix.trace_smul, Matrix.trace_sub,
    smul_eq_mul]
  ring

theorem trace_sineProj_sandwich (hq : Fintype.card K % 4 = 1)
    (M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ) :
    (sineProj K hq * M * sineProj K hq).trace = (sineProj K hq * M).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, sineProj_mul_self hq]

theorem abs_trace_invPermMat_mul_le (hq : Fintype.card K % 4 = 1)
    {M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ} {B : ℝ}
    (hB : ∀ x y, |M x y| ≤ B) :
    |(invPermMat K hq * M).trace| ≤ ((Quartet.squareSet K).card : ℝ) * B := by
  rw [Matrix.trace]
  calc |∑ x, (invPermMat K hq * M).diag x|
      ≤ ∑ x, |(invPermMat K hq * M).diag x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |M (invSquare hq x) x| :=
        Finset.sum_congr rfl fun x _ => by rw [Matrix.diag_apply, invPermMat_mul_apply]
    _ ≤ ∑ _x : Quartet.squareSet K, B := Finset.sum_le_sum fun _ _ => hB _ _
    _ = ((Quartet.squareSet K).card : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

theorem trace_sqChartU (hq : Fintype.card K % 4 = 1) : (sqChartU K).trace = 0 := by
  simp [Matrix.trace, sqChartU, Spectral.projU, Spectral.projConfR_diag hq]

theorem abs_sqChartU_le (hq : Fintype.card K % 4 = 1) (x y : Quartet.squareSet K) :
    |sqChartU K x y| ≤ 1 / Real.sqrt (Fintype.card K : ℝ) := by
  rw [sqChartU_apply hq, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_quadraticChar_le_one _)

theorem trace_unsignedPairKernel : (Quartet.unsignedPairKernel K).trace = 0 := by
  simp [Matrix.trace, Quartet.unsignedPairKernel]

theorem trace_signedPairKernel : (Quartet.signedPairKernel K).trace = 0 := by
  simp [Matrix.trace, Quartet.signedPairKernel, Quartet.unsignedPairKernel]

theorem trace_localX (hq : Fintype.card K % 4 = 1) : (Spectral.localX K).trace = 0 := by
  simp [Matrix.trace, Spectral.localX, Spectral.projU, Spectral.projConfR_diag hq]

end TraceHelpers

section PrimeTraces

variable (p : ℕ) [Fact p.Prime]

/-- Prime-field base generator `s_p ∈ PrimeSineCorner p hp`. -/
def primeSineCornerS (hp : p % 4 = 1) : PrimeSineCorner p hp :=
  sineCornerS (ZMod p) (by simpa [ZMod.card] using hp)

/-- Prime-field sine-space unsigned pair element `e_p B₀^{pair} e_p`. -/
def primeSineCornerPair (hp : p % 4 = 1) : PrimeSineCorner p hp :=
  sineCornerPair (ZMod p) (by simpa [ZMod.card] using hp)

variable {p}

/-- Hasse bound on the unsigned single-pair kernel: `|B₀^{pair}(x, y)| ≤ 1 / (2 √p)`. -/
theorem abs_unsignedPairKernel_le (hp : p % 4 = 1) (x y : Quartet.squareSet (ZMod p)) :
    |Quartet.unsignedPairKernel (ZMod p) x y| ≤ 1 / (2 * Real.sqrt (p : ℝ)) := by
  simp only [Quartet.unsignedPairKernel, Matrix.of_apply]
  split_ifs with hxy
  · rw [abs_zero]
    positivity
  · have hx0 := squareSet_ne_zero x
    have hy0 := squareSet_ne_zero y
    have hxy' : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    have hV := TwoCopiesRowLimitBridge.abs_quartetV_le_two_of_distinct hp
      (i := none) (j := some 0) (k := some x.val) (l := some y.val)
      (by simp) (by simp) (by simp [hx0.symm]) (by simp) (by simp [hy0.symm]) (by simp [hxy'])
    rw [abs_mul, abs_of_nonneg (by positivity), ZMod.card]
    calc 1 / (4 * Real.sqrt (p : ℝ)) *
          |Quartet.quartetV (ZMod p) none (some 0) (some x.val) (some y.val)|
        ≤ 1 / (4 * Real.sqrt (p : ℝ)) * 2 := mul_le_mul_of_nonneg_left hV (by positivity)
      _ = 1 / (2 * Real.sqrt (p : ℝ)) := by ring

/-- Hasse bound on the signed single-pair kernel: `|B₁^{pair}(x, y)| ≤ 1 / (2 √p)`. -/
theorem abs_signedPairKernel_le (hp : p % 4 = 1) (x y : Quartet.squareSet (ZMod p)) :
    |Quartet.signedPairKernel (ZMod p) x y| ≤ 1 / (2 * Real.sqrt (p : ℝ)) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  simp only [Quartet.signedPairKernel, Matrix.of_apply, abs_mul]
  have hC : |Spectral.projConfR (ZMod p) (some x.val) (some y.val)| ≤ 1 := by
    rw [Spectral.projConfR_some_some hq]
    exact abs_quadraticChar_le_one _
  calc |Spectral.projConfR (ZMod p) (some x.val) (some y.val)| *
        |Quartet.unsignedPairKernel (ZMod p) x y|
      ≤ 1 * (1 / (2 * Real.sqrt (p : ℝ))) :=
        mul_le_mul hC (abs_unsignedPairKernel_le hp x y) (abs_nonneg _) zero_le_one
    _ = 1 / (2 * Real.sqrt (p : ℝ)) := one_mul _

/-- For `13 ≤ p`, `|Q_p| ≤ 3 |D_p|` and `|D_p| > 0`. -/
theorem card_squareSet_le_three_mul_card_localSet (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    ((Quartet.squareSet (ZMod p)).card : ℝ) ≤ 3 * ((Spectral.localSet (ZMod p)).card : ℝ) ∧
      (0 : ℝ) < ((Spectral.localSet (ZMod p)).card : ℝ) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  have hQ := two_mul_card_squareSet hq
  have hD := Spectral.four_mul_card_localSet hq
  rw [ZMod.card] at hQ hD
  refine ⟨?_, ?_⟩
  · have h : (Quartet.squareSet (ZMod p)).card ≤ 3 * (Spectral.localSet (ZMod p)).card := by
      omega
    exact_mod_cast h
  · have h : 0 < (Spectral.localSet (ZMod p)).card := by omega
    exact_mod_cast h

/-- Base marginal at degree `0`: `τ_p(T₀(s_p)) = τ(T₀) = 1` exactly. -/
theorem sineCornerTrace_chebT_zero (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    sineCornerTrace p hp (evalChebT (primeSineCornerS p hp) 0) = quartetTau (chebT 0) := by
  rw [evalChebT_zero, sineCornerTrace_one p hp hp13]
  exact quartetTau_one.symm

/-- Base marginal at degree `1`: `|τ_p(T₁(s_p)) - τ(T₁)| ≤ 3 / (2 √p)` for `13 ≤ p`. -/
theorem abs_sineCornerTrace_chebT_one_sub_le (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    |sineCornerTrace p hp (evalChebT (primeSineCornerS p hp) 1) - quartetTau (chebT 1)| ≤
      3 / (2 * Real.sqrt (p : ℝ)) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  obtain ⟨hQD, hD⟩ := card_squareSet_le_three_mul_card_localSet hp hp13
  have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out :
    p.Prime).pos)
  have hR := abs_trace_invPermMat_mul_le hq (abs_sqChartU_le hq)
  rw [ZMod.card] at hR
  rw [evalChebT_one', quartetTau_chebT_succ 0, sub_zero]
  change |(sineProj (ZMod p) hq * sqChartU (ZMod p)).trace /
    ((Spectral.localSet (ZMod p)).card : ℝ)| ≤ _
  rw [trace_sineProj_mul, trace_sqChartU hq, abs_div, abs_of_pos hD, div_le_iff₀ hD]
  set t := (invPermMat (ZMod p) hq * sqChartU (ZMod p)).trace
  have h1 : |(1 : ℝ) / 2 * 0 - 1 / 2 * t| = |t| / 2 := by
    rw [mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have h2 : ((Quartet.squareSet (ZMod p)).card : ℝ) * (1 / Real.sqrt (p : ℝ)) ≤
      3 * ((Spectral.localSet (ZMod p)).card : ℝ) * (1 / Real.sqrt (p : ℝ)) :=
    mul_le_mul_of_nonneg_right hQD (by positivity)
  rw [h1]
  calc |t| / 2 ≤ 3 * ((Spectral.localSet (ZMod p)).card : ℝ) * (1 / Real.sqrt (p : ℝ)) / 2 := by
        linarith
    _ = 3 / (2 * Real.sqrt (p : ℝ)) * ((Spectral.localSet (ZMod p)).card : ℝ) := by
        field_simp

/-- Base marginal at degree `2`: `|τ_p(T₂(s_p)) - τ(T₂)| ≤ 3 / √p + 1 / p` for `13 ≤ p`,
via the exact identity `T₂(s) + (1/q) 1 = 4 e B₀^{pair} e` and the Hasse bound. -/
theorem abs_sineCornerTrace_chebT_two_sub_le (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    |sineCornerTrace p hp (evalChebT (primeSineCornerS p hp) 2) - quartetTau (chebT 2)| ≤
      3 / Real.sqrt (p : ℝ) + 1 / (p : ℝ) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  obtain ⟨hQD, hD⟩ := card_squareSet_le_three_mul_card_localSet hp hp13
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  have hR := abs_trace_invPermMat_mul_le hq (abs_unsignedPairKernel_le hp)
  have hval : (evalChebT (sineCornerS (ZMod p) hq) 2).val =
      (4 : ℝ) • (sineProj (ZMod p) hq * Quartet.unsignedPairKernel (ZMod p) *
        sineProj (ZMod p) hq) - (1 / (Fintype.card (ZMod p) : ℝ)) • sineProj (ZMod p) hq := by
    rw [eq_sub_of_add_eq (evalChebT_two_sineCornerS hq)]
    rfl
  rw [quartetTau_chebT_succ 1, sub_zero]
  change |(evalChebT (sineCornerS (ZMod p) hq) 2).val.trace /
    ((Spectral.localSet (ZMod p)).card : ℝ)| ≤ _
  rw [hval, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, trace_sineProj hq,
    trace_sineProj_sandwich hq, trace_sineProj_mul, trace_unsignedPairKernel, ZMod.card,
    smul_eq_mul, smul_eq_mul]
  set t := (invPermMat (ZMod p) hq * Quartet.unsignedPairKernel (ZMod p)).trace
  set D := ((Spectral.localSet (ZMod p)).card : ℝ)
  have hexpr : (4 * (1 / 2 * 0 - 1 / 2 * t) - 1 / (p : ℝ) * D) / D = -(2 * t / D) - 1 / p := by
    field_simp
    ring
  rw [hexpr]
  have hQ2 : ((Quartet.squareSet (ZMod p)).card : ℝ) * (1 / (2 * Real.sqrt (p : ℝ))) ≤
      3 * D * (1 / (2 * Real.sqrt (p : ℝ))) :=
    mul_le_mul_of_nonneg_right hQD (by positivity)
  have ht : |2 * t / D| ≤ 3 / Real.sqrt (p : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos hD, abs_two, div_le_iff₀ hD]
    calc 2 * |t| ≤ 2 * (3 * D * (1 / (2 * Real.sqrt (p : ℝ)))) := by linarith
      _ = 3 / Real.sqrt (p : ℝ) * D := by field_simp
  calc |-(2 * t / D) - 1 / (p : ℝ)| ≤ |2 * t / D| + |1 / (p : ℝ)| := by
        rw [sub_eq_add_neg, ← neg_add, abs_neg]
        exact abs_add_le _ _
    _ ≤ 3 / Real.sqrt (p : ℝ) + 1 / (p : ℝ) := by
        rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (p : ℝ))]
        linarith

/-- Model values of the deterministic marginals: `τ(E(P T_n(s) P)) = 1/6` for `n = 0` and `0`
for `n ≥ 1` on `quartetSymModel` (from `quartetSymE_P_chebT_P`). -/
theorem quartetTau_quartetSymE_P_chebT_P (n : ℕ) :
    quartetTau (quartetSymModel.E (quartetSymModel.projection *
        baseEmbed quartetSymModel (chebT n) * quartetSymModel.projection)) =
      if n = 0 then (1 / 6 : ℝ) else 0 := by
  rw [quartetSymE_P_chebT_P, map_smul]
  cases n with
  | zero =>
    rw [smul_eq_mul]
    change _ * quartetTau 1 = _
    rw [quartetTau_one]
    norm_num
  | succ n =>
    rw [quartetTau_chebT_succ, smul_zero,
      ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero n))]

/-- Single-`P` deterministic marginal: `|τ_p(P) - 1/6| ≤ 5 / (3 |D_p|)`, exactly the relative
dimension of the sign projection. -/
theorem abs_sineCornerTrace_signProj_sub_le (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    |sineCornerTrace p hp (primeSineCornerSignProj p hp) - 1 / 6| ≤
      5 / (3 * ((Spectral.localSet (ZMod p)).card : ℝ)) := by
  obtain ⟨_, hD⟩ := card_squareSet_le_three_mul_card_localSet hp hp13
  change |(embedLocalToSquare (Quartet.signProj (ZMod p))).trace /
    ((Spectral.localSet (ZMod p)).card : ℝ) - 1 / 6| ≤ _
  rw [embedLocalToSquare_trace]
  exact QuartetFreeMoments.abs_signProj_trace_div_sub_one_sixth (by exact_mod_cast hD)

/-- Deterministic marginal `P T₀(s) P = P`: matches `τ(E(P T₀ P)) = 1/6` up to
`5 / (3 |D_p|)`. -/
theorem abs_sineCornerTrace_P_chebT_zero_P_sub_le (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    |sineCornerTrace p hp (primeSineCornerSignProj p hp * evalChebT (primeSineCornerS p hp) 0 *
        primeSineCornerSignProj p hp) -
      quartetTau (quartetSymModel.E (quartetSymModel.projection *
        baseEmbed quartetSymModel (chebT 0) * quartetSymModel.projection))| ≤
      5 / (3 * ((Spectral.localSet (ZMod p)).card : ℝ)) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  rw [quartetTau_quartetSymE_P_chebT_P, ite_eq_left_iff.mpr (fun h => absurd rfl h),
    evalChebT_zero, mul_one,
    primeSineCornerSignProj, sineCornerSignProj_mul_self hq]
  exact abs_sineCornerTrace_signProj_sub_le hp hp13

/-- Deterministic marginal `P T₁(s) P`: matches `τ(E(P T₁ P)) = 0` up to `5 / (6 √p)`. -/
theorem abs_sineCornerTrace_P_chebT_one_P_sub_le (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    |sineCornerTrace p hp (primeSineCornerSignProj p hp * evalChebT (primeSineCornerS p hp) 1 *
        primeSineCornerSignProj p hp) -
      quartetTau (quartetSymModel.E (quartetSymModel.projection *
        baseEmbed quartetSymModel (chebT 1) * quartetSymModel.projection))| ≤
      5 / (6 * Real.sqrt (p : ℝ)) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  obtain ⟨_, hD⟩ := card_squareSet_le_three_mul_card_localSet hp hp13
  rw [quartetTau_quartetSymE_P_chebT_P, ite_eq_right_iff.mpr (fun h => absurd h one_ne_zero),
    sub_zero, evalChebT_one']
  change |(sineCornerSignProj (ZMod p) hq * sineCornerS (ZMod p) hq *
    sineCornerSignProj (ZMod p) hq).val.trace / ((Spectral.localSet (ZMod p)).card : ℝ)| ≤ _
  rw [sineCornerSignProj_mul_S_mul_signProj_val hq, embedLocalToSquare_trace,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, Quartet.signProj_mul_self hq]
  have hentry : ∀ x y : Spectral.localSet (ZMod p),
      |Spectral.localX (ZMod p) x y| ≤ 1 / Real.sqrt (p : ℝ) := fun x y => by
    have h := abs_sqChartU_le hq (inclLocalToSquare x) (inclLocalToSquare y)
    rw [ZMod.card] at h
    exact h
  have herr := Paley.FreeProb.signProj_trace_error (Spectral.localX (ZMod p))
    (ε := 1 / Real.sqrt (p : ℝ)) fun π _ => by
      have h := QuartetUnconditionalMellin.abs_trace_permMat_mul_le_of_entry_le hq π hentry
      rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
      linarith
  rw [trace_localX hq, zero_div, mul_zero, sub_zero] at herr
  calc _ ≤ 5 / 6 * (1 / Real.sqrt (p : ℝ)) := herr
    _ = 5 / (6 * Real.sqrt (p : ℝ)) := by field_simp

/-- Deterministic marginal `P T₂(s) P = PT2P`: matches `τ(E(P T₂ P)) = 0` up to `14 / (3 √p)`. -/
theorem abs_sineCornerTrace_P_chebT_two_P_sub_le (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    |sineCornerTrace p hp (primeSineCornerSignProj p hp * evalChebT (primeSineCornerS p hp) 2 *
        primeSineCornerSignProj p hp) -
      quartetTau (quartetSymModel.E (quartetSymModel.projection *
        baseEmbed quartetSymModel (chebT 2) * quartetSymModel.projection))| ≤
      14 / (3 * Real.sqrt (p : ℝ)) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  rw [quartetTau_quartetSymE_P_chebT_P, ite_eq_right_iff.mpr (fun h => absurd h two_ne_zero),
    sub_zero]
  change |(sineCornerSignProj (ZMod p) hq * evalChebT (sineCornerS (ZMod p) hq) 2 *
    sineCornerSignProj (ZMod p) hq).val.trace / ((Spectral.localSet (ZMod p)).card : ℝ)| ≤ _
  rw [sineCornerSignProj_mul_T2_mul_signProj_val hq, embedLocalToSquare_trace,
    Matrix.trace_smul, smul_eq_mul, mul_div_assoc, abs_mul]
  have hb := QuartetUnconditionalMellin.cleanQuartetA_trace_bound 0 p hp
  rw [sub_zero, abs_one, mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at hb
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  calc 4 / 3 * |(QuartetWordExpansion.cleanQuartetA (ZMod p) 0).trace /
        ((Spectral.localSet (ZMod p)).card : ℝ)|
      ≤ 4 / 3 * (21 / Real.sqrt (p : ℝ) / 6) := by
        gcongr
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
        linarith
    _ = 14 / (3 * Real.sqrt (p : ℝ)) := by field_simp; ring

/-- Mellin marginal `Φ_{1,0} = h / 2` on the sine space: `|τ_p(Φ_{1,0})| ≤ 3 / (2 √p)`, matching
the semicircular marginal `E[Φ_{1,0}] = 0` (`lem:marginal` at `(m, n, j) = (1, 0, 0)`),
unconditionally via the Hasse bound. -/
theorem abs_sineCornerTrace_phi10_le (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    |sineCornerTrace p hp (primeSineCornerPhi10 p hp)| ≤ 3 / (2 * Real.sqrt (p : ℝ)) := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  obtain ⟨hQD, hD⟩ := card_squareSet_le_three_mul_card_localSet hp hp13
  have hR := abs_trace_invPermMat_mul_le hq (abs_signedPairKernel_le hp)
  change |((2 : ℝ) • (sineProj (ZMod p) hq * Quartet.signedPairKernel (ZMod p) *
    sineProj (ZMod p) hq)).trace / ((Spectral.localSet (ZMod p)).card : ℝ)| ≤ _
  rw [Matrix.trace_smul, trace_sineProj_sandwich hq, trace_sineProj_mul,
    trace_signedPairKernel, smul_eq_mul, abs_div, abs_of_pos hD, div_le_iff₀ hD]
  set t := (invPermMat (ZMod p) hq * Quartet.signedPairKernel (ZMod p)).trace
  have h1 : |(2 : ℝ) * (1 / 2 * 0 - 1 / 2 * t)| = |t| := by
    rw [mul_zero, zero_sub, mul_neg, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      one_mul, abs_neg]
  have hQ2 : ((Quartet.squareSet (ZMod p)).card : ℝ) * (1 / (2 * Real.sqrt (p : ℝ))) ≤
      3 * ((Spectral.localSet (ZMod p)).card : ℝ) * (1 / (2 * Real.sqrt (p : ℝ))) :=
    mul_le_mul_of_nonneg_right hQD (by positivity)
  rw [h1]
  calc |t| ≤ 3 * ((Spectral.localSet (ZMod p)).card : ℝ) * (1 / (2 * Real.sqrt (p : ℝ))) := by
        linarith
    _ = 3 / (2 * Real.sqrt (p : ℝ)) * ((Spectral.localSet (ZMod p)).card : ℝ) := by
        field_simp

end PrimeTraces

/-! ## Section 5: Arbitrary-length deterministic word rule on `quartetSymModel` -/

section GeneralWordRule

/-- Every deterministic tail `P T_{j₁}(s) P ⋯ P T_{j_k}(s)` in `quartetSymModel` factors as the
multi-`P` chain `P T_{j₁} P ⋯ T_{j_{k-1}} P` times the last base factor `T_{j_k}(s)`. -/
theorem evalDetTail_append_singleton_quartetSym (mid : List ℕ) (last : ℕ) :
    evalDetTail (baseEmbed quartetSymModel baseCoord) quartetSymModel.projection
        (mid ++ [last]) =
      quartetSymChain (mid.map chebT) * baseEmbed quartetSymModel (chebT last) := by
  induction mid with
  | nil =>
    simp only [List.nil_append, evalDetTail, evalChebT_baseEmbed_quartetSym, mul_one,
      List.map_nil, quartetSymChain]
  | cons j rest ih =>
    simp only [List.cons_append, evalDetTail, ih, List.map_cons, quartetSymChain,
      evalChebT_baseEmbed_quartetSym, mul_assoc]

/-- **Arbitrary-length deterministic word rule** (`paper.tex:1229-1241`) on the true
`s`-dependent model `quartetSymModel`: for every word
`T_{j₀}(s) P T_{j₁}(s) P ⋯ P T_{j_k}(s)` with `k ≥ 1`,
`E(w) = T_{j₀} ⋅ ((1/6) spineExpect(∏ᵢ pairAvg(T_{jᵢ}))) ⋅ T_{j_k}`, the product running over the
interior indices `j₁, …, j_{k-1}`. This replaces the `s = 1` placeholder `constSixthInnerExp`. -/
theorem quartetSymE_evalDetWord (j₀ : ℕ) (mid : List ℕ) (last : ℕ) :
    quartetSymModel.E
        (evalDetWord (baseEmbed quartetSymModel baseCoord) quartetSymModel.projection
          (j₀, mid ++ [last])) =
      chebT j₀ * ((1 / 6 : ℝ) • spineExpect
        ⟨quartetPairAvgProd (mid.map chebT), quartetPairAvgProd_mem _⟩) * chebT last := by
  have hew : evalDetWord (baseEmbed quartetSymModel baseCoord) quartetSymModel.projection
        (j₀, mid ++ [last]) =
      baseEmbed quartetSymModel (chebT j₀) * quartetSymChain (mid.map chebT) *
        baseEmbed quartetSymModel (chebT last) := by
    simp only [evalDetWord, evalDetTail_append_singleton_quartetSym,
      evalChebT_baseEmbed_quartetSym, mul_assoc]
  rw [hew]
  have hbi := quartetSymModel.bimodule (chebT j₀) (quartetSymChain (mid.map chebT))
    (chebT last)
  change quartetSymModel.E (baseEmbed quartetSymModel (chebT j₀) * _ *
      baseEmbed quartetSymModel (chebT last)) = _ at hbi
  rw [hbi, quartetSym_multi_P_lift]

/-- Words with no `P` are base elements: `E(T_{j₀}(s)) = T_{j₀}`. -/
theorem quartetSymE_evalDetWord_nil (j₀ : ℕ) :
    quartetSymModel.E
        (evalDetWord (baseEmbed quartetSymModel baseCoord) quartetSymModel.projection
          (j₀, [])) = chebT j₀ := by
  have hew : evalDetWord (baseEmbed quartetSymModel baseCoord) quartetSymModel.projection
        (j₀, []) = baseEmbed quartetSymModel (chebT j₀) := by
    simp only [evalDetWord, evalDetTail, evalChebT_baseEmbed_quartetSym, mul_one]
  rw [hew]
  exact quartetSymModel.E_mulBase (chebT j₀)

end GeneralWordRule

end Paley.FreeProb.Row5FiniteFieldChart
