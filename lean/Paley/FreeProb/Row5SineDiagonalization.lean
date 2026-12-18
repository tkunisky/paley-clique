/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row5SineSpaceModel
public import Paley.Arithmetic.MellinMixedMiddle
public import Paley.Mellin.PureMellinLaw
import all Paley.Spectral.ProjectiveChart
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-!
# Character diagonalization of the Row 5 sine space and the true deterministic rule

for the Row 5 amalgamated model (the manuscript lines 1208–1325).

* Sections `Characters`–`CharKernel`: orthogonality of complex multiplicative characters,
 character sums over the squares `Q_q` (`sum_squareSet_mulChar`, `sum_squareSet_mulChar_sq`),
 the inversion `invSquare x = x⁻¹` (`invSquare_val`), and the convolution kernels
 `charKernel F = (q - 1)⁻¹ ∑_η F(η) η(x / y)` on `Q_q`: realness, commutation with the sine
 projection, the product law `charKernel_mul`, `charKernel_one`, and the sine-space trace
 `trace_sineProj_mul_charKernel`: `tr(e_q C_F) = (1/4) ∑_{η⁴ ≠ 1} F(η)`.
* Section `MellinMultipliers`: `h₀(η⁻¹) = h₀(η) = conj h₀(η)`, so `h₀` is real
 (`mellinSignedSum_ofReal_re`); the real multipliers `mellinH0`, `mellinH1`, and
 `phiMult hq a b = Φ_{a,b}(h₀, h₁)`, invariant under `η ↦ η⁻¹` and the lift swap `η ↦ η χ`.
* Section `SineCornerMellin`: the diagonalization `charKernelC_mulVec_charVec` (each `η|_{Q_q}` is
 an eigenvector with eigenvalue `(F(η) + F(η χ)) / 2`), the sine-corner elements
 `sineCornerMellin`, `sineCornerMellinPhi`, the product rule `sineCornerMellinPhi_mul` over
 `symChebMulTerms`, commutativity, `Φ_{0,0} = 1`, and the two lifts `sineCornerH0`,
 `sineCornerH1`. Since `η` and `η χ` restrict to the same character of `Q_q`, the two lifts
 coincide on the sine space (`sineCornerH0_eq_sineCornerH1`, both `= 2 Φ_{1,0}`): only multipliers
 symmetric in the lifts are visible there, as `paper.tex:1314` requires.
* Section `PairKernel`: the signed pair kernel is exactly the Mellin operator of `2 Φ_{1,0}`
 (`charKernel_phiMult_one_zero`), so `sineCornerMellinPhi_one_zero` identifies the
 character-diagonal `Φ_{1,0}` with `sineCornerPhi10` of `Row5SineSpaceModel`.
* Sections `PrimeSineCornerPhi`–`MarginalBounds`: for primes `p ≡ 1 (mod 4)`,
 `sineCornerPhi p hp a b` with the product rules `sineCornerPhi_mul` and
 `sineCornerPhi_mul_melWordMul`, the exact trace-marginal identity
 `sineCornerTrace_sineCornerPhi`, the bound
 `|τ_p(Φ_{a,b})| ≤ C (1 + a (a + 2) + b (b + 2)) / √p` for all `(a, b) ≠ (0, 0)` from
 `Mellin.MellinMarginalStmt` (`abs_sineCornerTrace_sineCornerPhi_le_of_marginal`), and the same
 bound with `C = 24` unconditionally for `a + b ≤ 2`
 (`abs_sineCornerTrace_sineCornerPhi_le_low`).
* Sections `TreeSpine`–`TrueDetRule`: the exact Chebyshev-`T` expansion `detInnerExp` of
 `(1/6) spineExpect (∏ pairAvg (T_{j_i}))` on the tree, with
 `quartetSymE_multi_P_eq_evalChebT`, the degree bound `detInnerExp_deg` (`d ≤ l.sum`), the
 contraction `detInnerExp_l1_le_sixth`, the true system `row5TrueSymbolicSystem`, and its
 soundness on every deterministic word (`quartetSymE_evalDetWord_eq_detExpOfInner`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row5SineDiagonalization

open Paley.FreeProb.Row5SineSpaceModel Paley.FreeProb.AmalgamatedCentering
open scoped Matrix

/-- The finite type of complex multiplicative characters, as in `Mellin.MellinMarginalStmt`. -/
abbrev mulCharFintype (K : Type) [Field K] [Fintype K] : Fintype (MulChar K ℂ) :=
  Fintype.ofFinite _

/-- Classical decidable equality on characters, as in `Mellin.MellinMarginalStmt`. -/
abbrev mulCharDecEq (K : Type) [Field K] : DecidableEq (MulChar K ℂ) :=
  Classical.decEq _

attribute [local instance] mulCharFintype mulCharDecEq

section Characters

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The complex quadratic character `χ`. -/
abbrev chiC (K : Type) [Field K] [Fintype K] [DecidableEq K] : MulChar K ℂ :=
  (quadraticChar K).ringHomComp (Int.castRingHom ℂ)

theorem chiC_apply (a : K) : chiC K a = (quadraticChar K a : ℂ) := by
  simp [chiC, MulChar.ringHomComp_apply]

theorem chiC_mul_self : chiC K * chiC K = 1 := by
  ext a
  simp only [MulChar.mul_apply, MulChar.one_apply a.isUnit, chiC_apply]
  have hsq : quadraticChar K (a : K) ^ 2 = 1 := quadraticChar_sq_one a.ne_zero
  have hC : ((quadraticChar K (a : K) ^ 2 : ℤ) : ℂ) = 1 := by rw [hsq]; norm_num
  push_cast at hC
  rw [← sq]
  exact hC

theorem chiC_inv : (chiC K)⁻¹ = chiC K :=
  inv_eq_of_mul_eq_one_right chiC_mul_self

theorem mul_chiC_mul_chiC (η : MulChar K ℂ) : η * chiC K * chiC K = η := by
  rw [mul_assoc, chiC_mul_self, mul_one]

omit [DecidableEq K] in
theorem card_mulChar : Fintype.card (MulChar K ℂ) = Fintype.card K - 1 := by
  classical
  rw [← Fintype.card_units, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity K ℂ

/-- Orthogonality of characters in the character variable. -/
theorem sum_mulChar_apply (u : K) :
    ∑ η : MulChar K ℂ, η u = if u = 1 then ((Fintype.card K : ℂ) - 1) else 0 := by
  split_ifs with hu
  · subst hu
    simp only [map_one, Finset.sum_const, Finset.card_univ, card_mulChar, nsmul_eq_mul, mul_one]
    have h1 : 1 ≤ Fintype.card K := Fintype.card_pos
    push_cast [h1]
    ring
  · obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity K ℂ hu
    apply (mul_eq_zero.mp (show (χ u - 1) * ∑ η : MulChar K ℂ, η u = 0 from by
      rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun _ => rfl)).resolve_left
    exact sub_ne_zero.mpr hχ

omit [DecidableEq K] in
/-- Orthogonality of characters in the field variable. -/
theorem sum_apply_mulChar (l : MulChar K ℂ) :
    ∑ x : K, l x = if l = 1 then ((Fintype.card K : ℂ) - 1) else 0 := by
  classical
  split_ifs with hl
  · subst hl
    rw [MulChar.sum_one_eq_card_units, Fintype.card_units]
    have h1 : 1 ≤ Fintype.card K := Fintype.card_pos
    push_cast [h1]
    ring
  · exact MulChar.sum_eq_zero_of_ne_one hl

theorem squareSet_ne_zero (x : Quartet.squareSet K) : x.val ≠ 0 := by
  intro h
  have hx : quadraticChar K x.val = 1 := (Finset.mem_filter.mp x.property).2
  rw [h, quadraticChar_zero] at hx
  exact zero_ne_one hx

theorem quadraticChar_squareSet (x : Quartet.squareSet K) : quadraticChar K x.val = 1 :=
  (Finset.mem_filter.mp x.property).2

theorem chiC_squareSet (x : Quartet.squareSet K) : chiC K x.val = 1 := by
  rw [chiC_apply, quadraticChar_squareSet]; norm_num

/-- Sum of a character over the squares, in terms of the indicator `(1 + χ) / 2`. -/
theorem sum_squareSet_mulChar (l : MulChar K ℂ) :
    ∑ x : Quartet.squareSet K, l x.val =
      ((Fintype.card K : ℂ) - 1) / 2 *
        ((if l = 1 then 1 else 0) + (if l * chiC K = 1 then 1 else 0)) := by
  have h1 : ∑ x : Quartet.squareSet K, l x.val =
      ∑ x : K, if quadraticChar K x = 1 then l x else 0 := by
    rw [Finset.sum_coe_sort (Quartet.squareSet K) (fun x => l x), Quartet.squareSet,
      Finset.sum_filter]
  have h2 : ∀ x : K, (if quadraticChar K x = 1 then l x else 0) =
      (1 / 2 : ℂ) * l x + (1 / 2 : ℂ) * (l * chiC K) x := by
    intro x
    rw [MulChar.mul_apply, chiC_apply]
    by_cases hx : x = 0
    · subst hx
      simp [MulChar.map_nonunit l not_isUnit_zero]
    · rcases quadraticChar_dichotomy hx with h | h
      · simp only [h, ↓reduceIte, Int.cast_one]; ring
      · simp only [h, Int.cast_neg, Int.cast_one]; norm_num
  rw [h1, Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_apply_mulChar, sum_apply_mulChar]
  split_ifs <;> ring

/-- Sum of a character over the squares through the two-to-one squaring map. -/
theorem sum_squareSet_mulChar_sq (hq : Fintype.card K % 4 = 1) (l : MulChar K ℂ) :
    ∑ x : Quartet.squareSet K, l x.val =
      ((Fintype.card K : ℂ) - 1) / 2 * (if l ^ 2 = 1 then 1 else 0) := by
  have h2 : ringChar K ≠ 2 := Paley.Basic.ringChar_ne_two_of_card_mod_four hq
  have hsq : ∑ y : K, l (y ^ 2) = ∑ x : K, ((quadraticChar K x : ℂ) + 1) * l x := by
    have hfib : ∀ x : K, ((quadraticChar K x : ℂ) + 1) * l x =
        ∑ y : K, if y ^ 2 = x then l x else 0 := by
      intro x
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hc := quadraticChar_card_sqrts h2 x
      rw [Set.toFinset_ofPred] at hc
      exact_mod_cast hc.symm
    rw [Finset.sum_congr rfl fun x _ => hfib x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have hpow : ∀ y : K, l (y ^ 2) = (l ^ 2) y := fun y => by
    rw [sq, sq, MulChar.mul_apply, map_mul]
  have hsum := sum_squareSet_mulChar l
  have hsum2 : ∑ x : K, ((quadraticChar K x : ℂ) + 1) * l x =
      2 * ∑ x : Quartet.squareSet K, l x.val := by
    have h1 : ∑ x : Quartet.squareSet K, l x.val =
        ∑ x : K, if quadraticChar K x = 1 then l x else 0 := by
      rw [Finset.sum_coe_sort (Quartet.squareSet K) (fun x => l x), Quartet.squareSet,
        Finset.sum_filter]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · subst hx
      simp [MulChar.map_nonunit l not_isUnit_zero]
    · rcases quadraticChar_dichotomy hx with h | h
      · simp only [h, ↓reduceIte, Int.cast_one]; ring
      · simp only [h, Int.cast_neg, Int.cast_one]; norm_num
  have hfinal : 2 * ∑ x : Quartet.squareSet K, l x.val =
      ((Fintype.card K : ℂ) - 1) * (if l ^ 2 = 1 then 1 else 0) := by
    rw [← hsum2, ← hsq, Finset.sum_congr rfl fun y _ => hpow y, sum_apply_mulChar]
    split_ifs <;> ring
  linear_combination hfinal / 2

end Characters

/-! ## Inversion on the squares -/

section Inversion

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
/-- The `PGL₂(K)` element `permPGL (swap 0 1)`, which swaps `∞` and `0` and fixes `1`, acts on the
affine chart as `x ↦ x⁻¹`. -/
theorem pgl2Act_swap01_some (x : K) (hx : x ≠ 0) :
    Spectral.pgl2Act (Quartet.permPGL (K := K) (Equiv.swap (0 : Fin 3) 1)) (some x) =
      some x⁻¹ := by
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective
    (Quartet.permPGL (K := K) (Equiv.swap (0 : Fin 3) 1))
  have hn : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) none = some 0 := by
    rw [hG]
    have h := Quartet.pgl2Act_permPGL (K := K) (Equiv.swap (0 : Fin 3) 1) 0
    rw [show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide] at h
    simpa [Quartet.refMark] using h
  have hz : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) (some 0) = none := by
    rw [hG]
    have h := Quartet.pgl2Act_permPGL (K := K) (Equiv.swap (0 : Fin 3) 1) 1
    rw [show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide] at h
    simpa [Quartet.refMark] using h
  have ho : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) (some 1) = some 1 := by
    rw [hG]
    have h := Quartet.pgl2Act_permPGL (K := K) (Equiv.swap (0 : Fin 3) 1) 2
    rw [show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] at h
    simpa [Quartet.refMark] using h
  have e0 := Spectral.switchScale_spec G none
  have e1 := Spectral.switchScale_spec G (some 0)
  have e2 := Spectral.switchScale_spec G (some 1)
  rw [hn] at e0
  rw [hz] at e1
  rw [ho] at e2
  have e00 := congrFun e0 0
  have e01 := congrFun e0 1
  have e10 := congrFun e1 0
  have e11 := congrFun e1 1
  have e20 := congrFun e2 0
  have e21 := congrFun e2 1
  simp only [Spectral.optionRep, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, mul_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, add_zero, zero_add] at e00 e01 e10 e11 e20 e21
  have hs0 := (Spectral.switchScale G none).ne_zero
  rw [← hG]
  have e := Spectral.switchScale_spec G (some x)
  cases hgy : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) (some x) with
  | none =>
    rw [hgy] at e
    have e3 := congrFun e 1
    simp only [Spectral.optionRep, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, mul_one] at e3
    have : (Spectral.switchScale G none : K) * x = 0 := by
      linear_combination x * e01 - e3 + e11
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hs0
    · exact absurd h hx
  | some y =>
    rw [hgy] at e
    have e3 := congrFun e 0
    have e4 := congrFun e 1
    simp only [Spectral.optionRep, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one] at e3 e4
    rw [Option.some_inj]
    have hsx : (Spectral.switchScale G (some x) : K) = (Spectral.switchScale G none : K) * x := by
      linear_combination e4 - x * e01 - e11
    have hb : (G : Matrix (Fin 2) (Fin 2) K) 0 1 = (Spectral.switchScale G none : K) := by
      linear_combination -e20 + e21 + e00 - e01 - e11
    have hy : (Spectral.switchScale G none : K) * (x * y) = (Spectral.switchScale G none : K) := by
      linear_combination e3 - y * hsx - x * e00 + hb
    have hxy : x * y = 1 := by
      have := mul_left_cancel₀ hs0 (hy.trans (mul_one _).symm)
      exact this
    exact eq_inv_of_mul_eq_one_right hxy

theorem invSquare_val (hq : Fintype.card K % 4 = 1) (x : Quartet.squareSet K) :
    (invSquare hq x).val = x.val⁻¹ := by
  have h : Spectral.pgl2Act (Quartet.permPGL (K := K) (Equiv.swap (0 : Fin 3) 1)) (some x.val) =
      some (invSquare hq x).val := Classical.choose_spec (permPGL_swap01_maps_squareSet hq x)
  rw [pgl2Act_swap01_some x.val (squareSet_ne_zero x)] at h
  exact (Option.some_inj.mp h).symm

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

/-- A matrix on `Q_q` invariant under simultaneous inversion commutes with the sine projection. -/
theorem sineProj_comm_of_invariant (hq : Fintype.card K % 4 = 1)
    {M : Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ}
    (hM : ∀ x y, M (invSquare hq x) (invSquare hq y) = M x y) :
    sineProj K hq * M = M * sineProj K hq := by
  have hc : invPermMat K hq * M = M * invPermMat K hq := by
    ext x y
    rw [invPermMat_mul_apply, mul_invPermMat_apply, ← hM x (invSquare hq y),
      invSquare_invSquare hq]
  rw [sineProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, one_mul,
    mul_one, hc]

end Inversion

/-! ## Character convolution kernels on the squares -/

section CharKernel

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem card_sub_one_ne_zero : (Fintype.card K : ℂ) - 1 ≠ 0 := by
  have h : 1 < Fintype.card K := Fintype.one_lt_card
  have h' : ((Fintype.card K - 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card K - 1 ≠ 0)
  push_cast [h.le] at h'
  exact h'

theorem star_mulChar {L : Type} [Field L] [Finite L] (η : MulChar L ℂ) (a : L) :
    (starRingEnd ℂ) (η a) = η⁻¹ a :=
  MulChar.star_apply' η a

omit [DecidableEq K] in
theorem sum_mulChar_inv (f : MulChar K ℂ → ℂ) : ∑ η : MulChar K ℂ, f η⁻¹ = ∑ η, f η :=
  Fintype.sum_equiv (Equiv.inv _) _ _ fun _ => rfl

/-- Complex convolution kernel on `Q_q` with Mellin multiplier `F`:
`(q - 1)⁻¹ ∑_η F(η) η(x / y)`. It only sees `F(η) + F(η χ)`, since `η` and `η χ` agree on
`Q_q`. -/
def charKernelC (F : MulChar K ℂ → ℂ) :
    Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℂ :=
  Matrix.of fun x y => ((Fintype.card K : ℂ) - 1)⁻¹ * ∑ η : MulChar K ℂ, F η * η (x.val / y.val)

/-- Real convolution kernel on `Q_q` with real Mellin multiplier `F` (`paper.tex:1215-1217`):
the operator acting by `F(η)` on the character `η|_{Q_q}`. -/
def charKernel (F : MulChar K ℂ → ℝ) :
    Matrix (Quartet.squareSet K) (Quartet.squareSet K) ℝ :=
  Matrix.of fun x y => (charKernelC (fun η => (F η : ℂ)) x y).re

theorem charKernelC_conj (F : MulChar K ℂ → ℝ) (x y : Quartet.squareSet K) :
    (starRingEnd ℂ) (charKernelC (fun η => (F η : ℂ)) x y) =
      charKernelC (fun η => (F η⁻¹ : ℂ)) x y := by
  simp only [charKernelC, Matrix.of_apply, map_mul, map_inv₀, map_sub, map_natCast, map_one,
    map_sum, Complex.conj_ofReal, star_mulChar]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun η => by simp

/-- For an inversion-invariant real multiplier, the complex kernel is real. -/
theorem charKernelC_ofReal (F : MulChar K ℂ → ℝ) (hF : ∀ η, F η⁻¹ = F η)
    (x y : Quartet.squareSet K) :
    ((charKernel F x y : ℝ) : ℂ) = charKernelC (fun η => (F η : ℂ)) x y := by
  have h := charKernelC_conj F x y
  simp only [hF] at h
  exact Complex.conj_eq_iff_re.mp h

theorem charKernel_invSquare (hq : Fintype.card K % 4 = 1) (F : MulChar K ℂ → ℝ)
    (hF : ∀ η, F η⁻¹ = F η) (x y : Quartet.squareSet K) :
    charKernel F (invSquare hq x) (invSquare hq y) = charKernel F x y := by
  simp only [charKernel, charKernelC, Matrix.of_apply, invSquare_val]
  have hxy : x.val⁻¹ / y.val⁻¹ = (x.val / y.val)⁻¹ := by
    rw [inv_div_inv, inv_div]
  have hsum : ∑ η : MulChar K ℂ, (F η : ℂ) * η (x.val⁻¹ / y.val⁻¹) =
      ∑ η : MulChar K ℂ, (F η : ℂ) * η (x.val / y.val) := by
    simp_rw [hxy, ← MulChar.inv_apply']
    exact Fintype.sum_equiv (Equiv.inv _) _ _ fun η => by rw [Equiv.inv_apply, hF]
  rw [hsum]

theorem sineProj_comm_charKernel (hq : Fintype.card K % 4 = 1) (F : MulChar K ℂ → ℝ)
    (hF : ∀ η, F η⁻¹ = F η) :
    sineProj K hq * charKernel F = charKernel F * sineProj K hq :=
  sineProj_comm_of_invariant hq (charKernel_invSquare hq F hF)

theorem inv_mul_mul_chiC_eq_one_iff (η η' : MulChar K ℂ) :
    η⁻¹ * η' * chiC K = 1 ↔ η' = η * chiC K := by
  constructor
  · intro h
    calc η' = η * (η⁻¹ * η' * chiC K) * chiC K := by
          rw [show η * (η⁻¹ * η' * chiC K) * chiC K = (η * η⁻¹) * η' * (chiC K * chiC K) by
            ac_rfl, mul_inv_cancel, chiC_mul_self, one_mul, mul_one]
      _ = η * chiC K := by rw [h, mul_one]
  · rintro rfl
    rw [show η⁻¹ * (η * chiC K) * chiC K = (η⁻¹ * η) * (chiC K * chiC K) by ac_rfl,
      inv_mul_cancel, chiC_mul_self, one_mul]

theorem chiC_inv_squareSet (z : Quartet.squareSet K) : chiC K z.val⁻¹ = 1 := by
  have h1 : chiC K z.val * chiC K z.val⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (squareSet_ne_zero z), map_one]
  rwa [chiC_squareSet, one_mul] at h1

/-- The inner sum over `y ∈ Q_q` in a product of two convolution kernels. -/
theorem sum_squareSet_div_mul_div (η η' : MulChar K ℂ) (x z : Quartet.squareSet K) :
    ∑ y : Quartet.squareSet K, η (x.val / y.val) * η' (y.val / z.val) =
      η x.val * η' z.val⁻¹ * (((Fintype.card K : ℂ) - 1) / 2 *
        ((if η = η' then 1 else 0) + (if η' = η * chiC K then 1 else 0))) := by
  have hterm : ∀ y : Quartet.squareSet K, η (x.val / y.val) * η' (y.val / z.val) =
      η x.val * η' z.val⁻¹ * (η⁻¹ * η') y.val := by
    intro y
    rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, map_mul, MulChar.mul_apply,
      MulChar.inv_apply']
    ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum, sum_squareSet_mulChar]
  congr 3
  · exact if_congr inv_mul_eq_one rfl rfl
  · exact if_congr (inv_mul_mul_chiC_eq_one_iff η η') rfl rfl

/-- Convolution kernels multiply by multiplying the multipliers, once the right factor is
invariant under the lift swap `η ↦ η χ`. -/
theorem charKernelC_mul (F G : MulChar K ℂ → ℂ) (hG : ∀ η, G (η * chiC K) = G η) :
    charKernelC F * charKernelC G = charKernelC (fun η => F η * G η) := by
  ext x z
  simp only [Matrix.mul_apply, charKernelC, Matrix.of_apply]
  set c : ℂ := ((Fintype.card K : ℂ) - 1)⁻¹
  have hc : c * ((Fintype.card K : ℂ) - 1) = 1 := inv_mul_cancel₀ card_sub_one_ne_zero
  have step1 : ∀ y : Quartet.squareSet K,
      (c * ∑ η : MulChar K ℂ, F η * η (x.val / y.val)) *
        (c * ∑ η : MulChar K ℂ, G η * η (y.val / z.val)) =
      c * c * ∑ η : MulChar K ℂ, ∑ η' : MulChar K ℂ,
        F η * G η' * (η (x.val / y.val) * η' (y.val / z.val)) := by
    intro y
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun η' _ => by ring
  rw [Finset.sum_congr rfl fun y _ => step1 y, ← Finset.mul_sum, Finset.sum_comm]
  have step2 : ∀ η : MulChar K ℂ,
      ∑ y : Quartet.squareSet K, ∑ η' : MulChar K ℂ,
        F η * G η' * (η (x.val / y.val) * η' (y.val / z.val)) =
      ((Fintype.card K : ℂ) - 1) * (F η * G η * η (x.val / z.val)) := by
    intro η
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_squareSet_div_mul_div]
    have hsplit : ∀ η' : MulChar K ℂ,
        F η * G η' * (η x.val * η' z.val⁻¹ * (((Fintype.card K : ℂ) - 1) / 2 *
          ((if η = η' then 1 else 0) + (if η' = η * chiC K then 1 else 0)))) =
        (if η = η' then F η * G η' * (η x.val * η' z.val⁻¹ *
            (((Fintype.card K : ℂ) - 1) / 2)) else 0) +
        (if η' = η * chiC K then F η * G η' * (η x.val * η' z.val⁻¹ *
            (((Fintype.card K : ℂ) - 1) / 2)) else 0) := by
      intro η'
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun η' _ => hsplit η', Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _), hG,
      MulChar.mul_apply, chiC_inv_squareSet, mul_one, div_eq_mul_inv x.val, map_mul]
    ring
  rw [Finset.sum_congr rfl fun η _ => step2 η, ← Finset.mul_sum]
  calc c * c * (((Fintype.card K : ℂ) - 1) *
        ∑ η : MulChar K ℂ, F η * G η * η (x.val / z.val)) =
      (c * ((Fintype.card K : ℂ) - 1)) * (c * ∑ η : MulChar K ℂ, F η * G η * η (x.val / z.val)) :=
        by ring
    _ = _ := by rw [hc, one_mul]

/-- Real form of `charKernelC_mul`. -/
theorem charKernel_mul (F G : MulChar K ℂ → ℝ) (hF : ∀ η, F η⁻¹ = F η)
    (hG : ∀ η, G (η * chiC K) = G η) :
    charKernel F * charKernel G = charKernel (fun η => F η * G η) := by
  ext x z
  have h := congrFun (congrFun (charKernelC_mul (fun η => (F η : ℂ)) (fun η => (G η : ℂ))
    (fun η => by rw [hG])) x) z
  rw [Matrix.mul_apply]
  change ∑ y, charKernel F x y * (charKernelC (fun η => (G η : ℂ)) y z).re =
    (charKernelC (fun η => ((F η * G η : ℝ) : ℂ)) x z).re
  simp_rw [Complex.ofReal_mul]
  rw [← h, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← charKernelC_ofReal F hF x y, Complex.re_ofReal_mul]

theorem charKernel_one : charKernel (K := K) (fun _ => 1) = 1 := by
  ext x y
  simp only [charKernel, charKernelC, Matrix.of_apply, Complex.ofReal_one, one_mul,
    sum_mulChar_apply, Matrix.one_apply]
  have hiff : x.val / y.val = 1 ↔ x = y := by
    rw [div_eq_one_iff_eq (squareSet_ne_zero y), Subtype.ext_iff]
  by_cases hxy : x = y
  · rw [ite_eq_left (hiff.mpr hxy), ite_eq_left hxy, inv_mul_cancel₀ card_sub_one_ne_zero,
      Complex.one_re]
  · rw [ite_eq_right (fun h => hxy (hiff.mp h)), ite_eq_right hxy, mul_zero, Complex.zero_re]

theorem charKernel_add (F G : MulChar K ℂ → ℝ) :
    charKernel (fun η => F η + G η) = charKernel F + charKernel G := by
  ext x y
  simp only [charKernel, charKernelC, Matrix.of_apply, Matrix.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, mul_add, Complex.add_re]

theorem charKernel_smul (r : ℝ) (F : MulChar K ℂ → ℝ) :
    charKernel (fun η => r * F η) = r • charKernel F := by
  ext x y
  simp only [charKernel, charKernelC, Matrix.of_apply, Matrix.smul_apply, Complex.ofReal_mul,
    mul_assoc, ← Finset.mul_sum, smul_eq_mul]
  rw [mul_left_comm, Complex.re_ofReal_mul]

/-- The admissible characters `η⁴ ≠ 1` of `Mellin.MellinMarginalStmt`. -/
abbrev admChars (K : Type) [Field K] [Fintype K] : Finset (MulChar K ℂ) :=
  Finset.univ.filter fun η => η ^ 4 ≠ 1

/-- Trace of a convolution kernel on the sine space: `tr(e_q C_F) = (1 / 4) ∑_{η⁴ ≠ 1} F(η)`.
The four characters with `η⁴ = 1` restrict to `Q_q` as real characters and vanish on odd
functions. -/
theorem trace_sineProj_mul_charKernel (hq : Fintype.card K % 4 = 1) (F : MulChar K ℂ → ℝ) :
    (sineProj K hq * charKernel F).trace = (1 / 4 : ℝ) * ∑ η ∈ admChars K, F η := by
  have hcardQ : ((Quartet.squareSet K).card : ℝ) = ((Fintype.card K : ℝ) - 1) / 2 := by
    have h := two_mul_card_squareSet hq
    have h1 : 1 ≤ Fintype.card K := Fintype.card_pos
    have h' : ((2 * (Quartet.squareSet K).card : ℕ) : ℝ) = ((Fintype.card K - 1 : ℕ) : ℝ) := by
      rw [h]
    push_cast [h1] at h'
    linarith
  have hq1 : (Fintype.card K : ℝ) - 1 ≠ 0 := by
    have h : 1 < Fintype.card K := Fintype.one_lt_card
    have : (1 : ℝ) < Fintype.card K := by exact_mod_cast h
    linarith
  have hdiag : ∀ x : Quartet.squareSet K, charKernel F x x =
      ((Fintype.card K : ℝ) - 1)⁻¹ * ∑ η : MulChar K ℂ, F η := by
    intro x
    simp only [charKernel, charKernelC, Matrix.of_apply, div_self (squareSet_ne_zero x), map_one,
      mul_one]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have htr1 : (charKernel F).trace = (1 / 2 : ℝ) * ∑ η : MulChar K ℂ, F η := by
    simp only [Matrix.trace, Matrix.diag]
    rw [Finset.sum_congr rfl fun x _ => hdiag x, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, hcardQ, ← mul_assoc]
    congr 1
    field_simp
  have hpow : ∀ (η : MulChar K ℂ) (x : Quartet.squareSet K),
      η ((invSquare hq x).val / x.val) = (η⁻¹ ^ 2) x.val := by
    intro η x
    rw [invSquare_val, sq, MulChar.mul_apply, MulChar.inv_apply', div_eq_mul_inv, map_mul]
  have hpow4 : ∀ η : MulChar K ℂ, ((η⁻¹ ^ 2) ^ 2 = 1 ↔ η ^ 4 = 1) := by
    intro η
    rw [← pow_mul, inv_pow, inv_eq_one]
  have htr2 : (invPermMat K hq * charKernel F).trace =
      (1 / 2 : ℝ) * ∑ η : MulChar K ℂ, F η * (if η ^ 4 = 1 then 1 else 0) := by
    rw [Matrix.trace]
    simp only [Matrix.diag, invPermMat_mul_apply, charKernel, charKernelC, Matrix.of_apply]
    rw [← Complex.re_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hpow, sum_squareSet_mulChar_sq hq, hpow4]
    have hcplx : ((Fintype.card K : ℂ) - 1)⁻¹ * ∑ η : MulChar K ℂ, (F η : ℂ) *
        (((Fintype.card K : ℂ) - 1) / 2 * (if η ^ 4 = 1 then 1 else 0)) =
        (((1 / 2 : ℝ) * ∑ η : MulChar K ℂ, F η * (if η ^ 4 = 1 then 1 else 0) : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      split_ifs
      · push_cast
        field_simp [card_sub_one_ne_zero]
      · simp
    rw [hcplx, Complex.ofReal_re]
  rw [sineProj, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, one_mul, Matrix.trace_sub,
    htr1, htr2, smul_eq_mul]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun η : MulChar K ℂ =>
    η ^ 4 = 1) F
  have hfilt : ∑ η : MulChar K ℂ, F η * (if η ^ 4 = 1 then 1 else 0) =
      ∑ η ∈ Finset.univ.filter (fun η : MulChar K ℂ => η ^ 4 = 1), F η := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun η _ => by split_ifs <;> ring
  have hadm : admChars K = Finset.univ.filter (fun η : MulChar K ℂ => ¬ η ^ 4 = 1) := rfl
  rw [hfilt, hadm]
  linear_combination (-1 / 4 : ℝ) * hsplit

end CharKernel

/-! ## The Mellin multipliers `h₀`, `h₁` and the symmetric basis `Φ_{a,b}` -/

section MellinMultipliers

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem quadraticChar_inv_eq (t : K) (ht : t ≠ 0) : quadraticChar K t⁻¹ = quadraticChar K t := by
  have h1 : quadraticChar K t * quadraticChar K t⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  have h2 : quadraticChar K t * quadraticChar K t = 1 := by
    rw [← sq]; exact quadraticChar_sq_one ht
  calc quadraticChar K t⁻¹ = quadraticChar K t * quadraticChar K t * quadraticChar K t⁻¹ := by
        rw [h2, one_mul]
    _ = quadraticChar K t := by rw [mul_assoc, h1, mul_one]

/-- The cubic character sum `c(t) = ∑_z χ(z (z - 1) (z - t))` in `h₀`. -/
def cubicSum (K : Type) [Field K] [Fintype K] [DecidableEq K] (t : K) : ℂ :=
  ∑ z : K, (quadraticChar K (z * (z - 1) * (z - t)) : ℂ)

/-- The signed weight `w(t) = χ(1 - t) c(t)`, so that `h₀(η) = q⁻¹ ∑_{t ≠ 0, 1} η(t) w(t)`. -/
def signedWeight (K : Type) [Field K] [Fintype K] [DecidableEq K] (t : K) : ℂ :=
  (quadraticChar K (1 - t) : ℂ) * cubicSum K t

theorem cubicSum_inv (t : K) (ht : t ≠ 0) :
    cubicSum K t⁻¹ = (quadraticChar K t : ℂ) * cubicSum K t := by
  rw [cubicSum, cubicSum, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulRight₀ t⁻¹ (inv_ne_zero ht)) _ _ fun w => ?_).symm
  simp only [Equiv.mulRight₀_apply]
  have harg : w * t⁻¹ * (w * t⁻¹ - 1) * (w * t⁻¹ - t⁻¹) =
      t⁻¹ * t⁻¹ * t⁻¹ * (w * (w - 1) * (w - t)) := by
    field_simp
  have h2 : quadraticChar K t * quadraticChar K t = 1 := by
    rw [← sq]; exact quadraticChar_sq_one ht
  have hχ : quadraticChar K (t⁻¹ * t⁻¹ * t⁻¹ * (w * (w - 1) * (w - t))) =
      quadraticChar K t * quadraticChar K (w * (w - 1) * (w - t)) := by
    rw [map_mul (quadraticChar K) (t⁻¹ * t⁻¹ * t⁻¹), map_mul (quadraticChar K) (t⁻¹ * t⁻¹),
      map_mul (quadraticChar K) t⁻¹, quadraticChar_inv_eq t ht]
    linear_combination (quadraticChar K t * quadraticChar K (w * (w - 1) * (w - t))) * h2
  rw [harg, hχ]
  push_cast
  ring

/-- The weight of `h₀` is invariant under `t ↦ t⁻¹`. -/
theorem signedWeight_inv (hq : Fintype.card K % 4 = 1) (t : K) (ht : t ≠ 0) :
    signedWeight K t⁻¹ = signedWeight K t := by
  rw [signedWeight, signedWeight, cubicSum_inv t ht]
  have h1 : 1 - t⁻¹ = (-1) * (1 - t) * t⁻¹ := by field_simp; ring
  rw [h1, map_mul, map_mul, Paley.Basic.quadraticChar_neg_one_of_card_mod_four hq,
    quadraticChar_inv_eq t ht, one_mul]
  have h2 : (quadraticChar K t : ℂ) * (quadraticChar K t : ℂ) = 1 := by
    have := quadraticChar_sq_one ht
    exact_mod_cast (sq (quadraticChar K t)) ▸ this
  push_cast
  linear_combination ((quadraticChar K (1 - t) : ℂ) * cubicSum K t) * h2

theorem mellinSignedSum_eq (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    Paley.mellinSignedSum K hq η = (Fintype.card K : ℂ)⁻¹ *
      ∑ t ∈ (Finset.univ.erase (0 : K)).erase (1 : K), η t * signedWeight K t := by
  rw [Paley.mellinSignedSum]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [signedWeight, cubicSum, mul_assoc]

theorem mem_erase_zero_one {t : K} :
    t ∈ (Finset.univ.erase (0 : K)).erase (1 : K) ↔ t ≠ 1 ∧ t ≠ 0 := by
  simp [Finset.mem_erase]

/-- `h₀(η⁻¹) = h₀(η)`. -/
theorem mellinSignedSum_inv (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    Paley.mellinSignedSum K hq η⁻¹ = Paley.mellinSignedSum K hq η := by
  rw [mellinSignedSum_eq, mellinSignedSum_eq]
  congr 1
  refine Finset.sum_nbij' (fun t => t⁻¹) (fun t => t⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_erase_zero_one] at ht ⊢
    exact ⟨fun h => ht.1 (inv_eq_one.mp h), inv_ne_zero ht.2⟩
  · intro t ht
    rw [mem_erase_zero_one] at ht ⊢
    exact ⟨fun h => ht.1 (inv_eq_one.mp h), inv_ne_zero ht.2⟩
  · intro t _; exact inv_inv t
  · intro t _; exact inv_inv t
  · intro t ht
    rw [mem_erase_zero_one] at ht
    rw [MulChar.inv_apply', signedWeight_inv hq t ht.2]

/-- `conj h₀(η) = h₀(η⁻¹)`. -/
theorem mellinSignedSum_conj (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    (starRingEnd ℂ) (Paley.mellinSignedSum K hq η) = Paley.mellinSignedSum K hq η⁻¹ := by
  simp only [Paley.mellinSignedSum, map_mul, map_inv₀, map_natCast, map_sum, map_intCast,
    star_mulChar]

/-- The signed Mellin sum `h₀(η)` is real. -/
theorem mellinSignedSum_ofReal_re (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    ((Paley.mellinSignedSum K hq η).re : ℂ) = Paley.mellinSignedSum K hq η :=
  Complex.conj_eq_iff_re.mp (by rw [mellinSignedSum_conj, mellinSignedSum_inv])

/-- The real Mellin multiplier `h₀(η)` (eq. `(8.1)`). -/
def mellinH0 (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) : ℝ :=
  (Paley.mellinSignedSum K hq η).re

/-- The second lift `h₁(η) = h₀(η χ)`. -/
def mellinH1 (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) : ℝ :=
  (Paley.mellinSignedSum K hq (η * chiC K)).re

theorem mellinH0_ofReal (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    (mellinH0 hq η : ℂ) = Paley.mellinSignedSum K hq η :=
  mellinSignedSum_ofReal_re hq η

theorem mellinH1_ofReal (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    (mellinH1 hq η : ℂ) = Paley.mellinSignedSum K hq (η * chiC K) :=
  mellinSignedSum_ofReal_re hq (η * chiC K)

theorem mellinH0_mul_chiC (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    mellinH0 hq (η * chiC K) = mellinH1 hq η := rfl

theorem mellinH1_mul_chiC (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    mellinH1 hq (η * chiC K) = mellinH0 hq η := by
  rw [mellinH1, mellinH0, mul_chiC_mul_chiC]

theorem mellinH0_inv (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    mellinH0 hq η⁻¹ = mellinH0 hq η := by
  rw [mellinH0, mellinH0, mellinSignedSum_inv]

theorem mellinH1_inv (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    mellinH1 hq η⁻¹ = mellinH1 hq η := by
  rw [mellinH1, mellinH1, ← mellinSignedSum_inv hq (η * chiC K), mul_inv, chiC_inv]

/-- Mellin multiplier of the normalized symmetric Chebyshev-II basis element
`Φ_{a,b}(h₀, h₁)` (`paper.tex:1306-1314`). -/
def phiMult (hq : Fintype.card K % 4 = 1) (a b : ℕ) (η : MulChar K ℂ) : ℝ :=
  symChebBasis a b (mellinH0 hq η) (mellinH1 hq η)

/-- Mellin multiplier of a formal combination of the `Φ_{a,b}`. -/
def comboMult (hq : Fintype.card K % 4 = 1) (L : List (ℝ × (ℕ × ℕ))) (η : MulChar K ℂ) : ℝ :=
  evalSymChebCombo L (mellinH0 hq η) (mellinH1 hq η)

theorem comboMult_inv (hq : Fintype.card K % 4 = 1) (L : List (ℝ × (ℕ × ℕ)))
    (η : MulChar K ℂ) : comboMult hq L η⁻¹ = comboMult hq L η := by
  rw [comboMult, comboMult, mellinH0_inv, mellinH1_inv]

theorem evalSymChebCombo_swap (L : List (ℝ × (ℕ × ℕ))) (x y : ℝ) :
    evalSymChebCombo L x y = evalSymChebCombo L y x := by
  unfold evalSymChebCombo
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [symChebBasis]
  ring

theorem comboMult_mul_chiC (hq : Fintype.card K % 4 = 1) (L : List (ℝ × (ℕ × ℕ)))
    (η : MulChar K ℂ) : comboMult hq L (η * chiC K) = comboMult hq L η := by
  rw [comboMult, comboMult, mellinH0_mul_chiC, mellinH1_mul_chiC, evalSymChebCombo_swap]

theorem phiMult_eq_comboMult (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    phiMult hq a b = comboMult hq [(1, (a, b))] := by
  funext η
  simp [phiMult, comboMult, evalSymChebCombo]

theorem phiMult_inv (hq : Fintype.card K % 4 = 1) (a b : ℕ) (η : MulChar K ℂ) :
    phiMult hq a b η⁻¹ = phiMult hq a b η := by
  rw [phiMult_eq_comboMult, comboMult_inv]

theorem phiMult_mul_chiC (hq : Fintype.card K % 4 = 1) (a b : ℕ) (η : MulChar K ℂ) :
    phiMult hq a b (η * chiC K) = phiMult hq a b η := by
  rw [phiMult_eq_comboMult, comboMult_mul_chiC]

theorem phiMult_zero_zero (hq : Fintype.card K % 4 = 1) :
    phiMult hq 0 0 = fun _ => (1 : ℝ) := by
  funext η
  exact symChebBasis_zero_zero _ _

theorem phiMult_one_zero (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    phiMult hq 1 0 η = (mellinH0 hq η + mellinH1 hq η) / 4 := by
  have h := half_add_eq_two_mul_symChebBasis (mellinH0 hq η) (mellinH1 hq η)
  rw [phiMult]
  linarith

end MellinMultipliers

/-! ## Character diagonalization and the sine-corner Mellin algebra -/

section SineCornerMellin

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Character vector `x ↦ η(x)` on `Q_q`. -/
def charVec (η : MulChar K ℂ) : Quartet.squareSet K → ℂ := fun x => η x.val

/-- Character diagonalization: the restriction of `η` to `Q_q` is an eigenvector of every
convolution kernel, with eigenvalue the lift average `(F(η) + F(η χ)) / 2`. -/
theorem charKernelC_mulVec_charVec (F : MulChar K ℂ → ℂ) (η : MulChar K ℂ) :
    charKernelC F *ᵥ charVec η = ((F η + F (η * chiC K)) / 2) • charVec η := by
  funext x
  simp only [Matrix.mulVec, dotProduct, charKernelC, Matrix.of_apply, charVec, Pi.smul_apply,
    smul_eq_mul]
  set c : ℂ := ((Fintype.card K : ℂ) - 1)⁻¹
  have hterm : ∀ y : Quartet.squareSet K,
      c * (∑ η' : MulChar K ℂ, F η' * η' (x.val / y.val)) * η y.val =
        c * ∑ η' : MulChar K ℂ, F η' * η' x.val * (η'⁻¹ * η) y.val := by
    intro y
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun η' _ => ?_
    rw [div_eq_mul_inv, map_mul, MulChar.mul_apply, MulChar.inv_apply']
    ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_squareSet_mulChar]
  have hc : ∀ η' : MulChar K ℂ, (η'⁻¹ * η * chiC K = 1 ↔ η' = η * chiC K) := by
    intro η'
    rw [inv_mul_mul_chiC_eq_one_iff]
    constructor
    · intro h; rw [h, mul_chiC_mul_chiC]
    · intro h; rw [h, mul_chiC_mul_chiC]
  simp_rw [inv_mul_eq_one, hc, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), MulChar.mul_apply, chiC_squareSet,
    mul_one]
  have hc1 : c * ((Fintype.card K : ℂ) - 1) = 1 := inv_mul_cancel₀ card_sub_one_ne_zero
  field_simp
  linear_combination (η x.val * F η + η x.val * F (η * chiC K)) * hc1

/-- Sine-corner element `e_q C_F e_q` of a real Mellin multiplier `F`. -/
def sineCornerMellin (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (F : MulChar K ℂ → ℝ) : SineCorner K hq :=
  ⟨sineProj K hq * charKernel F * sineProj K hq,
    by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sineProj_mul_self hq],
    by rw [Matrix.mul_assoc, sineProj_mul_self hq]⟩

theorem sineCornerMellin_val (hq : Fintype.card K % 4 = 1) (F : MulChar K ℂ → ℝ) :
    (sineCornerMellin K hq F).val = sineProj K hq * charKernel F * sineProj K hq := rfl

theorem sineCornerMellin_val_of_inv (hq : Fintype.card K % 4 = 1) (F : MulChar K ℂ → ℝ)
    (hF : ∀ η, F η⁻¹ = F η) :
    (sineCornerMellin K hq F).val = sineProj K hq * charKernel F := by
  rw [sineCornerMellin_val, Matrix.mul_assoc, ← sineProj_comm_charKernel hq F hF,
    ← Matrix.mul_assoc, sineProj_mul_self hq]

theorem sineCornerMellin_mul (hq : Fintype.card K % 4 = 1) (F G : MulChar K ℂ → ℝ)
    (hF : ∀ η, F η⁻¹ = F η) (hG : ∀ η, G (η * chiC K) = G η) :
    sineCornerMellin K hq F * sineCornerMellin K hq G =
      sineCornerMellin K hq (fun η => F η * G η) := by
  apply SineCorner.ext
  rw [SineCorner.val_mul, sineCornerMellin_val, sineCornerMellin_val, sineCornerMellin_val,
    ← charKernel_mul F G hF hG]
  set e := sineProj K hq
  have hece : e * charKernel F * e = e * charKernel F := by
    rw [Matrix.mul_assoc, ← sineProj_comm_charKernel hq F hF, ← Matrix.mul_assoc,
      sineProj_mul_self hq]
  rw [show e * charKernel F * e * (e * charKernel G * e) =
      e * charKernel F * (e * e) * charKernel G * e by simp only [Matrix.mul_assoc],
    sineProj_mul_self hq, hece]
  simp only [Matrix.mul_assoc]

theorem sineCornerMellin_one (hq : Fintype.card K % 4 = 1) :
    sineCornerMellin K hq (fun _ => 1) = 1 := by
  apply SineCorner.ext
  rw [sineCornerMellin_val, charKernel_one, Matrix.mul_one, sineProj_mul_self hq,
    SineCorner.val_one]

theorem sineCornerMellin_add (hq : Fintype.card K % 4 = 1) (F G : MulChar K ℂ → ℝ) :
    sineCornerMellin K hq (fun η => F η + G η) =
      sineCornerMellin K hq F + sineCornerMellin K hq G := by
  apply SineCorner.ext
  rw [SineCorner.val_add, sineCornerMellin_val, sineCornerMellin_val, sineCornerMellin_val,
    charKernel_add, Matrix.mul_add, Matrix.add_mul]

theorem sineCornerMellin_smul (hq : Fintype.card K % 4 = 1) (r : ℝ) (F : MulChar K ℂ → ℝ) :
    sineCornerMellin K hq (fun η => r * F η) = r • sineCornerMellin K hq F := by
  apply SineCorner.ext
  rw [SineCorner.val_smul, sineCornerMellin_val, sineCornerMellin_val, charKernel_smul,
    Matrix.mul_smul, Matrix.smul_mul]

theorem sineCornerMellin_zero (hq : Fintype.card K % 4 = 1) :
    sineCornerMellin K hq (fun _ => 0) = 0 := by
  have h := sineCornerMellin_smul hq 0 (fun _ => 0)
  simp only [mul_zero, zero_smul] at h
  exact h

/-- `Φ_{a,b}(h₀, h₁)` in the sine corner `e_q M_{Q_q}(ℝ) e_q`. -/
def sineCornerMellinPhi (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (a b : ℕ) : SineCorner K hq :=
  sineCornerMellin K hq (phiMult hq a b)

theorem sineCornerMellin_comboMult (hq : Fintype.card K % 4 = 1) (L : List (ℝ × (ℕ × ℕ))) :
    sineCornerMellin K hq (comboMult hq L) =
      evalLin (fun t : ℕ × ℕ => sineCornerMellinPhi K hq t.1 t.2) L := by
  induction L with
  | nil =>
    simp only [evalLin_nil]
    exact sineCornerMellin_zero hq
  | cons t L ih =>
    rw [evalLin_cons, ← ih, sineCornerMellinPhi, ← sineCornerMellin_smul,
      ← sineCornerMellin_add]
    rfl

theorem sineCornerMellinPhi_zero_zero (hq : Fintype.card K % 4 = 1) :
    sineCornerMellinPhi K hq 0 0 = 1 := by
  rw [sineCornerMellinPhi, phiMult_zero_zero, sineCornerMellin_one]

/-- Exact Clebsch–Gordan product rule `Φ_{a,b} Φ_{c,d} = ∑ w Φ_{a',b'}` over
`symChebMulTerms (a, b) (c, d)`, the Mellin multiplication of `row5SymbolicSystem`. -/
theorem sineCornerMellinPhi_mul (hq : Fintype.card K % 4 = 1) (a b c d : ℕ) :
    sineCornerMellinPhi K hq a b * sineCornerMellinPhi K hq c d =
      evalLin (fun t : ℕ × ℕ => sineCornerMellinPhi K hq t.1 t.2)
        (symChebMulTerms (a, b) (c, d)) := by
  rw [sineCornerMellinPhi, sineCornerMellinPhi,
    sineCornerMellin_mul hq _ _ (phiMult_inv hq a b) (phiMult_mul_chiC hq c d),
    ← sineCornerMellin_comboMult]
  congr 1
  funext η
  rw [comboMult, symChebMulTerms_eval]
  rfl

theorem sineCornerMellinPhi_comm (hq : Fintype.card K % 4 = 1) (a b c d : ℕ) :
    sineCornerMellinPhi K hq a b * sineCornerMellinPhi K hq c d =
      sineCornerMellinPhi K hq c d * sineCornerMellinPhi K hq a b := by
  rw [sineCornerMellinPhi, sineCornerMellinPhi,
    sineCornerMellin_mul hq _ _ (phiMult_inv hq a b) (phiMult_mul_chiC hq c d),
    sineCornerMellin_mul hq _ _ (phiMult_inv hq c d) (phiMult_mul_chiC hq a b)]
  simp_rw [mul_comm]

/-- On `Q_q`, `η` and `η χ` restrict to the same character, so a kernel only depends on the
lift-symmetrization of its multiplier. -/
theorem charKernel_comp_mul_chiC (F : MulChar K ℂ → ℝ) :
    charKernel (fun η => F (η * chiC K)) = charKernel F := by
  ext x y
  simp only [charKernel, charKernelC, Matrix.of_apply]
  have hu : chiC K (x.val / y.val) = 1 := by
    rw [div_eq_mul_inv, map_mul, chiC_squareSet, chiC_inv_squareSet, mul_one]
  have hsum : ∑ η : MulChar K ℂ, (F (η * chiC K) : ℂ) * η (x.val / y.val) =
      ∑ η : MulChar K ℂ, (F η : ℂ) * η (x.val / y.val) := by
    refine Fintype.sum_equiv (Equiv.mulRight (chiC K)) _ _ fun η => ?_
    simp only [Equiv.coe_mulRight, MulChar.mul_apply, hu, mul_one]
  rw [hsum]

/-- The first lift `h₀` as a sine-corner operator. -/
def sineCornerH0 (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) : SineCorner K hq :=
  sineCornerMellin K hq (mellinH0 hq)

/-- The second lift `h₁` as a sine-corner operator. -/
def sineCornerH1 (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) : SineCorner K hq :=
  sineCornerMellin K hq (mellinH1 hq)

/-- On the sine space of `Q_q` the two lifts coincide: both equal `2 Φ_{1,0} = (h₀ + h₁) / 2`.
This is why the paper only uses multipliers symmetric in the two lifts (`paper.tex:1314`). -/
theorem sineCornerH0_eq_sineCornerH1 (hq : Fintype.card K % 4 = 1) :
    sineCornerH0 K hq = sineCornerH1 K hq := by
  apply SineCorner.ext
  rw [sineCornerH0, sineCornerH1, sineCornerMellin_val, sineCornerMellin_val]
  have h : mellinH1 hq = fun η => mellinH0 hq (η * chiC K) := rfl
  rw [h, charKernel_comp_mul_chiC]

theorem sineCornerH0_eq_two_smul_phi (hq : Fintype.card K % 4 = 1) :
    sineCornerH0 K hq = (2 : ℝ) • sineCornerMellinPhi K hq 1 0 := by
  have hsum : sineCornerH0 K hq + sineCornerH1 K hq =
      sineCornerMellin K hq (fun η => mellinH0 hq η + mellinH1 hq η) :=
    (sineCornerMellin_add hq _ _).symm
  have hphi : sineCornerMellinPhi K hq 1 0 =
      (1 / 4 : ℝ) • sineCornerMellin K hq (fun η => mellinH0 hq η + mellinH1 hq η) := by
    rw [sineCornerMellinPhi, ← sineCornerMellin_smul]
    congr 1
    funext η
    rw [phiMult_one_zero]
    ring
  rw [hphi, ← hsum, ← sineCornerH0_eq_sineCornerH1, smul_smul,
    ← two_smul ℝ (sineCornerH0 K hq), smul_smul]
  norm_num

/-- The two lift operators commute in the sine corner. -/
theorem sineCornerH0_mul_sineCornerH1 (hq : Fintype.card K % 4 = 1) :
    sineCornerH0 K hq * sineCornerH1 K hq = sineCornerH1 K hq * sineCornerH0 K hq := by
  rw [sineCornerH0_eq_sineCornerH1]

/-- Trace of a sine-corner Mellin element. -/
theorem trace_sineCornerMellin_val (hq : Fintype.card K % 4 = 1) (F : MulChar K ℂ → ℝ) :
    (sineCornerMellin K hq F).val.trace = (1 / 4 : ℝ) * ∑ η ∈ admChars K, F η := by
  rw [sineCornerMellin_val, Matrix.trace_mul_comm, ← Matrix.mul_assoc, sineProj_mul_self hq,
    trace_sineProj_mul_charKernel]

/-- `|D_q| = |{η : η⁴ ≠ 1}| / 4`, from the sine-space trace. -/
theorem card_localSet_eq_card_admChars (hq : Fintype.card K % 4 = 1) :
    ((Spectral.localSet K).card : ℝ) = (1 / 4 : ℝ) * ((admChars K).card : ℝ) := by
  have h := trace_sineProj_mul_charKernel hq (fun _ => (1 : ℝ))
  rw [charKernel_one, Matrix.mul_one, trace_sineProj, Finset.sum_const, nsmul_eq_mul,
    mul_one] at h
  exact h

end SineCornerMellin

/-! ## The pair kernel is the Mellin operator `2 Φ_{1,0}` -/

section PairKernel

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Entry formula for the signed single-pair kernel on `Q_q` as a function of `x / y`. -/
theorem signedPairKernel_eq (hq : Fintype.card K % 4 = 1) (x y : Quartet.squareSet K) :
    Quartet.signedPairKernel K x y =
      if x = y then 0
      else (1 / (4 * (Fintype.card K : ℝ))) * (quadraticChar K (1 - x.val / y.val) : ℝ) *
        ∑ u : K, (quadraticChar K (u * (u - 1) * (u - x.val / y.val)) : ℝ) := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hy : quadraticChar K y.val = 1 := quadraticChar_squareSet y
  have hy0 : y.val ≠ 0 := squareSet_ne_zero y
  by_cases hxy : x = y
  · simp [Quartet.signedPairKernel, Quartet.unsignedPairKernel, hxy]
  · simp only [Quartet.signedPairKernel, Quartet.unsignedPairKernel, Matrix.of_apply, hxy,
      ↓reduceIte, Quartet.quartetV]
    have hCxy : Spectral.projConfR K (some x.val) (some y.val) =
        (quadraticChar K (1 - x.val / y.val) : ℝ) := by
      rw [Spectral.projConfR_some_some hq]
      have h1 : x.val - y.val = (-1 : K) * y.val * (1 - x.val / y.val) := by
        field_simp; ring
      rw [h1, map_mul, map_mul, Paley.Basic.quadraticChar_neg_one_of_card_mod_four hq, hy,
        one_mul, one_mul]
    have hsum : ∑ z : Option K,
          Spectral.projConfR K none z * Spectral.projConfR K (some 0) z *
          Spectral.projConfR K (some x.val) z * Spectral.projConfR K (some y.val) z =
        ∑ u : K, (quadraticChar K (u * (u - 1) * (u - x.val / y.val)) : ℝ) := by
      rw [Fintype.sum_option, Spectral.projConfR_diag hq, zero_mul, zero_mul, zero_mul, zero_add]
      refine (Fintype.sum_equiv (Equiv.mulLeft₀ y.val hy0) _ _ fun u => ?_).symm
      simp only [Equiv.mulLeft₀_apply, Spectral.projConfR_none_some hq, one_mul,
        Spectral.projConfR_some_some hq, zero_sub]
      have hneg : ∀ a : K, quadraticChar K (-a) = quadraticChar K a := fun a => by
        rw [show -a = (-1 : K) * a by ring, map_mul,
          Paley.Basic.quadraticChar_neg_one_of_card_mod_four hq, one_mul]
      have hxsub : x.val - y.val * u = (-1 : K) * y.val * (u - x.val / y.val) := by
        field_simp; ring
      have hysub : y.val - y.val * u = (-1 : K) * y.val * (u - 1) := by ring
      rw [hneg (y.val * u), hxsub, hysub]
      simp only [map_mul, Paley.Basic.quadraticChar_neg_one_of_card_mod_four hq, hy, one_mul,
        Int.cast_mul]
      ring
    rw [hCxy, hsum]
    have hsqrt_ne : Real.sqrt (Fintype.card K : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
    field_simp
    rw [Real.sq_sqrt hq_pos.le]
    ring

/-- Inverse Mellin transform of `h₀`: `∑_η h₀(η) η(u) = (q - 1) q⁻¹ w(u)` for `u ≠ 0, 1`. -/
theorem sum_mellinSignedSum_mul_apply (hq : Fintype.card K % 4 = 1) (u : K) (hu : u ≠ 0) :
    ∑ η : MulChar K ℂ, Paley.mellinSignedSum K hq η * η u =
      (Fintype.card K : ℂ)⁻¹ * ((Fintype.card K : ℂ) - 1) *
        (if u = 1 then 0 else signedWeight K u) := by
  set S := (Finset.univ.erase (0 : K)).erase (1 : K)
  have h1 : ∀ η : MulChar K ℂ, Paley.mellinSignedSum K hq η * η u =
      (Fintype.card K : ℂ)⁻¹ * ∑ t ∈ S, signedWeight K t * η (t * u) := by
    intro η
    rw [mellinSignedSum_eq, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by rw [map_mul]; ring
  rw [Finset.sum_congr rfl fun η _ => h1 η, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_mulChar_apply]
  have h2 : ∀ t ∈ S, signedWeight K t *
      (if t * u = 1 then ((Fintype.card K : ℂ) - 1) else 0) =
      if u⁻¹ = t then ((Fintype.card K : ℂ) - 1) * signedWeight K u⁻¹ else 0 := by
    intro t _
    by_cases ht : u⁻¹ = t
    · subst ht
      rw [inv_mul_cancel₀ hu, ite_eq_left rfl, ite_eq_left rfl, mul_comm]
    · have : t * u ≠ 1 := fun h => ht (eq_inv_of_mul_eq_one_left h).symm
      rw [ite_eq_right this, ite_eq_right ht, mul_zero]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq]
  by_cases h1u : u = 1
  · have : u⁻¹ ∉ S := by
      rw [mem_erase_zero_one]; intro h; exact h.1 (by rw [h1u, inv_one])
    rw [ite_eq_right this, ite_eq_left h1u, mul_zero, mul_zero]
  · have : u⁻¹ ∈ S := by
      rw [mem_erase_zero_one]
      exact ⟨fun h => h1u (inv_eq_one.mp h), inv_ne_zero hu⟩
    rw [ite_eq_left this, ite_eq_right h1u, signedWeight_inv hq u hu]
    ring

theorem charKernelC_phiMult_one_zero (hq : Fintype.card K % 4 = 1) (x y : Quartet.squareSet K) :
    charKernelC (fun η => (phiMult hq 1 0 η : ℂ)) x y =
      (((2 : ℝ) * Quartet.signedPairKernel K x y : ℝ) : ℂ) := by
  set u := x.val / y.val
  have hu0 : u ≠ 0 := div_ne_zero (squareSet_ne_zero x) (squareSet_ne_zero y)
  have hχu : chiC K u = 1 := by
    change chiC K (x.val / y.val) = 1
    rw [div_eq_mul_inv, map_mul, chiC_squareSet, chiC_inv_squareSet, mul_one]
  have hiff : u = 1 ↔ x = y := by
    rw [div_eq_one_iff_eq (squareSet_ne_zero y), Subtype.ext_iff]
  have hphi : ∀ η : MulChar K ℂ, (phiMult hq 1 0 η : ℂ) =
      (Paley.mellinSignedSum K hq η + Paley.mellinSignedSum K hq (η * chiC K)) / 4 := by
    intro η
    rw [phiMult_one_zero, ← mellinH0_ofReal, ← mellinH1_ofReal]
    push_cast
    ring
  have hswap : ∑ η : MulChar K ℂ, Paley.mellinSignedSum K hq (η * chiC K) * η u =
      ∑ η : MulChar K ℂ, Paley.mellinSignedSum K hq η * η u := by
    refine Fintype.sum_equiv (Equiv.mulRight (chiC K)) _ _ fun η => ?_
    simp only [Equiv.coe_mulRight, MulChar.mul_apply, hχu, mul_one]
  have hq0 : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [charKernelC, Matrix.of_apply]
  simp_rw [hphi, div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hswap, sum_mellinSignedSum_mul_apply hq u hu0, signedPairKernel_eq hq]
  by_cases hxy : x = y
  · rw [ite_eq_left (hiff.mpr hxy), ite_eq_left hxy]
    simp
  · rw [ite_eq_right (fun h => hxy (hiff.mp h)), ite_eq_right hxy, signedWeight, cubicSum]
    push_cast
    field_simp [card_sub_one_ne_zero]
    ring

/-- The Mellin operator of `Φ_{1,0}` is twice the signed pair kernel, exactly. -/
theorem charKernel_phiMult_one_zero (hq : Fintype.card K % 4 = 1) :
    charKernel (phiMult hq 1 0) = (2 : ℝ) • Quartet.signedPairKernel K := by
  ext x y
  rw [charKernel, Matrix.of_apply, charKernelC_phiMult_one_zero hq x y, Complex.ofReal_re,
    Matrix.smul_apply, smul_eq_mul]

/-- Exact identification of the character-diagonal `Φ_{1,0}` with the pair-kernel generator
`sineCornerPhi10` of `Row5SineSpaceModel` (`paper.tex:1260`). -/
theorem sineCornerMellinPhi_one_zero (hq : Fintype.card K % 4 = 1) :
    sineCornerMellinPhi K hq 1 0 = sineCornerPhi10 K hq := by
  apply SineCorner.ext
  rw [sineCornerMellinPhi, sineCornerMellin_val, charKernel_phiMult_one_zero, Matrix.mul_smul,
    Matrix.smul_mul]
  rfl

end PairKernel

/-! ## Prime sine corner: generators, products and trace marginals -/

section PrimeSineCornerPhi

variable (p : ℕ) [Fact p.Prime]

theorem card_zmod_mod_four (hp : p % 4 = 1) : Fintype.card (ZMod p) % 4 = 1 := by
  simpa [ZMod.card] using hp

/-- `Φ_{a,b}(h₀, h₁)` in `PrimeSineCorner p hp` (`paper.tex:1306-1314`). -/
def sineCornerPhi (hp : p % 4 = 1) (a b : ℕ) : PrimeSineCorner p hp :=
  sineCornerMellinPhi (ZMod p) (card_zmod_mod_four p hp) a b

/-- The first-lift Mellin generator `h₀` in `PrimeSineCorner p hp`. -/
def primeSineCornerH0 (hp : p % 4 = 1) : PrimeSineCorner p hp :=
  sineCornerH0 (ZMod p) (card_zmod_mod_four p hp)

/-- The second-lift Mellin generator `h₁` in `PrimeSineCorner p hp`. -/
def primeSineCornerH1 (hp : p % 4 = 1) : PrimeSineCorner p hp :=
  sineCornerH1 (ZMod p) (card_zmod_mod_four p hp)

theorem primeSineCornerH0_mul_H1 (hp : p % 4 = 1) :
    primeSineCornerH0 p hp * primeSineCornerH1 p hp =
      primeSineCornerH1 p hp * primeSineCornerH0 p hp :=
  sineCornerH0_mul_sineCornerH1 _

theorem primeSineCornerH0_eq_H1 (hp : p % 4 = 1) :
    primeSineCornerH0 p hp = primeSineCornerH1 p hp :=
  sineCornerH0_eq_sineCornerH1 _

theorem primeSineCornerH0_eq_two_smul_phi (hp : p % 4 = 1) :
    primeSineCornerH0 p hp = (2 : ℝ) • sineCornerPhi p hp 1 0 :=
  sineCornerH0_eq_two_smul_phi _

theorem sineCornerPhi_zero_zero (hp : p % 4 = 1) : sineCornerPhi p hp 0 0 = 1 :=
  sineCornerMellinPhi_zero_zero _

theorem sineCornerPhi_one_zero (hp : p % 4 = 1) :
    sineCornerPhi p hp 1 0 = primeSineCornerPhi10 p hp :=
  sineCornerMellinPhi_one_zero _

theorem sineCornerPhi_mul (hp : p % 4 = 1) (a b c d : ℕ) :
    sineCornerPhi p hp a b * sineCornerPhi p hp c d =
      evalLin (fun t : ℕ × ℕ => sineCornerPhi p hp t.1 t.2) (symChebMulTerms (a, b) (c, d)) :=
  sineCornerMellinPhi_mul _ a b c d

theorem sineCornerPhi_comm (hp : p % 4 = 1) (a b c d : ℕ) :
    sineCornerPhi p hp a b * sineCornerPhi p hp c d =
      sineCornerPhi p hp c d * sineCornerPhi p hp a b :=
  sineCornerMellinPhi_comm _ a b c d

omit [Fact p.Prime] in
theorem evalLin_map_melWord {A : Type*} [AddCommMonoid A] [Module ℝ A] (g : MelWord → A)
    (j : ℕ) (L : List (ℝ × (ℕ × ℕ))) :
    evalLin g (L.map fun t => (t.1, (j, t.2))) = evalLin (fun t => g (j, t)) L := by
  induction L with
  | nil => rfl
  | cons t L ih => rw [List.map_cons, evalLin_cons, evalLin_cons, ih]

/-- The product of two Mellin generators follows the Mellin-side rule `melWordMul` of
`row5SymbolicSystem` on `T₀(s) Φ_{a,b}` words. -/
theorem sineCornerPhi_mul_melWordMul (hp : p % 4 = 1) (a b c d : ℕ) :
    sineCornerPhi p hp a b * sineCornerPhi p hp c d =
      evalLin (fun g : MelWord => sineCornerPhi p hp g.2.1 g.2.2)
        (melWordMul (0, (a, b)) (0, (c, d))) := by
  rw [melWordMul, evalLin_bindCombo]
  simp only [evalLin_map_melWord]
  rw [← sineCornerPhi_mul]
  simp only [chebBaseMul, evalLin_cons, evalLin_nil, add_zero]
  rw [← add_smul]
  norm_num

/-- Exact trace-marginal identity: the normalized trace of a sine-corner Mellin element is the
average of its multiplier over the admissible characters `η⁴ ≠ 1`. -/
theorem sineCornerTrace_sineCornerMellin (hp : p % 4 = 1) (F : MulChar (ZMod p) ℂ → ℝ) :
    sineCornerTrace p hp (sineCornerMellin (ZMod p) (card_zmod_mod_four p hp) F) =
      ((admChars (ZMod p)).card : ℝ)⁻¹ * ∑ η ∈ admChars (ZMod p), F η := by
  change (sineCornerMellin (ZMod p) (card_zmod_mod_four p hp) F).val.trace /
    ((Spectral.localSet (ZMod p)).card : ℝ) = _
  rw [trace_sineCornerMellin_val, card_localSet_eq_card_admChars (card_zmod_mod_four p hp),
    mul_div_mul_left _ _ (by norm_num : (1 / 4 : ℝ) ≠ 0), div_eq_inv_mul]

theorem sineCornerTrace_sineCornerPhi (hp : p % 4 = 1) (a b : ℕ) :
    sineCornerTrace p hp (sineCornerPhi p hp a b) =
      ((admChars (ZMod p)).card : ℝ)⁻¹ *
        ∑ η ∈ admChars (ZMod p), phiMult (card_zmod_mod_four p hp) a b η :=
  sineCornerTrace_sineCornerMellin p hp _

end PrimeSineCornerPhi

section TraceBounds

theorem chebUHalf_ofReal (n : ℕ) (x : ℝ) :
    ((chebUHalf n x : ℝ) : ℂ) = (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval ((x : ℂ) / 2) := by
  rw [chebUHalf, ← Polynomial.Chebyshev.map_U Complex.ofRealHom, Polynomial.eval_map,
    show (x : ℂ) / 2 = Complex.ofRealHom (x / 2) by simp, Polynomial.eval₂_at_apply]
  rfl

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The Mellin multiplier of `Φ_{a,b}` in terms of the complex Chebyshev values of
`Mellin.MellinMarginalStmt`. -/
theorem ofReal_phiMult (hq : Fintype.card K % 4 = 1) (a b : ℕ) (η : MulChar K ℂ) :
    ((phiMult hq a b η : ℝ) : ℂ) = (2 * (((a : ℂ) + 1) * ((b : ℂ) + 1)))⁻¹ *
      ((Polynomial.Chebyshev.U ℂ (a : ℤ)).eval (Paley.mellinSignedSum K hq η / 2) *
          (Polynomial.Chebyshev.U ℂ (b : ℤ)).eval
            (Paley.mellinSignedSum K hq (η * chiC K) / 2) +
        (Polynomial.Chebyshev.U ℂ (b : ℤ)).eval (Paley.mellinSignedSum K hq η / 2) *
          (Polynomial.Chebyshev.U ℂ (a : ℤ)).eval
            (Paley.mellinSignedSum K hq (η * chiC K) / 2)) := by
  rw [phiMult, symChebBasis, ← mellinH0_ofReal, ← mellinH1_ofReal, ← chebUHalf_ofReal,
    ← chebUHalf_ofReal, ← chebUHalf_ofReal, ← chebUHalf_ofReal]
  push_cast
  ring

/-- Reduction of a `Φ_{a,b}` trace bound to bounds on the two ordered marginals. -/
theorem abs_mean_phiMult_le (hq : Fintype.card K % 4 = 1) (a b : ℕ) (B : ℝ)
    (hab : ‖((admChars K).card : ℂ)⁻¹ * ∑ η ∈ admChars K,
      (Polynomial.Chebyshev.U ℂ (a : ℤ)).eval (Paley.mellinSignedSum K hq η / 2) *
        (Polynomial.Chebyshev.U ℂ (b : ℤ)).eval
          (Paley.mellinSignedSum K hq (η * chiC K) / 2)‖ ≤ B)
    (hba : ‖((admChars K).card : ℂ)⁻¹ * ∑ η ∈ admChars K,
      (Polynomial.Chebyshev.U ℂ (b : ℤ)).eval (Paley.mellinSignedSum K hq η / 2) *
        (Polynomial.Chebyshev.U ℂ (a : ℤ)).eval
          (Paley.mellinSignedSum K hq (η * chiC K) / 2)‖ ≤ B) :
    |((admChars K).card : ℝ)⁻¹ * ∑ η ∈ admChars K, phiMult hq a b η| ≤
      B / (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by
  set N : ℕ := (admChars K).card
  have hD : (0 : ℝ) < ((a : ℝ) + 1) * ((b : ℝ) + 1) := by positivity
  have hcast : ((((N : ℝ)⁻¹ * ∑ η ∈ admChars K, phiMult hq a b η) : ℝ) : ℂ) =
      (2 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) : ℝ)⁻¹ *
        ((N : ℂ)⁻¹ * ∑ η ∈ admChars K,
          (Polynomial.Chebyshev.U ℂ (a : ℤ)).eval (Paley.mellinSignedSum K hq η / 2) *
            (Polynomial.Chebyshev.U ℂ (b : ℤ)).eval
              (Paley.mellinSignedSum K hq (η * chiC K) / 2) +
        (N : ℂ)⁻¹ * ∑ η ∈ admChars K,
          (Polynomial.Chebyshev.U ℂ (b : ℤ)).eval (Paley.mellinSignedSum K hq η / 2) *
            (Polynomial.Chebyshev.U ℂ (a : ℤ)).eval
              (Paley.mellinSignedSum K hq (η * chiC K) / 2)) := by
    push_cast
    simp_rw [ofReal_phiMult hq a b, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc (2 * (((a : ℝ) + 1) * ((b : ℝ) + 1)))⁻¹ * ‖_ + _‖ ≤
        (2 * (((a : ℝ) + 1) * ((b : ℝ) + 1)))⁻¹ * (B + B) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hab hba)) (by positivity)
    _ = B / (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by field_simp; ring

end TraceBounds

/-! ## Marginal bounds for `Φ_{a,b}` traces -/

section MarginalBounds

theorem sineCornerTrace_sineCornerPhi_of_not_nonempty (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (a b : ℕ) (h : ¬ (admChars (ZMod p)).Nonempty) :
    sineCornerTrace p hp (sineCornerPhi p hp a b) = 0 := by
  rw [sineCornerTrace_sineCornerPhi, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty,
    mul_zero]

/-- Direct trace-marginal theorem from `lem:marginal` (`Mellin.MellinMarginalStmt`): for every
`(a, b) ≠ (0, 0)`, `|τ_p(Φ_{a,b})| ≤ C (1 + a (a + 2) + b (b + 2)) / √p` uniformly in `p`. -/
theorem abs_sineCornerTrace_sineCornerPhi_le_of_marginal
    (hmarg : Paley.Mellin.MellinMarginalStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (a b : ℕ), (a ≠ 0 ∨ b ≠ 0) →
      |sineCornerTrace p hp (sineCornerPhi p hp a b)| ≤
        C * (1 + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) / Real.sqrt p := by
  obtain ⟨C, hC, hall⟩ := hmarg
  refine ⟨C, hC, fun p _ hp a b hab => ?_⟩
  have hq := card_zmod_mod_four p hp
  by_cases hne : (admChars (ZMod p)).Nonempty
  · have h1 := hall (ZMod p) hq hne a b 0 (by tauto)
    have h2 := hall (ZMod p) hq hne b a 0 (by tauto)
    simp only [zpow_zero, mul_one, Int.cast_zero, abs_zero, add_zero, ZMod.card] at h1 h2
    rw [sineCornerTrace_sineCornerPhi]
    refine (abs_mean_phiMult_le hq a b _ h1 (h2.trans_eq (by ring))).trans_eq ?_
    field_simp
  · rw [sineCornerTrace_sineCornerPhi_of_not_nonempty p hp a b hne, abs_zero]
    exact div_nonneg (mul_nonneg hC.le (by positivity)) (Real.sqrt_nonneg _)

/-- Unconditional trace-marginal theorem for `a + b ≤ 2`, i.e.
`(a, b) ∈ {(1, 0), (0, 1), (2, 0), (0, 2), (1, 1)}`, from the unconditional low-degree marginal
`Arithmetic.MellinMultConv.norm_admissible_marginal_mixed_low`. -/
theorem abs_sineCornerTrace_sineCornerPhi_le_low (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (a b : ℕ) (hab2 : a + b ≤ 2) (hab : a ≠ 0 ∨ b ≠ 0) :
    |sineCornerTrace p hp (sineCornerPhi p hp a b)| ≤
      24 * (1 + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) / Real.sqrt p := by
  have hq := card_zmod_mod_four p hp
  by_cases hne : (admChars (ZMod p)).Nonempty
  · have hl : ∀ m n : ℕ, m + n ≤ 2 → m + n ≤ 1 ∨ (m + n = 2 ∧ (0 : ℤ).natAbs ≤ 1) ∨
        Real.sqrt (Fintype.card (ZMod p)) ≤
          24 * (1 + |((0 : ℤ) : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) := by
      intro m n hmn
      rcases Nat.lt_or_ge (m + n) 2 with h | h
      · left; omega
      · right; left; exact ⟨by omega, by simp⟩
    have h1 := Paley.Arithmetic.MellinMultConv.norm_admissible_marginal_mixed_low
      (K := ZMod p) hq a b 0 (by tauto) (hl a b hab2) hne
    have h2 := Paley.Arithmetic.MellinMultConv.norm_admissible_marginal_mixed_low
      (K := ZMod p) hq b a 0 (by tauto) (hl b a (by omega)) hne
    simp only [zpow_zero, mul_one, Int.cast_zero, abs_zero, add_zero, ZMod.card] at h1 h2
    rw [sineCornerTrace_sineCornerPhi]
    refine (abs_mean_phiMult_le hq a b _ h1 (h2.trans_eq (by ring))).trans_eq ?_
    field_simp
  · rw [sineCornerTrace_sineCornerPhi_of_not_nonempty p hp a b hne, abs_zero]
    positivity

end MarginalBounds

/-! ## Closed-form Chebyshev expansion of multi-`P` chains on `quartetSymModel` -/

section TreeSpine

open Paley.Tree Paley.Tree.Realization

/-- The twelve alternating words of `pairAvg(T_j(s)) = (1/6) ∑_i T_j((S_{a_i} + S_{b_i}) / 2)`,
each with weight `1 / 12` (`paper.tex:1229-1241`). -/
def pairAvgWords (j : ℕ) : List (ℝ × List (Fin 4)) :=
  (List.finRange 6).flatMap fun i =>
    [((1 / 12 : ℝ), altWordList (pairOf i).1 (pairOf i).2 j),
      ((1 / 12 : ℝ), altWordList (pairOf i).2 (pairOf i).1 j)]

/-- Product of two formal combinations of tree strings. -/
def wordsMul (L M : List (ℝ × List (Fin 4))) : List (ℝ × List (Fin 4)) :=
  L.flatMap fun t => M.map fun u => (t.1 * u.1, t.2 ++ u.2)

/-- Expansion of `∏_i pairAvg(T_{j_i}(s))` into tree strings. -/
def pairAvgProdWords : List ℕ → List (ℝ × List (Fin 4))
  | [] => [(1, [])]
  | j :: l => wordsMul (pairAvgWords j) (pairAvgProdWords l)

/-- Spine coefficient of a reduced word: `1` on the two alternating `0`/`1` words of its length
and `0` otherwise, so that `wordSymbol w = spineCoeff w • T_{|w|}`. -/
def spineCoeff (w : FreeFourInv) : ℝ :=
  if w = altWord (by decide : (0 : Fin 4) ≠ 1) w.val.length ∨
      w = altWord (by decide : (1 : Fin 4) ≠ 0) w.val.length then 1 else 0

/-- Exact closed-form Chebyshev-`T` expansion of the inner deterministic expectation
`E(P T_{j₁}(s) P ⋯ P T_{j_k}(s) P) = (1/6) spineExpect(∏_i pairAvg(T_{j_i}))`: each of the
`12^k` choices of pairs and orientations contributes `(1/6) 12^{-k} T_{|w|}` when the reduced
concatenated word `w` is an alternating `0`/`1` word, and nothing otherwise. -/
def detInnerExp (l : List ℕ) : List (ℝ × ℕ) :=
  (pairAvgProdWords l).map fun t =>
    ((1 / 6 : ℝ) * t.1 * spineCoeff (rightMulList rootWord t.2),
      (rightMulList rootWord t.2).val.length)

theorem stringOp_append (l₁ l₂ : List (Fin 4)) :
    stringOp (l₁ ++ l₂) = stringOp l₁ * stringOp l₂ := by
  induction l₁ with
  | nil => rw [List.nil_append, stringOp, one_mul]
  | cons c l ih => rw [List.cons_append, stringOp, stringOp, ih, mul_assoc]

theorem wordSymbol_eq_spineCoeff (w : FreeFourInv) :
    wordSymbol w = spineCoeff w • chebT w.val.length := by
  unfold wordSymbol spineCoeff
  by_cases h : w = altWord (by decide : (0 : Fin 4) ≠ 1) w.val.length ∨
      w = altWord (by decide : (1 : Fin 4) ≠ 0) w.val.length
  · rw [ite_eq_left h, ite_eq_left h, one_smul]
  · rw [ite_eq_right h, ite_eq_right h, zero_smul]

theorem pairFuncCalc_chebT_eq {a b : Fin 4} (hab : a ≠ b) (n : ℕ) :
    pairFuncCalc a b hab (chebT n) =
      (1 / 2 : ℝ) • (stringOp (altWordList a b n) + stringOp (altWordList b a n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show chebT 0 = 1 from rfl, map_one, altWordList, altWordList, stringOp, smul_add,
      ← add_smul]
    norm_num
  · refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun w => ?_
    rw [pairFuncCalc_chebT, Paley.Tree.chebPairOp_eq_half_alt a b n hn,
      _root_.smul_apply, _root_.add_apply, lp.coeFn_smul, lp.coeFn_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, stringOp_apply, stringOp_apply]
    change (x (rightMulList w (altWordList a b n)) + x (rightMulList w (altWordList b a n))) / 2 =
      _
    ring

theorem evalLin_flatMap {α β A : Type*} [AddCommMonoid A] [Module ℝ A] (f : β → A)
    (L : List α) (g : α → List (ℝ × β)) :
    evalLin f (L.flatMap g) = (L.map fun a => evalLin f (g a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, evalLin_append, ih, List.map_cons, List.sum_cons]

theorem quartetPairAvg_chebT (j : ℕ) :
    quartetPairAvg (chebT j) = evalLin stringOp (pairAvgWords j) := by
  rw [pairAvgWords, evalLin_flatMap, ← Fin.sum_univ_def, quartetPairAvg, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairAt, pairFuncCalc_chebT_eq, smul_smul, evalLin_cons, evalLin_cons, evalLin_nil,
    add_zero, smul_add]
  norm_num

theorem smul_mul_smul_treeOp (a b : ℝ) (x y : TreeH →L[ℝ] TreeH) :
    (a • x) * (b • y) = (a * b) • (x * y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [mul_apply_eq_comp, _root_.smul_apply, map_smul, smul_smul, mul_comm a b]

theorem evalLin_stringOp_map (t : ℝ × List (Fin 4)) (M : List (ℝ × List (Fin 4))) :
    evalLin stringOp (M.map fun u => (t.1 * u.1, t.2 ++ u.2)) =
      (t.1 • stringOp t.2) * evalLin stringOp M := by
  induction M with
  | nil => simp
  | cons u M ih =>
    rw [List.map_cons, evalLin_cons, evalLin_cons, ih, mul_add, stringOp_append,
      smul_mul_smul_treeOp]

theorem evalLin_wordsMul (L M : List (ℝ × List (Fin 4))) :
    evalLin stringOp (wordsMul L M) = evalLin stringOp L * evalLin stringOp M := by
  induction L with
  | nil => simp [wordsMul]
  | cons t L ih =>
    rw [wordsMul, List.flatMap_cons, evalLin_append, evalLin_stringOp_map, ← wordsMul, ih,
      evalLin_cons, add_mul]

theorem quartetPairAvgProd_map_chebT (l : List ℕ) :
    quartetPairAvgProd (l.map chebT) = evalLin stringOp (pairAvgProdWords l) := by
  induction l with
  | nil => simp [quartetPairAvgProd, pairAvgProdWords, stringOp]
  | cons j l ih =>
    rw [List.map_cons, quartetPairAvgProd, ih, quartetPairAvg_chebT, pairAvgProdWords,
      evalLin_wordsMul]

/-- A tree string as an element of the reduced tree algebra. -/
def stringElt (w : List (Fin 4)) : reducedTreeAlg := ⟨stringOp w, string_mem w⟩

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search for the module and scalar-tower structures on the tree operator algebra
-- `reducedTreeAlg` exceeds the default budget in this import closure.
theorem val_evalLin_stringElt (L : List (ℝ × List (Fin 4))) :
    (evalLin stringElt L).val = evalLin stringOp L := by
  induction L with
  | nil => rfl
  | cons t L ih => rw [evalLin_cons, evalLin_cons, Subalgebra.coe_add, Subalgebra.coe_smul, ih]; rfl

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search for the module and scalar-tower structures on the tree operator algebra
-- `reducedTreeAlg` exceeds the default budget in this import closure.
theorem spineExpect_evalLin (L : List (ℝ × List (Fin 4))) :
    spineExpect (evalLin stringElt L) =
      evalLin (fun w => wordSymbol (rightMulList rootWord w)) L := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [evalLin_cons, evalLin_cons, map_add, map_smul, ih]
    congr 2
    exact spineExpect_eq (stringElt t.2) (string_spineForm t.2)

theorem evalLin_chebT_detInnerExp (l : List ℕ) :
    evalLin chebT (detInnerExp l) = (1 / 6 : ℝ) •
      evalLin (fun w => wordSymbol (rightMulList rootWord w)) (pairAvgProdWords l) := by
  rw [detInnerExp]
  induction pairAvgProdWords l with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, evalLin_cons, evalLin_cons, ih, smul_add, wordSymbol_eq_spineCoeff,
      smul_smul, smul_smul]

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search for the module and scalar-tower structures on the tree operator algebra
-- `reducedTreeAlg` exceeds the default budget in this import closure.
/-- Exact closed form of every multi-`P` chain expectation on `quartetSymModel`:
`E(P T_{j₁}(s) P ⋯ P T_{j_k}(s) P) = ∑_{(c, d) ∈ detInnerExp l} c T_d(s)`. -/
theorem quartetSymE_multi_P_eq_evalChebT (l : List ℕ) :
    quartetSymModel.E (quartetSymChain (l.map chebT)) = evalLin chebT (detInnerExp l) := by
  have hT : (⟨quartetPairAvgProd (l.map chebT), quartetPairAvgProd_mem _⟩ : reducedTreeAlg) =
      evalLin stringElt (pairAvgProdWords l) :=
    Subtype.ext ((quartetPairAvgProd_map_chebT l).trans (val_evalLin_stringElt _).symm)
  rw [quartetSym_multi_P_lift, hT, spineExpect_evalLin, evalLin_chebT_detInnerExp]

/-- On one-letter lists the closed form recovers `quartetSymE_P_chebT_P`. -/
theorem evalLin_chebT_detInnerExp_singleton (k : ℕ) :
    evalLin chebT (detInnerExp [k]) =
      (if k = 0 then (1 / 6 : ℝ) else if k = 1 then (1 / 12 : ℝ) else (1 / 36 : ℝ)) •
        chebT k := by
  rw [← quartetSymE_multi_P_eq_evalChebT, ← quartetSymE_P_chebT_P k]
  rfl

theorem length_rightMulList_le (w : FreeFourInv) (cs : List (Fin 4)) :
    (rightMulList w cs).val.length ≤ w.val.length + cs.length := by
  induction cs generalizing w with
  | nil => simp [rightMulList]
  | cons c cs ih =>
    rw [rightMulList_cons]
    refine (ih _).trans ?_
    have h : (rightMul w c).val.length ≤ w.val.length + 1 := by
      unfold rightMul
      by_cases hl : w.val.getLast? = some c
      · simp only [hl, ↓reduceDIte, List.length_dropLast]
        omega
      · simp only [hl, ↓reduceDIte, List.length_append, List.length_singleton, le_refl]
    simp only [List.length_cons]
    omega

theorem length_of_mem_pairAvgWords {j : ℕ} {t : ℝ × List (Fin 4)} (ht : t ∈ pairAvgWords j) :
    t.2.length = j := by
  simp only [pairAvgWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨i, _, rfl | rfl⟩ := ht <;> exact altWordList_length _ _ _

theorem length_of_mem_pairAvgProdWords (l : List ℕ) (t : ℝ × List (Fin 4))
    (ht : t ∈ pairAvgProdWords l) : t.2.length = l.sum := by
  induction l generalizing t with
  | nil =>
    simp only [pairAvgProdWords, List.mem_singleton] at ht
    subst ht
    rfl
  | cons j l ih =>
    simp only [pairAvgProdWords, wordsMul, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨u, hu, v, hv, rfl⟩ := ht
    rw [List.length_append, length_of_mem_pairAvgWords hu, ih v hv, List.sum_cons]

/-- Exact degree bound: every Chebyshev degree in `detInnerExp l` is at most `l.sum`. -/
theorem detInnerExp_deg (l : List ℕ) (t : ℝ × ℕ) (ht : t ∈ detInnerExp l) : t.2 ≤ l.sum := by
  rw [detInnerExp, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have h := length_rightMulList_le rootWord u.2
  simp only [rootWord, List.length_nil, zero_add] at h
  exact h.trans (length_of_mem_pairAvgProdWords l u hu).le

theorem l1Weight_map_le {α β : Type*} (L : List (ℝ × α)) (φ : ℝ × α → ℝ × β) (c : ℝ)
    (h : ∀ t ∈ L, |(φ t).1| ≤ c * |t.1|) : l1Weight (L.map φ) ≤ c * l1Weight L := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, l1Weight_cons, l1Weight_cons, mul_add]
    exact add_le_add (h t List.mem_cons_self)
      (ih fun u hu => h u (List.mem_cons_of_mem t hu))

theorem l1Weight_wordsMul (L M : List (ℝ × List (Fin 4))) :
    l1Weight (wordsMul L M) = l1Weight L * l1Weight M := by
  induction L with
  | nil => simp [wordsMul]
  | cons t L ih =>
    rw [wordsMul, List.flatMap_cons, l1Weight_append, ← wordsMul, ih, l1Weight_cons, add_mul]
    congr 1
    clear ih
    induction M with
    | nil => simp
    | cons u M ihM => rw [List.map_cons, l1Weight_cons, l1Weight_cons, ihM, abs_mul, mul_add]

theorem l1Weight_pairAvgWords (j : ℕ) : l1Weight (pairAvgWords j) = 1 := by
  simp [pairAvgWords, l1Weight, List.finRange_succ]
  norm_num

theorem l1Weight_pairAvgProdWords (l : List ℕ) : l1Weight (pairAvgProdWords l) = 1 := by
  induction l with
  | nil => simp [pairAvgProdWords]
  | cons j l ih => rw [pairAvgProdWords, l1Weight_wordsMul, ih, l1Weight_pairAvgWords, one_mul]

/-- Exact `ℓ¹` contraction: the coefficients of `detInnerExp l` have absolute sum at most
`1 / 6`, hence at most `1`. -/
theorem detInnerExp_l1_le_sixth (l : List ℕ) : l1Weight (detInnerExp l) ≤ 1 / 6 := by
  rw [detInnerExp]
  refine (l1Weight_map_le _ _ (1 / 6) fun t _ => ?_).trans_eq
    (by rw [l1Weight_pairAvgProdWords, mul_one])
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  have hc : |spineCoeff (rightMulList rootWord t.2)| ≤ 1 := by
    unfold spineCoeff; split_ifs <;> simp
  nlinarith [abs_nonneg t.1, abs_nonneg (spineCoeff (rightMulList rootWord t.2))]

theorem detInnerExp_l1 (l : List ℕ) : l1Weight (detInnerExp l) ≤ 1 :=
  (detInnerExp_l1_le_sixth l).trans (by norm_num)

/-- The Row 5 symbolic system with the true `s`-dependent deterministic inner rule
`detInnerExp` in place of the collapsed `s = 1` rule `constSixthInnerExp`. -/
abbrev row5TrueSymbolicSystem : SymbolicAmalgSystem :=
  row5SymbolicSystem detInnerExp detInnerExp_l1
    (fun mid t ht => (detInnerExp_deg mid t ht).trans (by omega))

end TreeSpine

/-! ## Soundness of the true deterministic rule on `quartetSymModel` -/

section TrueDetRule

/-- The Chebyshev-I product rule for the base functions `chebT` on `[-1, 1]`. -/
theorem chebT_mul_chebT (j k : ℕ) : chebT j * chebT k = evalLin chebT (chebBaseMul j k) := by
  ext i
  simp only [chebBaseMul, evalLin_cons, evalLin_nil, add_zero, _root_.add_apply,
    _root_.smul_apply, _root_.mul_apply, chebT_apply, smul_eq_mul]
  have hθ : 0 ≤ Real.arccos i := Real.arccos_nonneg _
  have habs : ((absDiff j k : ℕ) : ℝ) * Real.arccos i = |((j : ℝ) - k) * Real.arccos i| := by
    rw [abs_mul, abs_of_nonneg hθ]
    congr 1
    unfold absDiff
    rcases le_total j k with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by
        have : (j : ℝ) ≤ k := by exact_mod_cast h
        linarith)]
      ring
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by
        have : (k : ℝ) ≤ j := by exact_mod_cast h
        linarith)]
  rw [habs, Real.cos_abs]
  push_cast
  rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
  ring

theorem evalLin_chebT_detExpOfInner (innerExp : List ℕ → List (ℝ × ℕ)) (w : DetWord) :
    evalLin chebT (detExpOfInner innerExp w) =
      match splitInitLast w.2 with
      | none => chebT w.1
      | some (mid, last) => chebT w.1 * chebT last * evalLin chebT (innerExp mid) := by
  unfold detExpOfInner
  cases splitInitLast w.2 with
  | none => simp [evalLin]
  | some p =>
    dsimp only
    rcases p with ⟨mid, last⟩
    rw [evalLin_bindCombo]
    have hstep : ∀ a ∈ chebBaseMul w.1 last,
        evalLin chebT (bindCombo (innerExp mid) fun b => chebBaseMul a.2 b) =
          chebT a.2 * evalLin chebT (innerExp mid) := fun a _ => by
      rw [evalLin_bindCombo, evalLin_mul_left]
      exact evalLin_congr fun b _ => (chebT_mul_chebT a.2 b.2).symm
    rw [evalLin_congr (g := fun a => chebT a * evalLin chebT (innerExp mid)) hstep,
      ← evalLin_mul_right, ← chebT_mul_chebT]

theorem evalDetTail_append' {A : Type*} [Ring A] [Algebra ℝ A] (s P : A) (u v : List ℕ) :
    evalDetTail s P (u ++ v) = evalDetTail s P u * evalDetTail s P v := by
  induction u with
  | nil => simp [evalDetTail]
  | cons j rest ih => simp [evalDetTail, ih, mul_assoc]

theorem evalDetTail_mul_projection_quartetSym (mid : List ℕ) :
    evalDetTail (baseEmbed quartetSymModel baseCoord) quartetSymModel.projection mid *
        quartetSymModel.projection = quartetSymChain (mid.map chebT) := by
  induction mid with
  | nil => simp [evalDetTail, quartetSymChain]
  | cons j rest ih =>
    rw [evalDetTail, List.map_cons, quartetSymChain, mul_assoc, ih,
      evalChebT_baseEmbed_quartetSym]

/-- Soundness of `row5TrueSymbolicSystem` on the deterministic side: for every deterministic word
`T_{j₀}(s) P T_{j₁}(s) ⋯ P T_{j_k}(s)`, the conditional expectation in `quartetSymModel` equals the
true symbolic rule `detExpOfInner detInnerExp`. -/
theorem quartetSymE_evalDetWord_eq_detExpOfInner (w : DetWord) :
    quartetSymModel.E
        (evalDetWord (baseEmbed quartetSymModel baseCoord) quartetSymModel.projection w) =
      evalLin chebT (detExpOfInner detInnerExp w) := by
  rw [evalLin_chebT_detExpOfInner]
  rcases w with ⟨j₀, js⟩
  dsimp only
  cases hsp : splitInitLast js with
  | none =>
    have hnil : js = [] := (splitInitLast_none_iff js).mp hsp
    subst hnil
    simp only [evalDetWord, evalDetTail, mul_one, evalChebT_baseEmbed_quartetSym]
    exact baseEmbed_retract _ _
  | some p =>
    rcases p with ⟨mid, last⟩
    dsimp only
    have hsplit : js = mid ++ [last] := splitInitLast_some js mid last hsp
    have hw : evalDetWord (baseEmbed quartetSymModel baseCoord) quartetSymModel.projection
          (j₀, js) =
        baseEmbed quartetSymModel (chebT j₀) * quartetSymChain (mid.map chebT) *
          baseEmbed quartetSymModel (chebT last) := by
      rw [hsplit, evalDetWord, evalDetTail_append', ← evalDetTail_mul_projection_quartetSym]
      simp only [evalDetTail, evalChebT_baseEmbed_quartetSym, mul_one, mul_assoc]
    have hbi := quartetSymModel.bimodule (chebT j₀) (quartetSymChain (mid.map chebT))
      (chebT last)
    change quartetSymModel.E (baseEmbed quartetSymModel (chebT j₀) * _ *
        baseEmbed quartetSymModel (chebT last)) = _ at hbi
    rw [hw, hbi, quartetSymE_multi_P_eq_evalChebT, mul_right_comm]

end TrueDetRule

end Paley.FreeProb.Row5SineDiagonalization
