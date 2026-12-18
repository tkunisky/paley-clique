/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5TwoUCollapse
import all Paley.Arithmetic.TameEulerChar
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import Paley.Arithmetic.LegendreSymPowerIrred
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.SheafSemicontinuity
import Mathlib.Tactic

/-!
# Shifted Legendre sums in two-step conference gaps

The inversion gap has a kernel depending only on the product of its arguments.
On multiplicative diagonals this product runs through a translate of the squares.
Inverting the summation variable gives a polynomial parameter for the Legendre sheaf.

The key estimate is `abs_sum_shifted_cubic_le`. We twist the pullback by a quadratic
character. If the geometric coinvariants vanish, the compactly supported Euler
characteristic bounds the dimension in degree one. Otherwise a common Frobenius
eigenvalue and a fixed determinant force the trace to be constant at rational points.
Two opposite traces then force this constant to vanish. We find such a pair by reflecting
the variable and applying the quadratic character bound to the product of the weights.

`IsTwoUShiftedGap` allows arbitrary outer mask lists. For inversion or the identity,
either list may supply an odd number of factors at one. For permutations moving one,
the left list supplies the shift. The trace estimates allow one or two adjacent
Mellin letters in cyclic order. The separated witness remains in the residual family.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5TwoUShiftedLegendre

open Paley.FreeProb Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed
open Row5TwoUCollapse AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord

section Field

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "χ" => fun z : K => (quadraticChar K z : ℝ)
local notation "q" => (Fintype.card K : ℝ)
local notation "U" => confTorusOp K
local notation "J" => permTorusMat K permRj

/-- The unnormalized cubic sum, including singular parameters. -/
def cubic (a : K) : ℝ := ∑ u : K, χ (u * (u - 1) * (u - a))

private theorem cubic_substitution (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    (∑ z : Kˣ, χ ((x : K) - z) * χ z * χ ((z : K) - y)) =
      χ x * cubic ((y : K) * (x : K)⁻¹) := by
  rw [sum_units_eq_sub (fun z : K => χ ((x : K) - z) * χ z * χ (z - y))]
  have hz : χ 0 = 0 := by simp
  simp only [hz, mul_zero, zero_mul, sub_zero, cubic, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft₀ (x : K) x.ne_zero).symm
  intro z
  obtain ⟨u, rfl⟩ := (Equiv.mulLeft₀ (x : K) x.ne_zero).surjective z
  rw [Equiv.symm_apply_apply]
  change χ ((x : K) - x * u) * χ ((x : K) * u) * χ ((x : K) * u - y) = _
  dsimp only
  rw [Basic.quadraticChar_sub_comm hq, ← mul_sub_one,
    show (x : K) * u - y = x * (u - y * (x : K)⁻¹) by field_simp]
  simp only [map_mul, Int.cast_mul]
  linear_combination χ x * χ u * χ (u - 1) * χ (u - y * (x : K)⁻¹) *
    quadraticChar_mul_self_unit _ x.ne_zero

/-- The entry formula holds also when either index is one. -/
theorem U_d0_U_apply (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    (U * maskMat K true false * U) x y =
      q⁻¹ * χ x * cubic ((y : K) * (x : K)⁻¹) := by
  rw [mul_assoc q⁻¹, ← cubic_substitution hq, Finset.mul_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [maskMat, Matrix.mul_diagonal, confTorusOp_apply hq, confTorusOp_apply hq]
  simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one, one_div]
  rw [show q⁻¹ = (Real.sqrt q)⁻¹ ^ 2 by rw [inv_pow, Real.sq_sqrt (by positivity)]]
  ring

/-- Exact product kernel of the inversion gap. -/
theorem U_Rj_U_apply (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    (U * J * U) x y = q⁻¹ * χ ((x : K) * y) * cubic (((x : K) * y)⁻¹) := by
  rw [Matrix.mul_assoc, permRj_conf_eq hq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  rw [show permRj = permJ from rfl]
  rw [mul_permJ_apply, maskMat, Matrix.mul_diagonal]
  rw [← maskMat, U_d0_U_apply hq]
  simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one,
    Units.val_inv_eq_inv_val, quadraticChar_inv_real _ y.ne_zero, mul_inv_rev,
    map_mul, Int.cast_mul]
  ring

/-- The deterministic block of the single Mellin witness. -/
abbrev shiftedGap : OpenPath :=
  [.det (.mask false true), .det .confStep, .det (.perm permRj), .det .confStep]

theorem diagSum_d1_U_Rj_U (hq : Fintype.card K % 4 = 1) (t : Kˣ) :
    diagSum (evalOpenPath K hq shiftedGap) t =
      q⁻¹ * χ t * ∑ x : Kˣ, χ (1 - (t : K) * x) * cubic ((t : K)⁻¹ * (x : K)⁻¹ ^ 2) := by
  simp only [diagSum, evalOpenPath, evalOpenLetter, evalDetLetter,
    Matrix.mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [maskMat, Matrix.diagonal_mul, ← Matrix.mul_assoc, U_Rj_U_apply hq, Units.val_mul]
  simp only [maskVal, Bool.false_eq_true, ite_false, ite_true, one_mul,
    map_mul, Int.cast_mul, mul_inv_rev]
  rw [show (x : K)⁻¹ * ((x : K)⁻¹ * (t : K)⁻¹) = (t : K)⁻¹ * (x : K)⁻¹ ^ 2 by ring]
  linear_combination q⁻¹ * χ t * χ (1 - (t : K) * x) * cubic ((t : K)⁻¹ * (x : K)⁻¹ ^ 2) *
    quadraticChar_mul_self_unit _ x.ne_zero

end Field

open CategoryTheory AlgebraicGeometry WeilSheaf Polynomial
open QuadraticKummer LegendreSheaf TameCurveBound WeilQuadraticPolyBound
open MellinModTwoEuler NecklaceSealing FiniteField

local notation "E" => PadicAlgCl 2

section Common

variable {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  {Y : Scheme} [Y.Over (Spec (.of k))]
local notation "p" => (Y ↘ Spec (CommRingCat.of k))

variable [QuasiCompact (Y ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [IrreducibleSpace (Y ↘ Spec (.of k)).geometricFiber]

omit [QuasiCompact (Y ↘ Spec (.of k))] in
private theorem line_mono {A D : WeilSheaf k 2 Y} (hA : A.IsLisse) (hD : D.IsLisse)
    (x : Y.finitePoints) (hr : Module.finrank E (A.stalk x).carrier = 1)
    (u : A ⟶ D) (hu : u ≠ 0) : Mono u := by
  have h : ProEtale.IsAdicLisseSheaf A.obj.carrier := hA
  have hi := h.isIrreducibleAdicLocalSystem_of_finrank_eq_one
    ((p).geometricFiberPointOfFinitePoint x) hr
  have he : (carrierFunctor k 2 Y).map u ≠ 0 := by
    rw [← Functor.map_zero (carrierFunctor k 2 Y)]
    exact (carrierFunctor k 2 Y).map_injective.ne hu
  exact (carrierFunctor k 2 Y).mono_of_mono_map (hi.mono_of_ne_zero
    (G := D.obj.carrier) hD u.hom.hom.f he)

omit [QuasiCompact (Y ↘ Spec (.of k))]
    [IrreducibleSpace (Y ↘ Spec (.of k)).geometricFiber] in
private theorem eigen_mono {A G : WeilSheaf k 2 Y} (u : A ⟶ G) [Mono u]
    (x : Y.finitePoints) {a : E} (ha : (A.stalk x).frobeniusEnd.HasEigenvalue a) :
    (G.stalk x).frobeniusEnd.HasEigenvalue a :=
  FrobeniusModule.hasEigenvalue_of_injective _ (stalkAtMap_frobenius _ _ _ u)
    (injective_stalkAtMap _ _ _ u) ha

omit [QuasiCompact (Y ↘ Spec (.of k))] in
private theorem twist_eigen (G : WeilSheaf k 2 Y) (hG : G.IsLisse)
    (b : Eˣ) (u : (adicConstant k 2 Y).constantTwist b ⟶ G) (hu : u ≠ 0)
    (x : Y.finitePoints) (hx : (p).degreeOver x.val = 1) :
    (G.stalk x).frobeniusEnd.HasEigenvalue (b : E) := by
  have hr : Module.finrank E (((adicConstant k 2 Y).constantTwist b).stalk x).carrier = 1 :=
    by
      obtain ⟨e⟩ := (adicConstant k 2 Y).nonempty_equiv_stalk_constantTwist b x
      exact e.toLinearEquiv.finrank_eq.trans (finrank_stalkAt_adicConstant k 2
        ((p).geometricFiberPointOfFinitePoint x)
        _ ((p).geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow x))
  have : Mono u := line_mono ((isLisse_adicConstant k 2 Y).constantTwist (b := b))
    hG x hr u hu
  have := Module.finrank_pos_iff.mp (show 0 < Module.finrank E
    (((adicConstant k 2 Y).constantTwist b).stalk x).carrier by omega)
  obtain ⟨c, hc⟩ := exists_ne (0 : (((adicConstant k 2 Y).constantTwist b).stalk x).carrier)
  have he : (((adicConstant k 2 Y).constantTwist b).stalk x).frobeniusEnd.HasEigenvalue
      (b : E) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := c) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, hc⟩
    have ht := constantTwist_adicConstant_stalk_frobenius b x c
    rw [hx, pow_one] at ht
    exact ht
  exact eigen_mono u x he

private theorem common (F : WeilSheaf k 2 Y) (hF : F.IsLisse)
    (hc : ¬ Subsingleton (F.geometricCoinvariants hF).carrier) :
    ∃ b : E, b ≠ 0 ∧ ∀ x : Y.finitePoints, (p).degreeOver x.val = 1 →
      (F.stalk x).frobeniusEnd.HasEigenvalue b := by
  let G := F.dual hF
  have : Nontrivial G.globalSections.carrier := by
    by_contra! h
    apply hc
    change Subsingleton (Module.Dual E G.globalSections.carrier)
    exact inferInstance
  obtain ⟨β, hβ⟩ := Module.End.exists_eigenvalue G.globalSections.frobeniusEnd
  obtain ⟨a, ha⟩ := hβ.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at ha
  obtain ⟨ha, ha₀⟩ := ha
  have hb : β ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact ha₀ (G.globalSections.frobenius.injective (ha.trans (map_zero _).symm))
  let b := Units.mk0 β hb
  let u := homOfGlobalSection G b a ha
  have hu : u ≠ 0 := homOfGlobalSection_ne_zero G b a ha ha₀
  refine ⟨β⁻¹, inv_ne_zero hb, fun x hx => ?_⟩
  obtain ⟨e⟩ := nonempty_equiv_stalk_dual hF x
  apply FrobeniusModule.hasEigenvalue_inv_of_hasEigenvalue_dual (M := F.stalk x)
  apply e.hasEigenvalue
  exact twist_eigen G hF.dual b u hu x hx

end Common

section Trace

variable {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  {Y : Scheme} [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  (g : Y ⟶ gmScheme k) [g.IsOver (Spec (.of k))]
  (φ : Y ⟶ legendreBase k) [φ.IsOver (Spec (.of k))]

local notation "L" => legendreSheaf k 2
local notation "G" => CategoryTheory.Functor.obj (upperStar φ) (L)
local notation "F" => KatzMC.kummerTwist g (G)
local notation "B" => Spec (CommRingCat.of k)

private theorem twist_trace (z : (Y ↘ B).fieldPoints (galoisExtension k 1))
    {b : E} (hb : b ≠ 0)
    (he : ((F).stalk (finitePointOfFieldPoint z)).frobeniusEnd.HasEigenvalue b) :
    (F).traceFunction 1 z = (b ^ 2 + Nat.card k) / b := by
  let x := finitePointOfFieldPoint z
  let y := finitePointOfFieldPoint (φ.mapFieldPoints _ z)
  have hx : (Y ↘ B).degreeOver x.val = 1 :=
    Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd z)
  have hy : (legendreBase k ↘ B).degreeOver (φ.base x.val) = 1 :=
    Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd (φ.mapFieldPoints _ z))
  let M := quadraticKummerPullback 2 g
  let a := M.traceFunction 1 z
  have ha : a ^ 2 = 1 := by
    rcases kummer_sign g one_ne_zero z with h | h <;> simp [a, M, h]
  have he' : (M.stalk x).frobeniusEnd.HasEigenvalue a := by
    have hr := finrank_stalk_quadraticKummerPullback 2 g x
    have : Nontrivial (M.stalk x).carrier :=
      Module.finrank_pos_iff.mp (by unfold M; rw [hr]; decide)
    obtain ⟨v, hv⟩ := exists_ne (0 : (M.stalk x).carrier)
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, hv⟩
    unfold a
    rw [traceFunction_eq_trace, hx, Nat.div_one, pow_one]
    exact DFunLike.congr_fun
      (LinearMap.eq_trace_smul_id_of_finrank_eq_one hr (M.stalk x).frobeniusEnd) v
  obtain ⟨i⟩ := KatzMC.kummerTwist_involutive g (G)
  obtain ⟨e⟩ := nonempty_equiv_stalk_of_iso i x
  have h := e.hasEigenvalue (hasEigenvalue_stalk_tensorObj
    (isLisse_quadraticKummerPullback 2 g) he' he)
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_frobeniusEnd_stalk_upperStar,
    hx, hy, Nat.div_one, pow_one] at h
  change ((L).stalk y).frobeniusEnd.charpoly.IsRoot (a * b) at h
  let d := Module.finBasisOfFinrankEq E _ (LegendreSymPower.finrank_stalk_legendreSheaf k 2 y)
  rw [← LinearMap.charpoly_toMatrix _ d, Matrix.charpoly_fin_two,
    ← LinearMap.trace_eq_matrix_trace, LinearMap.det_toMatrix,
    LegendreSymIrred.det_frob_legendreSheaf_closed, IsRoot.def] at h
  have hy' : (legendreBase k ↘ B).degreeOver y.val = 1 := hy
  simp only [hy', pow_one, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
    mul_pow, ha, one_mul] at h
  rw [KatzMC.traceFunction_kummerTwist, traceFunction_upperStar, traceFunction_eq_trace
    (legendreSheaf k 2), hy', Nat.div_one, pow_one, eq_div_iff hb]
  change a * LinearMap.trace E _ ((L).stalk y).frobeniusEnd * b = _
  linear_combination -h

end Trace

section Euler

attribute [local instance] extensionFintype extensionDecidableEq

variable {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
local notation "Lₙ" n:max => galoisExtension k n

private def zeros (S : k[X]) (n : ℕ) : Finset (Lₙ n) :=
  Finset.univ.filter fun x => aeval x S = 0

omit [Fact (ringChar k ≠ 2)] in
private theorem stable_zeros {S : k[X]} (hS : S ≠ 0) :
    ∃ d : ℕ, d ≠ 0 ∧ (zeros S d).card ≤ S.natDegree ∧
      ∀ n : ℕ, n ≠ 0 → (zeros S (d * n)).card = (zeros S d).card := by
  classical
  have bound (m : ℕ) : (zeros S m).card ≤ S.natDegree := by
    refine le_trans (Finset.card_le_card (t := (S.map (algebraMap k (Lₙ m))).roots.toFinset)
      ?_) ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le))
    intro a ha
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hS), IsRoot.def, eval_map]
    exact (Finset.mem_filter.mp ha).2
  let A := (Finset.range (S.natDegree + 1)).filter fun r =>
    ∃ m : ℕ, m ≠ 0 ∧ (zeros S m).card = r
  have hm (m : ℕ) (h : m ≠ 0) : (zeros S m).card ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound m)), m, h, rfl⟩
  have hA : A.Nonempty := ⟨_, hm 1 one_ne_zero⟩
  obtain ⟨d, hd, he⟩ := (Finset.mem_filter.mp (A.max'_mem hA)).2
  refine ⟨d, hd, bound d, fun n hn => le_antisymm (he.symm ▸
    Finset.le_max' A _ (hm (d * n) (mul_ne_zero hd hn))) ?_⟩
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := k) (K := Lₙ d) (L := Lₙ (d * n))
    (by rw [finrank_galoisExtension k _ hd, finrank_galoisExtension k _ (mul_ne_zero hd hn)]
        exact dvd_mul_right _ _)
  refine Finset.card_le_card_of_injOn i (fun x hx => ?_) i.injective.injOn
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [aeval_algHom_apply, (Finset.mem_filter.mp hx).2, map_zero]⟩

private def branchSign (S A : k[X]) {n : ℕ} (x u : Lₙ n) : E :=
  signAt (aeval x S * (u * (u - 1) * (u - aeval x A)))

private theorem branch_vanish (S A : k[X]) :
    Vanishes fun n => ∑ x : Lₙ n, ∑ u : Lₙ n, (branchSign S A x u - branchSign S A x u ^ 2) := by
  let a : MvPolynomial (Option Unit) k := MvPolynomial.X none
  let b : MvPolynomial (Option Unit) k := MvPolynomial.X (some ())
  refine (affine_sign (aeval a S * (b * (b - 1) * (b - aeval a A)))).congr ?_
  intro n _
  rw [sum_option]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.funUnique Unit (Lₙ n)) _ _ fun v => ?_
  let r := MvPolynomial.aeval (R := k) (consPoint x v)
  have ha : r a = x := MvPolynomial.aeval_X _ _
  have hb : r b = v () := MvPolynomial.aeval_X _ _
  change signAt (r _) - signAt (r _) ^ 2 = branchSign S A x (v ()) - branchSign S A x (v ()) ^ 2
  simp only [map_mul, map_sub, map_one, ← aeval_algHom_apply, ha, hb, branchSign]

omit [Fact (ringChar k ≠ 2)] in
omit [Finite k] in
private lemma good_param {A S : k[X]} (h₀ : A ∣ S) (h₁ : A - 1 ∣ S)
    {K : Type} [Field K] [Algebra k K] {x : K} (hx : aeval x S ≠ 0) :
    aeval x A ≠ 0 ∧ aeval x A ≠ 1 := by
  constructor
  · exact fun h => hx (zero_dvd_iff.mp (h ▸ map_dvd (aeval x) h₀))
  · intro h
    have h' := map_dvd (aeval x) h₁
    rw [map_sub, map_one, h, sub_self, zero_dvd_iff] at h'
    exact hx h'

omit [Fact (ringChar k ≠ 2)] in
private theorem count_branch {A S : k[X]} (h₀ : A ∣ S) (h₁ : A - 1 ∣ S) (n : ℕ) :
    (∑ x : Lₙ n, ∑ u : Lₙ n, branchSign S A x u ^ 2) =
      ((Fintype.card (Lₙ n) : E) - (zeros S n).card) * (Fintype.card (Lₙ n) - 3) := by
  have line (x : Lₙ n) : (∑ u : Lₙ n, branchSign S A x u ^ 2) =
      (1 - if aeval x S = 0 then (1 : E) else 0) * (Fintype.card (Lₙ n) - 3) := by
    by_cases hx : aeval x S = 0
    · simp [hx, branchSign, NecklaceSealing.sign_zero]
    obtain ⟨ha, hb⟩ := good_param h₀ h₁ hx
    have point (u : Lₙ n) : branchSign S A x u ^ 2 =
        1 - (if u = 0 then (1 : E) else 0) - (if u = 1 then 1 else 0) -
          (if u = aeval x A then 1 else 0) := by
      by_cases hu : u = 0
      · simp [hu, branchSign, NecklaceSealing.sign_zero, ha.symm]
      by_cases hv : u = 1
      · simp [hv, branchSign, NecklaceSealing.sign_zero, hb.symm]
      by_cases hw : u = aeval x A
      · simp [hw, branchSign, NecklaceSealing.sign_zero, hb, ha]
      rw [branchSign, sign_square _ (by
        simp [hx, hu, sub_ne_zero.mpr hv, sub_ne_zero.mpr hw])]
      simp [hu, hv, hw]
    simp [point, Finset.sum_sub_distrib, hx]
    ring
  simp only [line, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_filter,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, zeros]

private theorem euler_lower {A S : k[X]} (hs : S ≠ 0) (h₀ : A ∣ S) (h₁ : A - 1 ∣ S)
    (F : WeilSheaf k 2 (polyOpen S).toScheme)
    (hf : ∀ n : ℕ, n ≠ 0 → altTrace F n = -∑ x : Lₙ n, ∑ u : Lₙ n, branchSign S A x u) :
    2 - 2 * (S.natDegree : ℤ) ≤ compactlySupportedEulerChar F := by
  obtain ⟨d, hd, hr, he⟩ := stable_zeros hs
  obtain ⟨g, hg, hg₀, hge⟩ := branch_vanish S A
  have poly (b : E) : Series ⊤ (fun n => (Nat.card k : E) ^ n - b) := by
    have hq : (Nat.card k : E) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    simpa using (Series.term (R := ⊤) 1 hq trivial).sub (Series.term b one_ne_zero trivial)
  have h := Series.eq_zero (((geometric_series F).add hg).dilate d)
    (((mul_series (poly (zeros S d).card) (poly 3)).scale (-1)).dilate d) (by
      intro n hn
      have hdn := mul_ne_zero hd hn
      have hc : (Fintype.card (Lₙ (d * n)) : E) = (Nat.card k : E) ^ (d * n) := by
        rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension k _ hdn, Nat.cast_pow]
      rw [hf _ hdn, hge _ hdn]
      simp only [Finset.sum_sub_distrib, count_branch h₀ h₁, hc, he n hn]
      ring)
  simp only [mul_zero, altTrace_zero, hg₀, add_zero, pow_zero] at h
  have hh : compactlySupportedEulerChar F = -1 * (1 - ((zeros S d).card : ℤ)) * (1 - 3) := by
    rw [mul_assoc]
    exact_mod_cast h
  omega

end Euler

section Curve

attribute [local instance] extensionFintype extensionDecidableEq

variable {k : Type} [Field k] {A S : k[X]} (h₀ : A ∣ S) (h₁ : A - 1 ∣ S)

local notation "D" => polyOpen S
local notation "B" => Spec (CommRingCat.of k)
local notation "Lₙ" n:max => galoisExtension k n

private lemma unit_dvd (h : A ∣ S) : IsUnit ((D).ι.appTop (polySection A)) := by
  obtain ⟨P, rfl⟩ := h
  have hs := isUnit_polySection (polyOpen (A * P)) (A * P) le_rfl
  unfold polySection at *
  rw [eval₂_mul, map_mul] at hs
  exact isUnit_of_mul_isUnit_left hs

private def toLegendre (h₀ : A ∣ S) (h₁ : A - 1 ∣ S) : (D).toScheme ⟶ legendreBase k :=
  AppendixASheaf.toBase k _ (unit_dvd h₀) (by
    have h := unit_dvd h₁
    simpa only [polySection, eval₂_sub, eval₂_one, map_sub, map_one] using h)

private instance : (toLegendre h₀ h₁).IsOver B := by unfold toLegendre; infer_instance

private def signMap (S : k[X]) : (polyOpen S).toScheme ⟶ gmScheme k :=
  gmOfUnitPoly (polyOpen S) S (isUnit_polySection (polyOpen S) S le_rfl)

private instance : (signMap S).IsOver B := by unfold signMap; infer_instance

variable [Finite k] [Fact (ringChar k ≠ 2)]

local notation "G" => CategoryTheory.Functor.obj (upperStar (toLegendre h₀ h₁))
  (legendreSheaf k 2)
local notation "F" => KatzMC.kummerTwist (signMap S) (G)

private theorem trace_curve {n : ℕ} (hn : n ≠ 0)
    (z : ((D).toScheme ↘ B).fieldPoints (Lₙ n)) :
    (F).traceFunction n z = -∑ u : Lₙ n, branchSign S A (lineValue (D) z) u := by
  let v := (toLegendre h₀ h₁).mapFieldPoints (Lₙ n) z
  let e := puncturedAffineLinePointsEquiv k (punctures k) (Lₙ n)
  have hv : (e v).val = aeval (lineValue (D) z) A := by
    change AppendixASheaf.baseCoord (Lₙ n) v = _
    unfold v
    rw [AppendixASheaf.baseCoord_eq, Scheme.Hom.mapFieldPoints_coe,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, toLegendre,
      AppendixASheaf.toBase_parameter]
    exact eval_polySection A _ ((D).ι.mapFieldPoints (Lₙ n) z)
  have hl := trace_legendre k hn (e v).val (e v).property
  change (legendreSheaf k 2).traceFunction n (e.symm (e v)) = _ at hl
  rw [e.symm_apply_apply, hv] at hl
  unfold v at hl
  rw [KatzMC.traceFunction_kummerTwist, traceFunction_upperStar, hl,
    traceFunction_quadraticKummerPullback _ _ hn]
  unfold signMap
  rw [gmOfUnitPoly_value,
    mul_neg, Finset.mul_sum]
  simp only [branchSign, signAt, map_mul, Int.cast_mul]

private theorem alt_curve {n : ℕ} (hn : n ≠ 0) :
    altTrace (F) n = -∑ x : Lₙ n, ∑ u : Lₙ n, branchSign S A x u := by
  classical
  let e := polyOpenPointsEquiv S (Lₙ n)
  rw [altTrace_pos _ hn, ← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype,
    ← Fintype.sum_subtype_add_sum_subtype (fun x : Lₙ n => aeval x S ≠ 0)]
  rw [Finset.sum_eq_zero (s := Finset.univ (α := {x : Lₙ n // ¬aeval x S ≠ 0}))
    (fun x _ => by simp [branchSign, not_not.mp x.property, NecklaceSealing.sign_zero]),
    add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [trace_curve h₀ h₁ hn, lineValue_eq, e.apply_symm_apply]

private theorem curve_bound (hs : S ≠ 0) (ι : E →+* ℂ)
    (hop : ∃ z w : ((D).toScheme ↘ B).fieldPoints (Lₙ 1),
      (F).traceFunction 1 z = -(F).traceFunction 1 w) :
    ‖ι (altTrace (F) 1)‖ ≤ 2 * S.natDegree * Nat.card k := by
  have := geometricallyConnected_polyOpen S hs
  have hl := KatzMC.isLisse_kummerTwist (signMap S)
    ((isLisse_legendreSheaf k 2).upperStar (toLegendre h₀ h₁))
  by_cases hc : Subsingleton ((F).geometricCoinvariants hl).carrier
  · have hχ := euler_lower hs h₀ h₁ (F) (fun _ hn => alt_curve h₀ h₁ hn)
    have := subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants hl hc
    rw [compactlySupportedEulerChar_curve hl, Module.finrank_zero_of_subsingleton,
      Nat.cast_zero, zero_sub] at hχ
    have hw := KatzMC.isPunctuallyPureOfWeight_kummerTwist (signMap S)
      ((isPunctuallyPureOfWeight_legendreSheaf k 2 ι).upperStar (toLegendre h₀ h₁))
    have h := norm_sum_traceFunction_one_le_finrank_h1_of_isPunctuallyPureOfWeight hl hc hw
    rw [altTrace_pos _ one_ne_zero]
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (show Module.finrank E ((F).compactlySupportedCohomology 1).carrier ≤
      2 * S.natDegree by omega)
  · have := nonempty_polyOpen S hs
    have : GeometricallyIrreducible ((D).toScheme ↘ B) :=
      GeometricallyIrreducible.comp_of_isOpenImmersion (D).ι (affineLine k ↘ B)
    have := Scheme.Hom.irreducibleSpace_geometricFiber ((D).toScheme ↘ B)
    obtain ⟨b, hb, he⟩ := common (F) hl hc
    have ha (z : ((D).toScheme ↘ B).fieldPoints (Lₙ 1)) :=
      twist_trace (signMap S) (toLegendre h₀ h₁) z hb (he _
        (Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd z)))
    obtain ⟨z, w, hw⟩ := hop
    rw [ha z, ha w] at hw
    have hz : (b ^ 2 + Nat.card k) / b = (0 : E) := by
      apply (mul_eq_zero.mp (show (2 : E) * ((b ^ 2 + Nat.card k) / b) = 0 by
        rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact hw)).resolve_left (by norm_num)
    rw [altTrace_pos _ one_ne_zero, finsum_eq_zero_of_forall_eq_zero (fun y => (ha y).trans hz),
      map_zero, norm_zero]
    positivity

end Curve

section RealSums

attribute [local instance] extensionFintype extensionDecidableEq

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]
local notation "L₁" => galoisExtension k 1
local notation "j" => algebraMap k (L₁)
local notation "χ" => fun z : k => (quadraticChar k z : ℝ)

private theorem base_sign (hk : ringChar k ≠ 2) (S A : k[X]) (x : k) (ι : E →+* ℂ) :
    ι (∑ u : L₁, branchSign S A (j x) u) =
      ((χ (S.eval x) * cubic (A.eval x) : ℝ) : ℂ) := by
  have hb : Function.Bijective (j) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (finrank_galoisExtension k 1 one_ne_zero)
  rw [map_sum, ← Fintype.sum_bijective _ hb _ (fun u => ι (branchSign S A (j x) u))
    (fun _ => rfl), cubic, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [branchSign, signAt, aeval_algebraMap_apply, aeval_algebraMap_apply,
    ← TameEulerChar.quadratic_norm (K := L₁) hk]
  simp only [coe_aeval_eq_eval, ← map_one (j), ← map_sub, ← map_mul,
    Algebra.norm_algebraMap, finrank_galoisExtension k 1 one_ne_zero, pow_one]
  rw [map_intCast, map_mul (quadraticChar k)]
  push_cast
  rfl

/-- A sign change at two equal cubic values suffices for cancellation.
The polynomial S includes the punctures, with even multiplicities if needed. -/
theorem abs_sum_shifted_cubic_le (hk : ringChar k ≠ 2) {A S : k[X]}
    (h₀ : A ∣ S) (h₁ : A - 1 ∣ S)
    (hop : ∃ x y : k, S.eval x ≠ 0 ∧ S.eval y ≠ 0 ∧
        cubic (A.eval x) = cubic (A.eval y) ∧
      quadraticChar k (S.eval x) = -quadraticChar k (S.eval y)) :
    |∑ x : k, χ (S.eval x) * cubic (A.eval x)| ≤
      2 * (S.natDegree : ℝ) * Fintype.card k := by
  have : Fact (ringChar k ≠ 2) := ⟨hk⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨x, y, hx, hy, ha, hχ⟩ := hop
  have hs : S ≠ 0 := by rintro rfl; simp at hx
  let e := polyOpenPointsEquiv S (L₁)
  have ne (z : k) (hz : S.eval z ≠ 0) : aeval (j z) S ≠ 0 := by
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval]
    exact (map_ne_zero_iff _ (algebraMap k (L₁)).injective).mpr hz
  have h := curve_bound h₀ h₁ hs ι (by
    refine ⟨e.symm ⟨j x, ne x hx⟩, e.symm ⟨j y, ne y hy⟩, ?_⟩
    rw [trace_curve h₀ h₁ one_ne_zero, trace_curve h₀ h₁ one_ne_zero, lineValue_eq,
      lineValue_eq, e.apply_symm_apply, e.apply_symm_apply]
    apply ι.injective
    simp only [map_neg, base_sign hk, ha, hχ, Int.cast_neg, neg_mul, Complex.ofReal_neg])
  have hb : Function.Bijective (j) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (finrank_galoisExtension k 1 one_ne_zero)
  rw [alt_curve h₀ h₁ one_ne_zero, map_neg, norm_neg, map_sum, Nat.card_eq_fintype_card] at h
  have he : ∑ z : L₁, ι (∑ u : L₁, branchSign S A z u) =
      ((∑ x : k, χ (S.eval x) * cubic (A.eval x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact (Fintype.sum_bijective _ hb _ _ fun z => (base_sign hk S A z ι).symm).symm
  rwa [he, Complex.norm_real, Real.norm_eq_abs] at h

end RealSums

section Signs

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "q" => (Fintype.card K : ℝ)
local notation "χ" => fun z : K => (quadraticChar K z : ℝ)

private lemma negative_value (hq : Fintype.card K % 4 = 1) (hbig : 32 < Real.sqrt q)
    {P : K[X]} (hd : P.natDegree ≤ 28) (hns : ∀ c R, P ≠ C c * R ^ 2) :
    ∃ x : K, quadraticChar K (P.eval x) = -1 := by
  have hP : P ≠ 0 := fun h => hns 0 0 (by simp [h])
  by_contra! hn
  have point (x : K) : χ (P.eval x) = 1 - if P.eval x = 0 then (1 : ℝ) else 0 := by
    by_cases hx : P.eval x = 0
    · simp [hx]
    simp only [hx, ite_false, sub_zero, (quadraticChar_dichotomy hx).resolve_right (hn x),
      Int.cast_one]
  have hsub : (Finset.univ.filter fun x => P.eval x = 0) ⊆ P.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (Finset.mem_filter.mp hx).2)
  have hc : ((Finset.univ.filter fun x => P.eval x = 0).card : ℝ) ≤ 28 := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd))
  have hs := (le_abs_self _).trans
    (abs_sum_quadraticChar_poly_le (Basic.ringChar_ne_two_of_card_mod_four hq) hns)
  simp only [point, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  have hb : ((P.natDegree - 1 : ℕ) : ℝ) ≤ 28 := by exact_mod_cast (by omega :
    P.natDegree - 1 ≤ 28)
  nlinarith [Real.sq_sqrt (show 0 ≤ q by positivity)]

private lemma sign_pair_map (hq : Fintype.card K % 4 = 1) (hbig : 32 < Real.sqrt q)
    (T : K[X]) (hT : T.natDegree = 1) {S : K[X]} (hd : S.natDegree ≤ 14)
    {r : K} {P : K[X]}
    (he : S = (X - C r) * P) (hp : P.eval r ≠ 0) (hm : S.eval (T.eval r) ≠ 0) :
    ∃ x : K, S.eval x ≠ 0 ∧ S.eval (T.eval x) ≠ 0 ∧
      quadraticChar K (S.eval x) = -quadraticChar K (S.eval (T.eval x)) := by
  have hd' : (S.comp T).natDegree ≤ 14 := by
    rw [natDegree_comp, hT, mul_one]
    exact hd
  obtain ⟨x, hx⟩ := negative_value hq hbig (natDegree_mul_le_of_le hd hd') (by
    intro c R
    rw [he, mul_assoc]
    apply mul_ne_C_mul_sq (irreducible_X_sub_C r).squarefree (by simp)
    apply IsCoprime.symm
    apply isCoprime_X_sub_C
    rwa [eval_mul, eval_comp, ← he, Ne, mul_eq_zero, not_or,
      and_iff_right hp])
  rw [eval_mul, eval_comp, map_mul] at hx
  have hx₁ : S.eval x ≠ 0 := by intro h; simp [h] at hx
  have hx₂ : S.eval (T.eval x) ≠ 0 := by intro h; simp [h] at hx
  refine ⟨x, hx₁, hx₂, ?_⟩
  rcases quadraticChar_dichotomy hx₂ with h | h <;> simp_all only [mul_one, mul_neg,
    neg_neg, neg_inj]

private lemma sign_pair (hq : Fintype.card K % 4 = 1) (hbig : 32 < Real.sqrt q)
    {S : K[X]} (hd : S.natDegree ≤ 12) {r : K} {P : K[X]}
    (he : S = (X - C r) * P) (hp : P.eval r ≠ 0) (hm : S.eval (-r) ≠ 0) :
    ∃ x : K, S.eval x ≠ 0 ∧ S.eval (-x) ≠ 0 ∧
      quadraticChar K (S.eval x) = -quadraticChar K (S.eval (-x)) := by
  simpa using sign_pair_map hq hbig (-X) (by simp) (hd.trans (by decide)) he hp
    (by simpa using hm)

private def param (t : K) : K[X] := C t⁻¹ * X ^ 2

private def weight (t : K) (a b c d : Bool) : K[X] :=
  optFactor b (X - C t) * optFactor d (X - C 1) *
    (optFactor a (C t * X) * optFactor b X * optFactor c X * optFactor d X)

omit [Fintype K] [DecidableEq K] in
private lemma degree_weight (t : K) (a b c d : Bool) :
    (weight t a b c d).natDegree ≤ 6 := by
  have hx := natDegree_X_le (R := K)
  have hn : (weight t a b c d).natDegree ≤ 6 :=
    natDegree_mul_le_of_le (natDegree_mul_le_of_le
      (natDegree_optFactor_le (natDegree_X_sub_C t).le)
      (natDegree_optFactor_le (natDegree_X_sub_C (1 : K)).le))
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
        (natDegree_optFactor_le ((natDegree_C_mul_le _ _).trans hx))
        (natDegree_optFactor_le hx)) (natDegree_optFactor_le hx)) (natDegree_optFactor_le hx))
  exact hn

private def supportPoly (t : K) (a b c d : Bool) : K[X] :=
  weight t a b c d * (X * (param t - 1)) ^ 2

omit [Fintype K] [DecidableEq K] in
private lemma degree_support (t : K) (a b c d : Bool) :
    (supportPoly t a b c d).natDegree ≤ 12 := by
  have h : (param t - 1).natDegree ≤ 2 := by
    apply natDegree_sub_le_of_le (m := 2) (n := 2)
    · exact (natDegree_C_mul_le t⁻¹ (X ^ 2)).trans (by simp)
    · simp
  have h' : ((X * (param t - 1)) ^ 2).natDegree ≤ 6 := by
    rw [natDegree_pow]
    have := natDegree_mul_le_of_le natDegree_X_le h
    omega
  exact natDegree_mul_le_of_le (degree_weight _ _ _ _ _) h'

omit [Fintype K] [DecidableEq K] in
private lemma opt_ne (b : Bool) {P : K[X]} {x : K} (h : P.eval x ≠ 0) :
    (optFactor b P).eval x ≠ 0 := by cases b <;> simp [optFactor, h]

private theorem opposite (hq : Fintype.card K % 4 = 1) (hbig : 32 < Real.sqrt q)
    {t : K} (ht : t ≠ 0) (ht' : t ≠ 1) (a b c d : Bool) (hm : b ∨ d)
    (hp : b → d → t ≠ -1) :
    ∃ x : K, (supportPoly t a b c d).eval x ≠ 0 ∧
      (supportPoly t a b c d).eval (-x) ≠ 0 ∧ quadraticChar K ((supportPoly t a b c d).eval x) =
        -quadraticChar K ((supportPoly t a b c d).eval (-x)) := by
  let P := (optFactor a (C t * X) * optFactor b X * optFactor c X * optFactor d X) *
    (X * (param t - 1)) ^ 2
  have hn (x : K) (hx : x ≠ 0) (he : t⁻¹ * x ^ 2 ≠ 1) : P.eval x ≠ 0 := by
    have h₁ (u : Bool) := opt_ne u (show X.eval x ≠ 0 by simpa)
    have h₂ := opt_ne a (show eval x (C t * X) ≠ 0 by simp [ht, hx])
    simp only [P, eval_mul, eval_pow, param, eval_X, eval_sub, eval_one, eval_C]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ (h₁ b)) (h₁ c)) (h₁ d))
      (pow_ne_zero _ (mul_ne_zero hx (sub_ne_zero.mpr he)))
  have h1 : t⁻¹ ≠ 1 := inv_ne_one.mpr ht'
  have h2 (x : K) (hx : x ≠ 0) : -x ≠ x := by
    intro h
    exact mul_ne_zero (two_ne_zero_of_card hq) hx (by rw [two_mul, ← neg_eq_iff_add_eq_zero, h])
  have hS : supportPoly t a b c d = optFactor b (X - C t) * optFactor d (X - C 1) * P := by
    simp only [supportPoly, weight, P, mul_assoc]
  by_cases hb : b
  · have ht2 : t⁻¹ * t ^ 2 ≠ 1 := by rwa [sq, inv_mul_cancel_left₀ ht]
    have hl (x : K) (hx : x ≠ 1 ∨ d = false) :
        (optFactor d (X - C (1 : K))).eval x ≠ 0 := by
      rcases hx with h | h
      · exact opt_ne d (by simpa using sub_ne_zero.mpr h)
      · simp [h, optFactor]
    rw [optFactor, ite_eq_left hb, mul_assoc] at hS
    refine sign_pair hq hbig (degree_support _ _ _ _ _) hS ?_ ?_
    · rw [eval_mul]
      exact mul_ne_zero (hl t (.inl ht')) (hn t ht ht2)
    rw [hS, eval_mul, eval_mul, eval_sub, eval_X, eval_C]
    refine mul_ne_zero (sub_ne_zero.mpr (h2 _ ht)) (mul_ne_zero (hl _ ?_)
      (hn _ (neg_ne_zero.mpr ht) (by simpa using ht2)))
    by_cases hd : d
    · exact .inl (fun he => hp hb hd (neg_eq_iff_eq_neg.mp he))
    · exact .inr (by simpa using hd)
  · rw [optFactor, ite_eq_right hb, one_mul, optFactor, ite_eq_left (hm.resolve_left hb)] at hS
    refine sign_pair hq hbig (degree_support _ _ _ _ _) hS (hn 1 one_ne_zero (by simpa)) ?_
    rw [hS, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (sub_ne_zero.mpr (h2 _ one_ne_zero))
      (hn _ (neg_ne_zero.mpr one_ne_zero) (by simpa))

end Signs

section Bounds

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => (Fintype.card K : ℝ)
local notation "χ" => fun z : K => (quadraticChar K z : ℝ)

private theorem abs_cubic (hq : Fintype.card K % 4 = 1) {x : K} (hx : x ≠ 0) :
    |cubic x| ≤ 2 * Real.sqrt q := by
  have h := AppendixAL2.abs_torusVertexV_le_two hq (Units.mk0 x hx)
  rw [AppendixASheaf.torusVertexV_eq_legendreV hq] at h
  change |cubic x / Real.sqrt q| ≤ 2 at h
  rwa [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by positivity)] at h

private theorem abs_cubic_one (hq : Fintype.card K % 4 = 1) : |cubic (1 : K)| = 1 := by
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have h : cubic (1 : K) / Real.sqrt q = -1 / Real.sqrt q := AppendixASheaf.legendreV_one
  rw [div_left_inj₀ (by positivity : Real.sqrt q ≠ 0)] at h
  simp [h]

private theorem weight_eval (t x : Kˣ) (a b c d : Bool) :
    χ ((weight (t : K) a b c d).eval (x : K)) =
      maskVal K a b (t * x⁻¹) * maskVal K c d x⁻¹ := by
  have h (z : K) : χ (1 - z * (x : K)⁻¹) = χ ((x : K) - z) * χ x := by
    dsimp only
    rw [show 1 - z * (x : K)⁻¹ = ((x : K) - z) * (x : K)⁻¹ by field_simp,
      map_mul, Int.cast_mul, quadraticChar_inv_real _ x.ne_zero]
  have h1 : χ (1 - (x : K)⁻¹) = χ ((x : K) - 1) * χ x := by simpa using h 1
  simp only [weight, eval_mul, map_mul, Int.cast_mul, quadraticChar_eval_optFactor,
    eval_sub, eval_X, eval_C, maskVal, Units.val_mul, Units.val_inv_eq_inv_val,
    quadraticChar_inv_real _ x.ne_zero, h1, h]
  split_ifs <;> ring

private theorem abs_supported_sum (hq : Fintype.card K % 4 = 1) (hbig : 32 < Real.sqrt q)
    (t : Kˣ) (ht : (t : K) ≠ 1) (a b c d : Bool) (hm : b ∨ d)
    (hp : b → d → (t : K) ≠ -1) :
    |∑ x : Kˣ, χ ((supportPoly (t : K) a b c d).eval (x : K)) *
      cubic ((t : K)⁻¹ * (x : K) ^ 2)| ≤ 24 * q := by
  let A := param (t : K)
  let S := supportPoly (t : K) a b c d
  have h₀ : A ∣ S := by
    refine ⟨weight (t : K) a b c d * C (t : K) * (A - 1) ^ 2, ?_⟩
    change _ * (X * (A - 1)) ^ 2 = C (t : K)⁻¹ * X ^ 2 * _
    have ht' : C (t : K)⁻¹ * C (t : K) = 1 := by rw [← C_mul, inv_mul_cancel₀ t.ne_zero, C_1]
    linear_combination -weight (t : K) a b c d * X ^ 2 * (A - 1) ^ 2 * ht'
  have h₁ : A - 1 ∣ S :=
    dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left _ _) (by decide : 2 ≠ 0)) _
  obtain ⟨x, hx, hy, he⟩ := opposite hq hbig t.ne_zero ht a b c d hm hp
  have h := abs_sum_shifted_cubic_le (Basic.ringChar_ne_two_of_card_mod_four hq) h₀ h₁
    ⟨x, -x, hx, hy, by simp [A, param], he⟩
  have hz : S.eval 0 = 0 := by simp [S, supportPoly]
  have hh := sum_units_eq_sub (fun z => χ (S.eval z) * cubic (A.eval z))
  rw [hz, show χ 0 = 0 by simp, zero_mul, sub_zero] at hh
  have hdeg : (S.natDegree : ℝ) ≤ 12 := by exact_mod_cast degree_support (t : K) a b c d
  have h' := (congrArg abs hh).trans_le h
  simp only [A, param, eval_mul, eval_pow, eval_X, eval_C] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Uniform bound with arbitrary outer masks. The additional exception at minus one is
needed by the sign-pair argument only when both masks contain a shift. -/
theorem abs_sum_masked_shifted_legendre_le (hq : Fintype.card K % 4 = 1)
    (t : Kˣ) (ht : (t : K) ≠ 1) (a b c d : Bool) (hm : b ∨ d)
    (hp : b → d → (t : K) ≠ -1) :
    |∑ x : Kˣ, maskVal K a b (t * x) * maskVal K c d x *
      cubic ((t : K)⁻¹ * (x : K)⁻¹ ^ 2)| ≤ 64 * q := by
  have hcard : (Fintype.card Kˣ : ℝ) ≤ q := by rw [card_units_real hq]; linarith
  by_cases hbig : 32 < Real.sqrt q
  · let f (x : Kˣ) := maskVal K a b (t * x⁻¹) * maskVal K c d x⁻¹ *
      cubic ((t : K)⁻¹ * (x : K) ^ 2)
    let g (x : Kˣ) := χ ((supportPoly (t : K) a b c d).eval (x : K)) *
      cubic ((t : K)⁻¹ * (x : K) ^ 2)
    have hs : |∑ x, g x| ≤ 24 * q := abs_supported_sum hq hbig t ht a b c d hm hp
    have hd (x : Kˣ) : |f x - g x| ≤ 1 := by
      unfold f g
      by_cases he : (t : K)⁻¹ * (x : K) ^ 2 = 1
      · have hz : (supportPoly (t : K) a b c d).eval (x : K) = 0 := by
          simp [supportPoly, param, he]
        rw [hz, show χ 0 = 0 by simp, zero_mul, sub_zero, he, abs_mul, abs_cubic_one hq, mul_one]
        exact AppendixAMellinMulti.abs_mul_le_one (AppendixAMellinStep.abs_maskVal_le_one _ _ _)
          (AppendixAMellinStep.abs_maskVal_le_one _ _ _)
      have hn : (X * (param (t : K) - 1)).eval (x : K) ≠ 0 := by
        simp [param, x.ne_zero, sub_ne_zero.mpr he]
      rw [← weight_eval, supportPoly, eval_mul, eval_pow]
      dsimp only
      rw [map_mul, quadraticChar_sq_one' hn, mul_one, sub_self, abs_zero]
      exact zero_le_one
    have hd' : |(∑ x, f x) - ∑ x, g x| ≤ q := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa using (Finset.sum_le_card_nsmul Finset.univ _ 1 (fun x _ => hd x)).trans
        (show Finset.univ.card (α := Kˣ) • (1 : ℝ) ≤ q by simpa using hcard)
    have he : ∑ x : Kˣ, maskVal K a b (t * x) * maskVal K c d x *
        cubic ((t : K)⁻¹ * (x : K)⁻¹ ^ 2) = ∑ x, f x := by
      apply Fintype.sum_equiv (Equiv.inv Kˣ)
      intro x
      simp [f, Units.val_inv_eq_inv_val]
    rw [he]
    linarith [abs_sub_abs_le_abs_sub (∑ x, f x) (∑ x, g x), Nat.cast_nonneg (α := ℝ)
      (Fintype.card K)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 64 (fun x _ => ?_)).trans ?_
  · rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (AppendixAMellinMulti.abs_mul_le_one
      (AppendixAMellinStep.abs_maskVal_le_one _ _ _)
      (AppendixAMellinStep.abs_maskVal_le_one _ _ _))).trans ?_
    exact (abs_cubic hq (by simp [t.ne_zero, x.ne_zero])).trans (by linarith)
  · rw [Finset.card_univ, nsmul_eq_mul]
    linarith

theorem abs_sum_shifted_legendre_le (hq : Fintype.card K % 4 = 1)
    (t : Kˣ) (ht : t ≠ 1) :
    |∑ x : Kˣ, χ (1 - (t : K) * x) * cubic ((t : K)⁻¹ * (x : K)⁻¹ ^ 2)| ≤ 64 * q := by
  simpa [maskVal] using abs_sum_masked_shifted_legendre_le hq t
    (val_ne_one_of_ne_one ht) false true false false (.inl rfl) (by simp)

end Bounds

section Gaps

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "q" => (Fintype.card K : ℝ)
local notation "χ" => fun z : K => (quadraticChar K z : ℝ)
local notation "U" => confTorusOp K
local notation "J" => permTorusMat K permRj

/-- The inversion gap with two lists of masks. We also allow its pushed form
with a middle quadratic mask and inversion at the right end. -/
def IsShiftedLegendreGap (g : OpenPath) : Prop :=
  ∃ l r : List DetLetter, (splitMasks l).2 = [] ∧ (splitMasks r).2 = [] ∧
    ((splitMasks l).1.2 ∨ (splitMasks r).1.2) ∧
    (g = (l ++ [DetLetter.confStep, .perm permRj, .confStep] ++ r).map OpenLetter.det ∨
      g = (l ++ [DetLetter.confStep, .mask true false, .confStep] ++ r ++
        [DetLetter.perm permRj]).map OpenLetter.det)

theorem isShiftedLegendreGap_shiftedGap : IsShiftedLegendreGap shiftedGap :=
  ⟨[.mask false true], [], rfl, rfl, .inl rfl, .inl rfl⟩

private theorem eval_masks (hq : Fintype.card K % 4 = 1)
    (l : List DetLetter) (h : (splitMasks l).2 = []) :
    ∃ f : Kˣ → ℝ, (∀ x, |f x| ≤ 1) ∧
      (∀ x, x ≠ 1 → f x = maskVal K (splitMasks l).1.1 (splitMasks l).1.2 x) ∧
      evalOpenPath K hq (l.map OpenLetter.det) = Matrix.diagonal f := by
  obtain ⟨f, hf, he, hl⟩ := evalOpenPath_map_splitMasks hq l
  exact ⟨f, hf, he, by simpa [h] using hl⟩

private theorem eval_gap (hq : Fintype.card K % 4 = 1) {g : OpenPath}
    (hg : IsShiftedLegendreGap g) :
    ∃ (f h : Kˣ → ℝ) (a b c d : Bool), (b ∨ d) ∧ (∀ x, |f x| ≤ 1) ∧ (∀ x, |h x| ≤ 1) ∧
      (∀ x, x ≠ 1 → f x = maskVal K a b x) ∧ (∀ x, x ≠ 1 → h x = maskVal K c d x) ∧
      evalOpenPath K hq g = Matrix.diagonal f * (U * J * U) * Matrix.diagonal h := by
  obtain ⟨l, r, hl, hr, hm, he⟩ := hg
  obtain ⟨f, hf, ef, el⟩ := eval_masks hq l hl
  obtain ⟨h, hh, eh, er⟩ := eval_masks hq r hr
  let c := (splitMasks r).1.1
  let d := (splitMasks r).1.2
  rcases he with rfl | rfl
  · refine ⟨f, h, _, _, c, d, hm, hf, hh, ef, eh, ?_⟩
    simp only [List.map_append, evalOpenPath_append, el, er, List.map_cons, List.map_nil,
      evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one, Matrix.mul_assoc]
  let h' (x : Kˣ) := maskVal K true false x * h x⁻¹
  refine ⟨f, h', _, _, xor true (xor c d), d, hm, hf, fun x =>
    AppendixAMellinMulti.abs_mul_le_one (AppendixAMellinStep.abs_maskVal_le_one _ _ _) (hh _),
    ef, ?_, ?_⟩
  · intro x hx
    unfold h'
    rw [eh _ (inv_ne_one.mpr hx), maskVal_inv hq, maskVal_mul_of_ne_one _ _ _ _ hx]
    simp [c, d]
  · simp only [List.map_append, evalOpenPath_append, el, er, List.map_cons, List.map_nil,
      evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
    rw [Matrix.mul_assoc U J, permRj_conf_eq hq, show permRj = permJ from rfl]
    simp only [← Matrix.mul_assoc]
    ext x y
    rw [mul_permJ_apply, Matrix.mul_diagonal, Matrix.mul_diagonal, mul_permJ_apply]
    simp only [maskMat, Matrix.mul_diagonal, h', maskVal, Units.val_inv_eq_inv_val,
      quadraticChar_inv_real _ y.ne_zero, Bool.false_eq_true, ite_false, ite_true, mul_one]
    rw [mul_assoc _ (quadraticChar K (y : K) : ℝ), ← mul_assoc (quadraticChar K (y : K) : ℝ),
      quadraticChar_mul_self_unit _ y.ne_zero, one_mul]

private theorem gap_entry (hq : Fintype.card K % 4 = 1)
    (f h : Kˣ → ℝ) (t x : Kˣ) :
    (Matrix.diagonal f * (U * J * U) * Matrix.diagonal h) (t * x) x =
      q⁻¹ * χ t * (f (t * x) * h x * cubic ((t : K)⁻¹ * (x : K)⁻¹ ^ 2)) := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, U_Rj_U_apply hq, Units.val_mul]
  simp only [map_mul, Int.cast_mul, mul_inv_rev]
  rw [show (x : K)⁻¹ * ((x : K)⁻¹ * (t : K)⁻¹) = (t : K)⁻¹ * (x : K)⁻¹ ^ 2 by ring]
  linear_combination q⁻¹ * χ t * f (t * x) * h x * cubic ((t : K)⁻¹ * (x : K)⁻¹ ^ 2) *
    quadraticChar_mul_self_unit _ x.ne_zero

private lemma divide_card {s B : ℝ} (t : Kˣ) (h : |s| ≤ B * q) :
    |q⁻¹ * χ t * s| ≤ B := by
  have ht : |χ t| = 1 := by rcases quadraticChar_dichotomy t.ne_zero with he | he <;> simp [he]
  have hq : 0 < q := by positivity
  rw [abs_mul, abs_mul, ht, mul_one, abs_of_pos (inv_pos.mpr hq), inv_mul_le_iff₀ hq, mul_comm q]
  exact h

theorem abs_diagSum_shiftedGap_le (hq : Fintype.card K % 4 = 1) (t : Kˣ) (ht : t ≠ 1) :
    |diagSum (evalOpenPath K hq shiftedGap) t| ≤ 64 := by
  rw [diagSum_d1_U_Rj_U hq]
  exact divide_card t (abs_sum_shifted_legendre_le hq t ht)

private theorem gap_trivial (hq : Fintype.card K % 4 = 1) {g : OpenPath}
    (hg : IsShiftedLegendreGap g) (t : Kˣ) :
    |diagSum (evalOpenPath K hq g) t| ≤ 2 * Real.sqrt q := by
  obtain ⟨f, h, _, _, _, _, _, hf, hh, _, _, he⟩ := eval_gap hq hg
  simp only [diagSum, he, gap_entry hq, ← Finset.mul_sum]
  apply divide_card
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2 * Real.sqrt q) (fun x _ => ?_)).trans ?_
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (AppendixAMellinMulti.abs_mul_le_one (hf _) (hh _))).trans
      (abs_cubic hq (by simp [t.ne_zero, x.ne_zero]))
  · rw [Finset.card_univ, nsmul_eq_mul, card_units_real hq, mul_comm]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)

theorem abs_diagSum_shiftedLegendre_le (hq : Fintype.card K % 4 = 1) {g : OpenPath}
    (hg : IsShiftedLegendreGap g) (t : Kˣ) (ht : t ≠ 1) (hn : t ≠ -1) :
    |diagSum (evalOpenPath K hq g) t| ≤ 68 := by
  obtain ⟨f, h, a, b, c, d, hm, hf, hh, ef, eh, he⟩ := eval_gap hq hg
  simp only [diagSum, he, gap_entry hq, ← Finset.mul_sum]
  apply divide_card
  let v (x : Kˣ) := cubic ((t : K)⁻¹ * (x : K)⁻¹ ^ 2)
  let w (x : Kˣ) := maskVal K a b (t * x) * maskVal K c d x * v x
  have hw : |∑ x, w x| ≤ 64 * q := abs_sum_masked_shifted_legendre_le hq t
    (val_ne_one_of_ne_one ht) a b c d hm (fun _ _ he => hn (Units.ext he))
  have hdiff : |(∑ x, f (t * x) * h x * v x) - ∑ x, w x| ≤ 4 * q := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hv (x : Kˣ) : |v x| ≤ q := by
      have h1 : 2 * Real.sqrt q ≤ q := by
        nlinarith [Real.sq_sqrt (show 0 ≤ q by positivity), five_le_card hq]
      exact (abs_cubic hq (by simp [t.ne_zero, x.ne_zero])).trans h1
    refine (Finset.sum_le_sum (g := fun x => 2 * (punct (t * x) + punct x) * q)
      (fun x _ => ?_)).trans ?_
    · unfold w
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (abs_mul_sub_le hf hh (AppendixAMellinStep.abs_maskVal_le_one a b)
        (AppendixAMellinStep.abs_maskVal_le_one c d) ef eh _ _) (hv x) (abs_nonneg _)
        (mul_nonneg (by norm_num) (add_nonneg (punct_nonneg _) (punct_nonneg _)))
    · rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, sum_punct_mul]
      simp [punct]
      linarith
  change |∑ x, f (t * x) * h x * v x| ≤ _
  linarith [abs_sub_abs_le_abs_sub (∑ x, f (t * x) * h x * v x) (∑ x, w x)]

end Gaps

section Reflections

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "q" => (Fintype.card K : ℝ)
local notation "χ" => fun z : K => (quadraticChar K z : ℝ)

/-- With the coordinate or its inverse as variable, the remaining four permutations
give one of these two parameters, possibly after exchanging the two indices. -/
private def arg (t : K) (e : Bool) : K[X] :=
  C t⁻¹ * (if e then X * (1 - X) else X - 1)

private def remove (t : K) (e : Bool) : K[X] :=
  X * (X - 1) * (arg t e - 1)

private def reflected (t : K) (a c d e : Bool) : K[X] :=
  weight t a true c d * remove t e ^ 2

omit [Fintype K] [DecidableEq K] in
private theorem degree_reflected (t : K) (a c d e : Bool) :
    (reflected t a c d e).natDegree ≤ 14 := by
  have hd : (arg t e).natDegree ≤ 2 := by
    unfold arg
    refine (natDegree_C_mul_le _ _).trans ?_
    split
    · exact natDegree_mul_le_of_le natDegree_X_le natDegree_one_sub_X_le
    · exact natDegree_X_sub_one_le.trans one_le_two
  have hr : (remove t e).natDegree ≤ 4 :=
    natDegree_mul_le_of_le (natDegree_mul_le_of_le natDegree_X_le natDegree_X_sub_one_le)
      (natDegree_sub_le_of_le hd (by simp : (1 : K[X]).natDegree ≤ 2))
  have hs : (remove t e ^ 2).natDegree ≤ 8 := by rw [natDegree_pow]; omega
  exact natDegree_mul_le_of_le (degree_weight _ _ _ _ _) hs

omit [Fintype K] [DecidableEq K] in
private theorem arg_dvd {t : K} (ht : t ≠ 0) (a c d e : Bool) :
    arg t e ∣ reflected t a c d e ∧ arg t e - 1 ∣ reflected t a c d e := by
  have eq : C t⁻¹ * C t = 1 := by rw [← C_mul, inv_mul_cancel₀ ht, C_1]
  have h : arg t e ∣ X * (X - 1) := by
    cases e
    · refine ⟨C t * X, ?_⟩
      simp only [arg, Bool.false_eq_true, ite_false]
      linear_combination -X * (X - 1) * eq
    · refine ⟨-C t, ?_⟩
      simp only [arg, ite_true]
      linear_combination -X * (X - 1) * eq
  have hd : remove t e ∣ reflected t a c d e :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  exact ⟨(dvd_mul_of_dvd_left h _).trans hd, (dvd_mul_left _ _).trans hd⟩

private theorem reflected_bound (hq : Fintype.card K % 4 = 1) (hbig : 32 < Real.sqrt q)
    {t : K} (ht : t ≠ 0) (hn : t ≠ 1) (h2 : t ≠ 2) (hh : 2 * t ≠ 1) (a c d e : Bool) :
    |∑ z : K, χ ((reflected t a c d e).eval z) * cubic ((arg t e).eval z)| ≤ 28 * q := by
  let T : K[X] := C (if e then 1 else 2 + t) - X
  let P := optFactor d (X - C (1 : K)) *
    (optFactor a (C t * X) * optFactor true X * optFactor c X * optFactor d X) *
      remove t e ^ 2
  have hs : reflected t a c d e = (X - C t) * P := by
    simp only [reflected, weight, P, optFactor, ite_true, mul_assoc]
  have hp (x : K) (hx : x ≠ 0) (hx' : x ≠ 1) (ha : (arg t e).eval x ≠ 1) : P.eval x ≠ 0 := by
    have h₀ (b : Bool) := opt_ne b (show X.eval x ≠ 0 by simpa)
    have h₁ := opt_ne d (show eval x (X - C (1 : K)) ≠ 0 by simpa using sub_ne_zero.mpr hx')
    have h₃ := opt_ne a (show eval x (C t * X) ≠ 0 by simp [ht, hx])
    have hr : (remove t e).eval x ≠ 0 := by
      simp [remove, hx, sub_ne_zero.mpr hx', sub_ne_zero.mpr ha]
    simp only [P, eval_mul, eval_pow]
    exact mul_ne_zero (mul_ne_zero h₁ (mul_ne_zero
      (mul_ne_zero (mul_ne_zero h₃ (h₀ true)) (h₀ c)) (h₀ d))) (pow_ne_zero _ hr)
  have hat : (arg t e).eval t ≠ 1 ∧ (arg t e).eval t ≠ 0 := by
    cases e
    · simp only [arg, Bool.false_eq_true, ite_false, eval_mul, eval_C, eval_sub,
        eval_X, eval_one]
      refine ⟨fun he => ?_, mul_ne_zero (inv_ne_zero ht) (sub_ne_zero.mpr hn)⟩
      field_simp at he
      exact one_ne_zero (by linear_combination -he : (1 : K) = 0)
    · simp [arg, ht, sub_ne_zero.mpr hn.symm]
  have hr (x : K) : (arg t e).eval (T.eval x) =
      if e then (arg t e).eval x else 1 - (arg t e).eval x := by
    cases e
    · simp [arg, T]
      field_simp
      ring
    · simp [arg, T, mul_comm]
  have hm : (reflected t a c d e).eval (T.eval t) ≠ 0 := by
    have hb : T.eval t ≠ 0 ∧ T.eval t ≠ 1 ∧ T.eval t ≠ t := by
      cases e
      · simpa [T] using And.intro (two_ne_zero_of_card hq)
          (And.intro (show (2 : K) ≠ 1 by simp [← one_add_one_eq_two]) h2.symm)
      · simp only [T, ite_true, eval_sub, eval_C, eval_X]
        exact ⟨sub_ne_zero.mpr hn.symm, fun h => ht (by linear_combination -h),
          fun h => hh (by linear_combination -h)⟩
    rw [hs, eval_mul, eval_sub, eval_C, eval_X]
    apply mul_ne_zero (sub_ne_zero.mpr hb.2.2)
    apply hp _ hb.1 hb.2.1
    rw [hr]
    split
    · exact hat.1
    · exact fun h => hat.2 (by linear_combination -h)
  obtain ⟨x, hx, hy, he⟩ := sign_pair_map hq hbig T
    (by unfold T; rw [← natDegree_neg, neg_sub, natDegree_X_sub_C])
    (degree_reflected _ _ _ _ _) hs (hp _ ht hn hat.1) hm
  have hval : cubic ((arg t e).eval x) = cubic ((arg t e).eval (T.eval x)) := by
    rw [hr]
    split
    · rfl
    have h := AppendixAS3.legendreV_one_sub hq ((arg t e).eval x)
    unfold LegendreSymPower.legendreV at h
    exact ((div_left_inj₀ (by positivity : Real.sqrt q ≠ 0)).mp h).symm
  obtain ⟨h₀, h₁⟩ := arg_dvd ht a c d e
  refine (abs_sum_shifted_cubic_le (Basic.ringChar_ne_two_of_card_mod_four hq) h₀ h₁
    ⟨x, _, hx, hy, hval, he⟩).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hdeg : ((reflected t a c d e).natDegree : ℝ) ≤ 14 := by
    exact_mod_cast degree_reflected t a c d e
  linarith

end Reflections

section OtherMarks

open AppendixAS3

/-- Permutations moving the mark one. The two bits choose the coordinate and the degree. -/
def movingMark (i e : Bool) : Equiv.Perm (Fin 3) :=
  if i then (if e then permRj * permRr else permRx)
  else (if e then permRr * permRj else permRr)

/-- A left shift is smooth for the four moving marks at generic dilation. -/
def IsMovingMarkGap (g : OpenPath) : Prop :=
  ∃ (l r : List DetLetter) (i e : Bool), (splitMasks l).2 = [] ∧ (splitMasks r).2 = [] ∧
    (splitMasks l).1.2 ∧
    g = (l ++ [DetLetter.confStep, .mask true false, .confStep] ++ r ++
      [DetLetter.perm (movingMark i e)]).map OpenLetter.det

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => (Fintype.card K : ℝ)
local notation "χ" => fun z : K => (quadraticChar K z : ℝ)
local notation "U" => confTorusOp K
local notation "M" => (U * maskMat K true false * U)

private def coord (i : Bool) : Equiv.Perm Kˣ := if i then Equiv.inv _ else Equiv.refl _

omit [Fintype K] [DecidableEq K] in
private lemma coord_ne (i : Bool) {z : Kˣ} (hz : z ≠ 1) : coord i z ≠ 1 := by
  cases i <;> simp [coord, hz]

omit [Fintype K] [DecidableEq K] in
private lemma act_movingMark (i e : Bool) (z y : Kˣ)
    (hy : (y : K) = 1 - (coord (!e) z : Kˣ).val) :
    Spectral.pgl2Act (Quartet.permPGL (movingMark i e)) (some (coord i z⁻¹ : Kˣ).val) =
      some (coord i y : Kˣ).val := by
  cases i <;> cases e <;>
    simp only [movingMark, permRx, coord, Bool.not_false, Bool.not_true, ite_true,
      Bool.false_eq_true, ite_false, Equiv.inv_apply, Equiv.refl_apply, inv_inv,
      Units.val_inv_eq_inv_val, pgl2Act_permPGL_mul] at hy ⊢
  · rw [pgl2Act_permPGL_permRr, hy]
  · rw [pgl2Act_permPGL_permRj (inv_ne_zero z.ne_zero), inv_inv, pgl2Act_permPGL_permRr, hy]
  · rw [pgl2Act_permPGL_permRj z.ne_zero, pgl2Act_permPGL_permRr, ← hy,
      pgl2Act_permPGL_permRj y.ne_zero]
  · rw [pgl2Act_permPGL_permRr, ← hy, pgl2Act_permPGL_permRj y.ne_zero]

private theorem symmetric_entry (hq : Fintype.card K % 4 = 1) (u y : Kˣ) :
    (M) u y = (M) y u := by
  have hs : Matrix.transpose (U) = U := by
    ext x z
    rw [Matrix.transpose_apply, confTorusOp_apply hq, confTorusOp_apply hq,
      Basic.quadraticChar_sub_comm hq]
  have he : Matrix.transpose (M) = (M) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hs, maskMat, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  exact congrArg (fun m : Matrix Kˣ Kˣ ℝ => m y u) he

private theorem moving_entry (hq : Fintype.card K % 4 = 1) (i e : Bool) (t z y : Kˣ)
    (hy : (y : K) = 1 - (coord (!e) z : Kˣ).val) :
    (M) (coord i (t * z⁻¹)) (coord i y) = q⁻¹ *
      (if i then χ y else χ ((t * z⁻¹ : Kˣ) : K)) * cubic ((arg (t : K) e).eval (z : K)) := by
  have ha : (arg (t : K) e).eval (z : K) = (y : K) * ((t * z⁻¹ : Kˣ) : K)⁻¹ := by
    rw [hy]
    cases e <;> simp [arg, coord, Units.val_inv_eq_inv_val] <;> field_simp
  rw [ha]
  cases i
  · exact U_d0_U_apply hq _ _
  · rw [symmetric_entry hq, U_d0_U_apply hq]
    simp only [coord, ite_true, Equiv.inv_apply, Units.val_inv_eq_inv_val, inv_inv,
      quadraticChar_inv_real _ y.ne_zero, mul_comm (y : K)]

private def toggled (i j a b : Bool) : Bool := xor (xor a (i && b)) j

private lemma coord_mask (hq : Fintype.card K % 4 = 1) (i j a b : Bool)
    (x : Kˣ) (hx : x ≠ 1) :
    maskVal K a b (coord i x) * (if j then χ x else 1) =
      maskVal K (toggled i j a b) b x := by
  have hh : (if j then χ x else 1) = maskVal K j false x := by simp [maskVal]
  rw [hh]
  cases i <;> simp only [coord, ite_true, Bool.false_eq_true, ite_false, Equiv.inv_apply,
    Equiv.refl_apply, maskVal_inv hq, maskVal_mul_of_ne_one _ _ _ _ hx, toggled,
    Bool.true_and, Bool.false_and, Bool.bne_false]

private lemma swap_mask (a b : Bool) (x y : Kˣ) (hy : (y : K) = 1 - (x : K)) :
    maskVal K a b y = maskVal K b a x := by
  simp only [maskVal, hy, sub_sub_cancel]
  rw [mul_comm]

private def movingMatrix (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (i e : Bool) (f h : Kˣ → ℝ) : Matrix Kˣ Kˣ ℝ :=
  Matrix.diagonal f * (confTorusOp K * maskMat K true false * confTorusOp K) *
    Matrix.diagonal h * permTorusMat K (movingMark i e)

private lemma moving_v (i e : Bool) (f h : Kˣ → ℝ) (u x : Kˣ) :
    movingMatrix K i e f h u x =
      ∑ y, (f u * (M) u y * h y) * permTorusMat K (movingMark i e) y x := by
  rw [movingMatrix, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma moving_match (hq : Fintype.card K % 4 = 1) (i e a c d : Bool)
    {f h : Kˣ → ℝ} (hf : ∀ x, x ≠ 1 → f x = maskVal K a true x)
    (hh : ∀ x, x ≠ 1 → h x = maskVal K c d x) (t z : Kˣ) (hz : z ≠ 1) (ht : z ≠ t) :
    let u := toggled i (!i) a true
    let v := toggled i i c d
    let w := toggled e false d v
    movingMatrix K i e f h (coord i (t * z⁻¹)) (coord i z⁻¹) =
      q⁻¹ * (χ ((weight (t : K) u true w v).eval (z : K)) *
        cubic ((arg (t : K) e).eval (z : K))) := by
  dsimp only
  let y := Units.mk0 (1 - (coord (!e) z : Kˣ).val)
    (one_sub_ne_zero_of_ne_one (coord_ne _ hz))
  have hy : (y : K) = 1 - (coord (!e) z : Kˣ).val := rfl
  have hy1 : y ≠ 1 := by
    intro h
    have h' := hy
    rw [h, Units.val_one] at h'
    exact (coord (!e) z).ne_zero (by linear_combination h')
  have hu : t * z⁻¹ ≠ 1 := fun h => ht (mul_inv_eq_one.mp h).symm
  have hv := coord_mask hq i i c d y hy1
  rw [swap_mask _ _ _ _ hy, show coord (!e) z = coord e z⁻¹ by cases e <;> simp [coord]] at hv
  have hw := coord_mask hq e false d (toggled i i c d) z⁻¹ (inv_ne_one.mpr hz)
  simp only [Bool.false_eq_true, ite_false, mul_one] at hw
  rw [hw] at hv
  have ew := weight_eval t z (toggled i (!i) a true) true
    (toggled e false d (toggled i i c d)) (toggled i i c d)
  dsimp only at ew
  rw [moving_v, sum_mul_permTorusMat_of_eq _ _ (act_movingMark i e z y hy),
    hf _ (coord_ne _ hu), hh _ (coord_ne _ hy1), moving_entry hq i e _ _ _ hy, ew,
    ← hv, ← coord_mask hq i (!i) a true _ hu]
  cases i <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
    ite_true, mul_one] <;> ring

private lemma moving_small (hq : Fintype.card K % 4 = 1) (i e : Bool)
    {f h : Kˣ → ℝ} (hf : ∀ x, |f x| ≤ 1) (hh : ∀ x, |h x| ≤ 1) (u x : Kˣ) :
    |movingMatrix K i e f h u x| ≤ q⁻¹ * (2 * Real.sqrt q) := by
  rw [moving_v]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let π := movingMark i e
  have hb (y : Kˣ) : |f u * (M) u y * h y| ≤ q⁻¹ * (2 * Real.sqrt q) := by
    rw [U_d0_U_apply hq, mul_right_comm, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      (AppendixAMellinMulti.abs_mul_le_one (hf _) (hh _))).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ q⁻¹)]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity)
      (Row5FiniteFieldChart.abs_quadraticChar_le_one _))
      (abs_cubic hq (mul_ne_zero y.ne_zero (inv_ne_zero u.ne_zero))) (abs_nonneg _)
      (by positivity)
  refine (Finset.sum_le_sum (g := fun y => (q⁻¹ * (2 * Real.sqrt q)) * permTorusMat K π y x)
    (fun y _ => ?_)).trans ?_
  · rw [abs_mul, abs_of_nonneg (permTorusMat_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right (hb y) (permTorusMat_nonneg _ _ _)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) (sum_col_permTorusMat_le _ _)

private theorem moving_sum (hq : Fintype.card K % 4 = 1) (hbig : 32 < Real.sqrt q)
    (i e a c d : Bool) {f h : Kˣ → ℝ} (hf : ∀ x, |f x| ≤ 1) (hh : ∀ x, |h x| ≤ 1)
    (ef : ∀ x, x ≠ 1 → f x = maskVal K a true x) (eh : ∀ x, x ≠ 1 → h x = maskVal K c d x)
    (t : Kˣ) (hn : (t : K) ≠ 1) (h2 : (t : K) ≠ 2) (ht : 2 * (t : K) ≠ 1) :
    |diagSum (movingMatrix K i e f h) (coord i t)| ≤ 64 := by
  let u := toggled i (!i) a true
  let v := toggled i i c d
  let w := toggled e false d v
  let S := reflected (t : K) u w v e
  let A := arg (t : K) e
  let F (z : Kˣ) := movingMatrix K i e f h (coord i (t * z⁻¹)) (coord i z⁻¹)
  let H (z : K) := χ (S.eval z) * cubic (A.eval z)
  have hs : |∑ z, H z| ≤ 28 * q := reflected_bound hq hbig t.ne_zero hn h2 ht u w v e
  have hz : H 0 = 0 := by simp [H, S, reflected, remove]
  have hs' : |∑ z : Kˣ, q⁻¹ * H z| ≤ 28 := by
    rw [← Finset.mul_sum, sum_units_eq_sub H, hz, sub_zero, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ q⁻¹), inv_mul_le_iff₀ (by positivity : 0 < q),
      mul_comm q]
    exact hs
  have he : diagSum (movingMatrix K i e f h) (coord i t) = ∑ z, F z := by
    symm
    apply Fintype.sum_equiv ((Equiv.inv Kˣ).trans (coord i))
    intro z
    cases i <;> simp [F, coord, mul_comm]
  have hb (z : Kˣ) : |F z - q⁻¹ * H z| ≤ q⁻¹ + punct z + punct (t⁻¹ * z) := by
    by_cases h : z = 1 ∨ z = t
    · have hF : |F z| ≤ 1 := by
        refine (moving_small hq i e hf hh _ _).trans ?_
        rw [inv_mul_le_iff₀ (by positivity : 0 < q)]
        nlinarith [Real.sq_sqrt (show 0 ≤ q by positivity)]
      have hS : H z = 0 := by
        have heval : S.eval (z : K) = 0 := by
          rcases h with rfl | rfl
          · simp [S, reflected, remove]
          · simp only [S, reflected, weight, optFactor, ite_true, eval_mul, eval_sub,
              eval_X, eval_C, sub_self, zero_mul]
        simp [H, heval]
      rw [hS, mul_zero, sub_zero]
      rcases h with h | h
      · rw [show punct z = 1 by simp [punct, h]]
        linarith [punct_nonneg (t⁻¹ * z), show 0 ≤ q⁻¹ by positivity]
      · rw [show punct (t⁻¹ * z) = 1 by simp [punct, h]]
        linarith [punct_nonneg z, show 0 ≤ q⁻¹ by positivity]
    obtain ⟨hz1, hzt⟩ := not_or.mp h
    refine le_trans (b := q⁻¹) ?_ (by linarith [punct_nonneg z, punct_nonneg (t⁻¹ * z)])
    unfold F H S A
    rw [moving_match hq i e a c d ef eh t z hz1 hzt, reflected, eval_mul, eval_pow]
    by_cases ha : (arg (t : K) e).eval (z : K) = 1
    · have hr : (remove (t : K) e).eval (z : K) = 0 := by simp [remove, ha]
      rw [hr, zero_pow (by decide : 2 ≠ 0), mul_zero, show χ 0 = 0 by simp, zero_mul,
        mul_zero, sub_zero, abs_mul, abs_mul, ha, abs_cubic_one hq, mul_one,
        abs_of_nonneg (by positivity : 0 ≤ q⁻¹)]
      exact mul_le_of_le_one_right (by positivity) (Row5FiniteFieldChart.abs_quadraticChar_le_one _)
    have hr : (remove (t : K) e).eval (z : K) ≠ 0 := by
      simp [remove, z.ne_zero, sub_ne_zero.mpr (val_ne_one_of_ne_one hz1), sub_ne_zero.mpr ha]
    dsimp only
    rw [map_mul, quadraticChar_sq_one' hr, mul_one]
    simp [u, w, v]
  rw [he]
  have hd : |(∑ z, F z) - ∑ z : Kˣ, q⁻¹ * H z| ≤ 3 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun z _ => hb z)).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_punct_mul,
      show (∑ z : Kˣ, punct z) = 1 by simp [punct], Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_units_real hq]
    have hq' : 0 < q := by positivity
    rw [sub_mul, mul_inv_cancel₀ hq'.ne']
    linarith [inv_pos.mpr hq']
  linarith [abs_sub_abs_le_abs_sub (∑ z, F z) (∑ z : Kˣ, q⁻¹ * H z)]

end OtherMarks

section Identity

/-- The identity permutation can be written explicitly or omitted. -/
def IsIdentityGap (g : OpenPath) : Prop :=
  ∃ l r : List DetLetter, (splitMasks l).2 = [] ∧ (splitMasks r).2 = [] ∧
    ((splitMasks l).1.2 ∨ (splitMasks r).1.2) ∧
    (g = (l ++ [DetLetter.confStep, .mask true false, .confStep] ++ r).map OpenLetter.det ∨
      g = (l ++ [DetLetter.confStep, .mask true false, .confStep] ++ r ++
        [DetLetter.perm 1]).map OpenLetter.det)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => (Fintype.card K : ℝ)
local notation "χ" => fun z : K => (quadraticChar K z : ℝ)

private theorem weight_bound (hq : Fintype.card K % 4 = 1) (t : Kˣ) (ht : t ≠ 1)
    (a b c d : Bool) (hm : b ∨ d) :
    |∑ x, maskVal K a b (t * x) * maskVal K c d x| ≤ 6 * Real.sqrt q + 1 := by
  let P := optFactor a (C (t : K) * X) * optFactor b X * optFactor c X * optFactor d X
  have hn (x : K) (hx : x ≠ 0) : P.eval x ≠ 0 := by
    have h₁ (u : Bool) := opt_ne u (show X.eval x ≠ 0 by simpa)
    have h₂ := opt_ne a (show eval x (C (t : K) * X) ≠ 0 by simp [t.ne_zero, hx])
    simp only [P, eval_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ (h₁ b)) (h₁ c)) (h₁ d)
  have ns (u : K) (R : K[X]) : weight (t : K) a b c d ≠ C u * R ^ 2 := by
    change optFactor b (X - C (t : K)) * optFactor d (X - C 1) * P ≠ _
    by_cases hb : b
    · rw [optFactor, ite_eq_left hb, mul_assoc]
      apply mul_ne_C_mul_sq (irreducible_X_sub_C _).squarefree (by simp)
      apply IsCoprime.symm
      apply isCoprime_X_sub_C
      rw [eval_mul]
      exact mul_ne_zero (opt_ne _ (by simpa using sub_ne_zero.mpr (val_ne_one_of_ne_one ht)))
        (hn _ t.ne_zero)
    rw [optFactor, ite_eq_right hb, one_mul, optFactor, ite_eq_left (hm.resolve_left hb)]
    apply mul_ne_C_mul_sq (irreducible_X_sub_C _).squarefree (by rw [natDegree_X_sub_C]; decide)
    exact (isCoprime_X_sub_C (hn 1 one_ne_zero)).symm
  have hd : (((weight (t : K) a b c d).natDegree - 1 : ℕ) : ℝ) ≤ 6 := by
    exact_mod_cast (Nat.sub_le _ 1).trans (degree_weight (t : K) a b c d)
  rw [← Equiv.sum_comp (Equiv.inv Kˣ)]
  simp only [Equiv.inv_apply, ← weight_eval]
  exact (abs_sum_quadraticChar_poly_units_le
    (Basic.ringChar_ne_two_of_card_mod_four hq) ns).trans
      (add_le_add (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)) le_rfl)

private theorem identity_bounds (hq : Fintype.card K % 4 = 1) {g : OpenPath}
    (hg : IsIdentityGap g) (t : Kˣ) :
    |diagSum (evalOpenPath K hq g) t| ≤ 2 * Real.sqrt q ∧
      (t ≠ 1 → |diagSum (evalOpenPath K hq g) t| ≤ 68) := by
  obtain ⟨l, r, hl, hr, hm, he⟩ := hg
  obtain ⟨f, hf, ef, el⟩ := eval_masks hq l hl
  obtain ⟨h, hh, eh, er⟩ := eval_masks hq r hr
  let F (x : Kˣ) := f x * χ x
  let a := xor (splitMasks l).1.1 true
  let b := (splitMasks l).1.2
  let c := (splitMasks r).1.1
  let d := (splitMasks r).1.2
  have hF (x : Kˣ) : |F x| ≤ 1 :=
    AppendixAMellinMulti.abs_mul_le_one (hf _) (Row5FiniteFieldChart.abs_quadraticChar_le_one _)
  have eF (x : Kˣ) (hx : x ≠ 1) : F x = maskVal K a b x := by
    unfold F
    rw [ef _ hx, show χ x = maskVal K true false x by simp [maskVal],
      maskVal_mul_of_ne_one _ _ _ _ hx]
    simp [a, b]
  have hM : evalOpenPath K hq g = Matrix.diagonal f *
      (confTorusOp K * maskMat K true false * confTorusOp K) * Matrix.diagonal h := by
    rcases he with rfl | rfl <;>
      simp [List.map_append, evalOpenPath_append, el, er, evalOpenPath, evalOpenLetter,
        evalDetLetter, Matrix.mul_assoc, AppendixAS3.permTorusMat_one_eq]
  let s := ∑ x, F (t * x) * h x
  have hd : diagSum (evalOpenPath K hq g) t =
      q⁻¹ * (cubic ((t : K)⁻¹) * s) := by
    unfold diagSum s
    rw [hM, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, U_d0_U_apply hq, Units.val_mul, mul_inv_rev,
      mul_inv_cancel_left₀ x.ne_zero]
    unfold F
    rw [Units.val_mul]
    ring
  have hc := abs_cubic hq (inv_ne_zero t.ne_zero)
  have hq' : 0 < q := by positivity
  rw [hd, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hq'), inv_mul_le_iff₀ hq',
    inv_mul_le_iff₀ hq']
  constructor
  · have hs : |s| ≤ q := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 (fun x _ =>
        AppendixAMellinMulti.abs_mul_le_one (hF _) (hh _))).trans ?_
      rw [Finset.card_univ, nsmul_eq_mul, card_units_real hq, mul_one]
      exact sub_le_self _ zero_le_one
    rw [mul_comm q]
    exact mul_le_mul hc hs (abs_nonneg _) (by positivity)
  intro ht
  let w (x : Kˣ) := maskVal K a b (t * x) * maskVal K c d x
  have hw : |∑ x, w x| ≤ 6 * Real.sqrt q + 1 := weight_bound hq t ht a b c d hm
  have herr : |s - ∑ x, w x| ≤ 4 := by
    unfold s
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun x _ => abs_mul_sub_le hF hh
      (AppendixAMellinStep.abs_maskVal_le_one a b) (AppendixAMellinStep.abs_maskVal_le_one c d)
      eF eh (t * x) x)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_punct_mul]
    norm_num [punct]
  have hs : |s| ≤ 6 * Real.sqrt q + 5 := by
    linarith [abs_sub_abs_le_abs_sub s (∑ x, w x)]
  refine (mul_le_mul hc hs (abs_nonneg _) (by positivity)).trans ?_
  nlinarith [Real.sq_sqrt hq'.le, five_le_card hq]

end Identity

/-- The inversion gap and pushed gaps with a shift at a smooth point. -/
def IsTwoUShiftedGap (g : OpenPath) : Prop :=
  IsShiftedLegendreGap g ∨ IsIdentityGap g ∨ IsMovingMarkGap g

section Estimates

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => (Fintype.card K : ℝ)

theorem diagSum_bounds_twoUShifted (hq : Fintype.card K % 4 = 1) {g : OpenPath}
    (hg : IsTwoUShiftedGap g) :
    ∃ bad : Finset Kˣ, bad.card ≤ 3 ∧
      (∀ t ∉ bad, |diagSum (evalOpenPath K hq g) t| ≤ 68) ∧
      ∀ t, |diagSum (evalOpenPath K hq g) t| ≤ 2 * Real.sqrt q := by
  rcases hg with hg | hg | ⟨l, r, i, e, hl, hr, hb, rfl⟩
  · refine ⟨{1, -1}, Finset.card_le_two.trans (by decide), ?_, gap_trivial hq hg⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact abs_diagSum_shiftedLegendre_le hq hg t ht.1 ht.2
  · refine ⟨{1}, by simp, fun t ht => (identity_bounds hq hg t).2 (by simpa using ht),
      fun t => (identity_bounds hq hg t).1⟩
  obtain ⟨f, hf, ef, el⟩ := eval_masks hq l hl
  obtain ⟨h, hh, eh, er⟩ := eval_masks hq r hr
  rw [hb] at ef
  have he : evalOpenPath K hq
      ((l ++ [DetLetter.confStep, .mask true false, .confStep] ++ r ++
        [DetLetter.perm (movingMark i e)]).map OpenLetter.det) =
      movingMatrix K i e f h := by
    simp only [List.map_append, evalOpenPath_append, el, er, List.map_cons, List.map_nil,
      evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one, Matrix.mul_assoc, movingMatrix]
  rw [he]
  have hall (t : Kˣ) : |diagSum (movingMatrix K i e f h) t| ≤ 2 * Real.sqrt q := by
    unfold diagSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ (fun x _ =>
      moving_small hq i e hf hh (t * x) x)).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul, card_units_real hq]
    refine (mul_le_mul_of_nonneg_right (sub_le_self q zero_le_one) (by positivity)).trans ?_
    rw [mul_inv_cancel_left₀ (by positivity : q ≠ 0)]
  let duo : Kˣ := Units.mk0 2 (two_ne_zero_of_card hq)
  let exc : Finset Kˣ := {1, duo, duo⁻¹}
  refine ⟨exc.image (coord i), Finset.card_image_le.trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)), ?_, hall⟩
  intro x hx
  by_cases hbig : 32 < Real.sqrt q
  · obtain ⟨t, rfl⟩ := (coord i).surjective x
    have ht : t ∉ exc := fun ht => hx (Finset.mem_image_of_mem _ ht)
    simp only [exc, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    have ht' : 2 * (t : K) ≠ 1 := by
      intro hh'
      exact ht.2.2 (eq_inv_of_mul_eq_one_right (Units.ext hh' : duo * t = 1))
    exact (moving_sum hq hbig i e _ _ _ hf hh ef eh t (val_ne_one_of_ne_one ht.1)
      (fun ht' => ht.2.1 (Units.ext ht')) ht').trans (by norm_num)
  linarith [hall x]

end Estimates

section Traces

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => (Fintype.card K : ℝ)

private theorem energy (hq : Fintype.card K % 4 = 1) {g : OpenPath}
    (hg : IsTwoUShiftedGap g) :
    ∑ t, diagSum (evalOpenPath K hq g) t ^ 2 ≤ 69 ^ 2 * q := by
  let D := diagSum (evalOpenPath K hq g)
  obtain ⟨bad, hcard, hgood, hall⟩ := diagSum_bounds_twoUShifted hq hg
  have h := sum_sq_le_of_exceptional hq (D := fun t => D t / 2) (B := 34) bad
    (fun t ht => by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [show |D t| ≤ 68 from hgood t ht])
    (fun t => by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [show |D t| ≤ 2 * Real.sqrt q from hall t])
  have hc : (bad.card : ℝ) ≤ 3 := by exact_mod_cast hcard
  simp only [div_pow, ← Finset.sum_div] at h
  change ∑ t, D t ^ 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ q by positivity)]

private theorem trace_estimate (hq : Fintype.card K % 4 = 1) {g : OpenPath}
    (hg : IsTwoUShiftedGap g) {h : Kˣ → ℝ} {β : ℝ}
    (hop : Quartet.matOpNormLe (convMat h) β) :
    |(convMat h * evalOpenPath K hq g).trace| / (Fintype.card Kˣ : ℝ) ≤
      87 * β / Real.sqrt q := by
  have hβ := hop.1
  have hs := Real.sqrt_le_sqrt (energy hq hg)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 69 ^ 2), Real.sqrt_sq (by norm_num)] at hs
  refine (div_le_div_of_nonneg_right ((abs_trace_convMat_mul_le_l2 _ _ hop).trans
    (mul_le_mul_of_nonneg_left hs hβ)) card_units_real_pos.le).trans ?_
  rw [card_units_real hq]
  calc β * (69 * Real.sqrt q) / (q - 1) = (69 * β) * (Real.sqrt q / (q - 1)) := by ring
    _ ≤ (69 * β) * ((5 / 4) / Real.sqrt q) :=
      mul_le_mul_of_nonneg_left (sqrt_div_card_sub_one_le hq) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

theorem abs_openPathNormTrace_mellin_shiftedLegendre_le (hq : Fintype.card K % 4 = 1)
    (a b : ℕ) {g : OpenPath} (hg : IsTwoUShiftedGap g) :
    |openPathNormTrace K hq (.mellin a b :: g)| ≤
      87 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) / Real.sqrt q := by
  have hop := matOpNormLe_mellinOp_uncond hq a b
  rw [mellinOp_eq_convMat_mellinKernel] at hop
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos]
  simp only [evalOpenPath, evalOpenLetter, mellinOp_eq_convMat_mellinKernel]
  exact trace_estimate hq hg hop

theorem abs_openPathNormTrace_mellin_shiftedLegendre_mellin_le
    (hq : Fintype.card K % 4 = 1) (a b c d : ℕ) {g : OpenPath} (hg : IsTwoUShiftedGap g) :
    |openPathNormTrace K hq (.mellin a b :: (g ++ [.mellin c d]))| ≤
      87 * ((((a : ℝ) + 1) * ((b : ℝ) + 1)) * (((c : ℝ) + 1) * ((d : ℝ) + 1))) /
        Real.sqrt q := by
  obtain ⟨h, he, hop⟩ := exists_convMat_mellin_mul hq a b c d
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos]
  rw [show (.mellin a b :: (g ++ [.mellin c d]) : OpenPath) =
    [.mellin a b] ++ g ++ [.mellin c d] by simp]
  rw [evalOpenPath_append, evalOpenPath_append, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one]
  rw [he, mul_comm (((a : ℝ) + 1) * ((b : ℝ) + 1))]
  exact trace_estimate hq hg hop

theorem abs_openPathNormTrace_mellin_d1_U_Rj_U_le (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    |openPathNormTrace K hq (.mellin a b :: shiftedGap)| ≤
      87 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) / Real.sqrt q :=
  abs_openPathNormTrace_mellin_shiftedLegendre_le hq a b (.inl isShiftedLegendreGap_shiftedGap)

theorem abs_openPathNormTrace_mellin_d1_U_Rj_U_mellin_le (hq : Fintype.card K % 4 = 1)
    (a b c d : ℕ) :
    |openPathNormTrace K hq (.mellin a b :: (shiftedGap ++ [.mellin c d]))| ≤
      87 * ((((a : ℝ) + 1) * ((b : ℝ) + 1)) * (((c : ℝ) + 1) * ((d : ℝ) + 1))) /
        Real.sqrt q :=
  abs_openPathNormTrace_mellin_shiftedLegendre_mellin_le hq a b c d
    (.inl isShiftedLegendreGap_shiftedGap)

theorem abs_openPathNormTrace_E10_d1_U_Rj_U_le (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq residualTwoUPath| ≤ 174 / Real.sqrt q := by
  simpa only [Nat.cast_one, Nat.cast_zero, zero_add, mul_one, show (87 : ℝ) * (1 + 1) = 174
    by norm_num] using abs_openPathNormTrace_mellin_d1_U_Rj_U_le hq 1 0

end Traces

/-- All rotations with one shifted block and one or two adjacent Mellin letters. -/
def IsShiftedLegendreShape : OpenPath → Prop :=
  RotClosure (MellinGapShape IsTwoUShiftedGap)

theorem openWordCancellationOn_shiftedLegendre :
    OpenWordCancellationOn IsShiftedLegendreShape := by
  suffices h : Bounded64 87 (MellinGapShape IsTwoUShiftedGap) from
    h.rot.openWordCancellationOn (by norm_num)
  rintro w ⟨g, hg, ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩⟩ F _ _ _ hq
  · refine (abs_openPathNormTrace_mellin_shiftedLegendre_le hq a b hg).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        (Real.sqrt_nonneg _))
    refine (mellin_factor_le_sixtyFour a b).trans (pow_le_pow_right₀ (by norm_num) ?_)
    rw [wordComplexity_cons]
    omega
  · refine (abs_openPathNormTrace_mellin_shiftedLegendre_mellin_le hq a b c d hg).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        (Real.sqrt_nonneg _))
    refine (mul_le_mul (mellin_factor_le_sixtyFour a b) (mellin_factor_le_sixtyFour c d)
      (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    simp only [wordComplexity_cons, wordComplexity_append, wordComplexity_nil]
    omega

/-- Remove these rotations from the residual family after conference collapses. -/
def IsPostShiftedLegendreResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostTwoUCollapseResidualMellinOnlyPath w ∧ ¬ IsShiftedLegendreShape w

theorem residualTwoUPath_closed :
    IsPostTwoUCollapseResidualMellinOnlyPath residualTwoUPath ∧
      ¬ IsPostShiftedLegendreResidualMellinOnlyPath residualTwoUPath :=
  ⟨isPostTwoUResidual_residualTwoUPath, fun h =>
    h.2 ⟨[], residualTwoUPath, rfl, shiftedGap, (.inl isShiftedLegendreGap_shiftedGap),
      .inl ⟨1, 0, rfl⟩⟩⟩

private theorem excluded_interior {r : OpenPath} (h : OpenLetter.mellin 1 0 ∈ r.tail.dropLast) :
    ¬ MellinGapShape IsTwoUShiftedGap r := by
  rintro ⟨g, hg, hw⟩
  have he : ∃ l : List DetLetter, g = l.map OpenLetter.det := by
    rcases hg with ⟨l, s, _, _, _, he | he⟩ | ⟨l, s, _, _, _, he | he⟩ |
      ⟨l, s, i, e, _, _, _, he⟩ <;> exact ⟨_, he⟩
  obtain ⟨l, rfl⟩ := he
  rcases hw with ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩
  · have ht := List.mem_of_mem_dropLast h
    simp at ht
  · simp at h

theorem isPostShiftedLegendreResidual_postWitnessPath :
    IsPostShiftedLegendreResidualMellinOnlyPath postWitnessPath := by
  refine ⟨isPostTwoUResidual_postWitnessPath, fun h => ?_⟩
  rcases rotClosure_six h with h | h | h | h | h | h <;>
    exact excluded_interior (by simp) h

theorem openWordCancellationOn_postTwoU_of_postShiftedLegendre
    (hres : OpenWordCancellationOn IsPostShiftedLegendreResidualMellinOnlyPath) :
    OpenWordCancellationOn IsPostTwoUCollapseResidualMellinOnlyPath := by
  refine (openWordCancellationOn_or openWordCancellationOn_shiftedLegendre hres).mono
    fun w hw => ?_
  by_cases h : IsShiftedLegendreShape w
  · exact .inl h
  · exact .inr ⟨hw, h⟩

theorem cliqueBound_c68634297_of_marginal_and_postShiftedLegendreResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostShiftedLegendreResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_marginal_and_postTwoUCollapseResidual hmarg
    (openWordCancellationOn_postTwoU_of_postShiftedLegendre hres)

theorem cliqueBound_c68634297_of_marginal_and_postShiftedLegendreResidual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostShiftedLegendreResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr
    (cliqueBound_c68634297_of_marginal_and_postShiftedLegendreResidual hmarg hres)

end Paley.Arithmetic.Row5TwoUShiftedLegendre
