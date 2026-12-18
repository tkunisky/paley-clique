/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.LegendreSheaf
public import Paley.Arithmetic.MellinRankBound
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.MulChar.Duality
public import Paley.Basic.ConferenceMatrix
public import Paley.Quartet.Operators
public import WeilConjectures.WeilSheaf.DirectImageStalkMap
public import Paley.Arithmetic.NecklaceMiddleConvStep
public import WeilConjectures.ZetaLinearAlgebra.CharpolyRevExpand
public import WeilConjectures.WeilSheaf.IhomLisse.SwapWeil
public import WeilConjectures.CategoryTheory.Monoidal.Mod.TransposePairing
public import WeilConjectures.SixFunctors.ProEtale.Adic.Retract
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import WeilConjectures.Mathlib.NumberTheory.Padics.Complex
public import WeilConjectures.WeilSheaf.TensorPower
public import WeilConjectures.WeilSheaf.TraceFunction
public import WeilConjectures.WeilSheaf.StalkTensorTrace
public import WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisse

/-!
# Symmetric powers of the Legendre local system

We compute the trace at minus one using quartic Jacobi sums over every even extension.
Together with purity this determines the rank of the lisse sheaf.
The image of the permutation average is a lisse direct summand of the tensor power.
On a rank-two stalk, counting the ones in a binary word gives triangular coordinates.

The ordinary symmetric powers give a sum over parameters on the punctured line.
The frozen Mellin marginal averages over characters and includes two twists and a Jacobi
phase. The final section specifies the additional multiplicative convolution inputs for
that average and derives the bound by Mellin inversion.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry CategoryTheory
open Filter Topology

universe u v

namespace Paley.Arithmetic.LegendreSymPower

open LegendreSheaf TameCurveBound

section SpecialFiber

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
private lemma neg_one_ne (h : ringChar K ≠ 2) : (-1 : K) ≠ 1 := by
  intro he
  exact Ring.two_ne_zero h (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact he)

/-- The trace for the parameter `-1` is twice an odd integer when `q ≡ 1 mod 4`. -/
theorem specialSum_mod_four (hq : Fintype.card K % 4 = 1) :
    (∑ x : K, quadraticChar K (x * (1 - x ^ 2))) % 4 = 2 := by
  have h₂ := Basic.ringChar_ne_two_of_card_mod_four hq
  have hn := neg_one_ne h₂
  let f (x : K) := quadraticChar K (x * (1 - x ^ 2))
  let g (x : K) : ℤ := if f x = -1 then 1 else 0
  have he : 2 ∣ ∑ x : K, g x := by
    apply (CharP.intCast_eq_zero_iff (ZMod 2) 2 _).mp
    rw [Int.cast_sum]
    apply Finset.sum_ninvolution (fun x : K ↦ -x)
    · intro x
      have h : f (-x) = f x := by
        unfold f
        rw [neg_sq, neg_mul, ← neg_one_mul (x * _), map_mul,
          Basic.quadraticChar_neg_one_of_card_mod_four hq, one_mul]
      rw [show g (-x) = g x by simp only [g, h], ← two_mul]
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
    · intro x hx he
      have hx0 := (mul_eq_zero.mp ((two_mul x).trans (neg_eq_iff_add_eq_zero.mp he))).resolve_left
        (Ring.two_ne_zero h₂)
      simp [g, f, hx0] at hx
    · exact fun _ ↦ Finset.mem_univ _
    · exact neg_neg
  have hv (x : K) : f x = 1 - (if x = 0 then 1 else 0) - (if x = 1 then 1 else 0) -
      (if x = -1 then 1 else 0) - 2 * g x := by
    by_cases hx : x = 0
    · simp [hx, g, f]
    by_cases h1 : x = 1
    · simp [h1, g, f, hn.symm]
    by_cases hm : x = -1
    · simp [hm, g, f, hn]
    have h : x * (1 - x ^ 2) ≠ 0 :=
      mul_ne_zero hx (sub_ne_zero.mpr (Ne.symm (mt sq_eq_one_iff.mp (not_or.mpr ⟨h1, hm⟩))))
    have ht : f x = 1 ∨ f x = -1 := quadraticChar_dichotomy h
    rcases ht with ht | ht <;> norm_num [g, ht, hx, h1, hm]
  change (∑ x, f x) % 4 = 2
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ ↦ hv x)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  obtain ⟨a, ha⟩ := he
  rw [hs, ha]
  omega

/-- Two quartic Jacobi sums give the square-root bound at this single parameter. -/
theorem norm_specialSum_le (hq : Fintype.card K % 4 = 1) :
    ‖∑ x : K, (quadraticChar K (x * (1 - x ^ 2)) : ℂ)‖ ≤
      2 * Real.sqrt (Fintype.card K) := by
  have h := norm_mellinSignedSum_quad_le hq
  rw [mellinSignedSum_quad_eq hq] at h
  have t := (norm_sub_norm_le _ _).trans h
  rw [norm_div, norm_pow, Complex.norm_natCast, Complex.norm_ofNat] at t
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card K)).mp (by linarith)

end SpecialFiber

/-- Powers of a point of a finite torus return arbitrarily close to the identity. -/
private theorem card_le_of_unit_power_sums {n : ℕ} (z : Fin n → Circle)
    (h : ∀ m : ℕ, 0 < m → ‖∑ i, (z i : ℂ) ^ m‖ ≤ 2) : n ≤ 2 := by
  obtain ⟨a, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq (fun m : ℕ ↦ z ^ m)
  have hd := (ht.comp (tendsto_add_atTop_nat 1)).div' ht
  rw [div_self'] at hd
  have hc : Continuous (fun y : Fin n → Circle ↦ ‖∑ i, (y i : ℂ)‖) :=
    (continuous_finsetSum _ fun i _ ↦ continuous_subtypeVal.comp (continuous_apply i)).norm
  have hb : ‖∑ i, ((1 : Fin n → Circle) i : ℂ)‖ ≤ 2 := by
    apply le_of_tendsto (hc.continuousAt.tendsto.comp hd)
    filter_upwards with j
    change ‖∑ i, (((z ^ φ (j + 1) / z ^ φ j) i : Circle) : ℂ)‖ ≤ 2
    rw [← Nat.sub_add_cancel (hφ.monotone (Nat.le_succ j)), pow_add, mul_div_cancel_right]
    exact h _ (Nat.sub_pos_of_lt (hφ (Nat.lt_succ_self _)))
  simpa using hb

/-- For a pure module, bounds for every even power detect its dimension. -/
private theorem rank_le_two {K : Type*} [Field K] [IsAlgClosed K]
    (M : FrobeniusModule.{v} K) (ι : K →+* ℂ) {q : ℕ} (hq : 0 < q)
    (hw : M.IsPureOfWeight ι q 1)
    (ht : ∀ m : ℕ, 0 < m →
      ‖ι (LinearMap.trace K _ (M.frobeniusEnd ^ (2 * m)))‖ ≤ 2 * (q : ℝ) ^ m) :
    Module.finrank K M.carrier ≤ 2 := by
  let r := M.frobeniusEnd.charpoly.roots.toList
  have hr : (↑r : Multiset K) = M.frobeniusEnd.charpoly.roots := Multiset.coe_toList _
  have hn (i : Fin r.length) : ‖ι (r.get i) ^ 2 / (q : ℂ)‖ = 1 := by
    have hm : r.get i ∈ M.frobeniusEnd.charpoly.roots := by
      rw [← hr]
      exact r.get_mem i
    rw [norm_div, norm_pow, Complex.norm_natCast,
      hw _ ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
        (Polynomial.isRoot_of_mem_roots hm)),
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), div_self (by positivity)]
  let z (i : Fin r.length) : Circle :=
    ⟨ι (r.get i) ^ 2 / (q : ℂ), mem_sphere_zero_iff_norm.mpr (hn i)⟩
  rw [← LinearMap.card_roots_charpoly M.frobeniusEnd, ← hr, Multiset.coe_card]
  apply card_le_of_unit_power_sums z
  intro m hm
  have h := ht m hm
  rw [LinearMap.trace_pow_eq_sum_pow_roots_charpoly, ← hr, map_multiset_sum,
    Multiset.map_map, Multiset.map_coe, Multiset.sum_coe] at h
  have e : (r.map (ι ∘ fun x ↦ x ^ (2 * m))).sum =
      ∑ i, ι (r.get i) ^ (2 * m) := by
    rw [← List.sum_ofFn, show (fun i ↦ ι (r.get i) ^ (2 * m)) =
        (ι ∘ fun x ↦ x ^ (2 * m)) ∘ r.get by ext; simp,
      ← List.map_ofFn, List.ofFn_get]
  rw [e] at h
  change ‖∑ i, (ι (r.get i) ^ 2 / (q : ℂ)) ^ m‖ ≤ 2
  simp only [div_pow, ← pow_mul, ← Finset.sum_div, norm_div, norm_pow, Complex.norm_natCast]
  exact (div_le_iff₀ (by positivity)).mpr h

private theorem rank_two {K : Type*} [Field K] [IsAlgClosed K]
    (M : FrobeniusModule.{v} K) (ι : K →+* ℂ) {q : ℕ} (hq : q % 2 = 1)
    (hw : M.IsPureOfWeight ι q 1)
    (ht : ∀ m : ℕ, 0 < m →
      ‖ι (LinearMap.trace K _ (M.frobeniusEnd ^ (2 * m)))‖ ≤ 2 * (q : ℝ) ^ m ∧
      ∃ a : ℤ, a % 4 = 2 ∧ ι (LinearMap.trace K _ (M.frobeniusEnd ^ (2 * m))) = a) :
    Module.finrank K M.carrier = 2 := by
  have hu := rank_le_two M ι (by omega : 0 < q) hw (fun m hm ↦ (ht m hm).1)
  obtain ⟨a, ha, h⟩ := (ht 1 one_pos).2
  rw [mul_one, LinearMap.trace_pow_eq_sum_pow_roots_charpoly] at h
  have hc := LinearMap.card_roots_charpoly M.frobeniusEnd
  by_contra he
  rcases (show M.frobeniusEnd.charpoly.roots.card = 0 ∨
      M.frobeniusEnd.charpoly.roots.card = 1 by omega) with hc' | hc'
  · rw [Multiset.card_eq_zero.mp hc'] at h
    simp at h
    have : a = 0 := by exact_mod_cast h.symm
    omega
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hc'
  have hm : x ∈ M.frobeniusEnd.charpoly.roots := by simp [hx]
  have hn := hw x ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    (Polynomial.isRoot_of_mem_roots hm))
  have hh := congrArg norm h
  rw [hx, Multiset.map_singleton, Multiset.sum_singleton, map_pow, norm_pow, hn,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), Complex.norm_intCast] at hh
  have : (q : ℤ) = |a| := by exact_mod_cast hh
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at this
    omega
  · rw [abs_of_nonpos h] at this
    omega

section Geometry

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime]
  [Fact (ringChar k₀ ≠ l)] (a : k₀) (h₀ : a ≠ 0) (h₁ : a ≠ 1)

/-- The degree-one closed point under a rational parameter. -/
def parameterPoint (h₀ : a ≠ 0) (h₁ : a ≠ 1) : (legendreBase k₀).finitePoints :=
  WeilSheaf.finitePointOfFieldPoint (legendreBasePoint k₀ a h₀ h₁)

theorem degree_parameterPoint :
    (legendreBase k₀ ↘ Spec (.of k₀)).degreeOver (parameterPoint a h₀ h₁).val = 1 :=
  Nat.eq_one_of_dvd_one (WeilSheaf.degreeOver_finitePointOfFieldPoint_dvd _)

private theorem baseSection_eq_point (z : Spec (.of k₀)) :
    baseSection a h₀ h₁ z = (parameterPoint a h₀ h₁).val := by
  unfold parameterPoint
  rw [← extensionPoint_one]
  apply congrArg (baseSection a h₀ h₁).base
  exact Subsingleton.elim _ _

private theorem trace_pow (m : ℕ) :
    LinearMap.trace (PadicAlgCl l) _
      (((legendreSheaf k₀ l).stalk (parameterPoint a h₀ h₁)).frobeniusEnd ^ m) =
    (legendreSheaf k₀ l).traceFunction m (extensionPoint a h₀ h₁ m) := by
  rw [WeilSheaf.traceFunction_eq_trace_frobeniusEnd_stalk_pow _ _ _ (parameterPoint a h₀ h₁)
    (baseSection_eq_point a h₀ h₁ _), degree_parameterPoint, Nat.div_one]

private theorem rev_eq {K : Type*} [Field K] [CharZero K]
    (M N : FrobeniusModule.{v} K)
    (ht : ∀ m : ℕ, 1 ≤ m → LinearMap.trace K _ (M.frobeniusEnd ^ m) =
      LinearMap.trace K _ (N.frobeniusEnd ^ m)) :
    M.frobeniusEnd.charpolyRev = N.frobeniusEnd.charpolyRev := by
  have h := LinearMap.charpolyRev_eq_prod_expand_of_trace_pow_eq M.frobeniusEnd
    ({()} : Finset Unit) (W := fun _ ↦ N.carrier) (fun _ ↦ N.frobeniusEnd)
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (fun m hm ↦ by simpa using ht m (by omega))
  simpa using h

/-- Proper base change identifies the reciprocal characteristic polynomial of the stalk. -/
theorem charpolyRev_eq_cohomology :
    ((legendreSheaf k₀ l).stalk (parameterPoint a h₀ h₁)).frobeniusEnd.charpolyRev =
      ((WeilSheaf.adicConstant k₀ l (legendreFiber a h₀)).cohomology 1).frobeniusEnd.charpolyRev :=
  rev_eq _ _ fun m hm ↦ (trace_pow a h₀ h₁ m).trans
    (traceFunction_eq_trace_cohomology a h₀ h₁ hm)

theorem traceFunction_one (F : WeilSheaf k₀ l (legendreBase k₀)) :
    F.traceFunction 1 (legendreBasePoint k₀ a h₀ h₁) =
      LinearMap.trace (PadicAlgCl l) _ (F.stalk (parameterPoint a h₀ h₁)).frobeniusEnd := by
  rw [WeilSheaf.traceFunction_eq_trace_frobeniusEnd_stalk_pow _ _ _ (parameterPoint a h₀ h₁)
    rfl, degree_parameterPoint, Nat.div_one, pow_one]

variable [Fact (ringChar k₀ ≠ 2)]

private theorem special_rank (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
    (h₀ : (-1 : k₀) ≠ 0) (h₁ : (-1 : k₀) ≠ 1) :
    Module.finrank (PadicAlgCl l)
      ((legendreSheaf k₀ l).stalk (parameterPoint (-1 : k₀) h₀ h₁)).carrier = 2 := by
  classical
  let x := parameterPoint (-1 : k₀) h₀ h₁
  let := Fintype.ofFinite k₀
  have hq : Nat.card k₀ % 2 = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.odd_card_of_char_ne_two Fact.out
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex l
  have hw := isPunctuallyPureOfWeight_legendreSheaf k₀ l ι x
  rw [Scheme.Hom.residueCard, degree_parameterPoint, pow_one] at hw
  apply rank_two _ ι hq hw
  intro m hm
  let L := FiniteField.galoisExtension k₀ (2 * m)
  let : Finite L := Module.finite_of_finite k₀
  let : Fintype L := Fintype.ofFinite L
  have hc : Fintype.card L = Nat.card k₀ ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card]
    exact FiniteField.nat_card_galoisExtension k₀ _ (by omega)
  have hL : Fintype.card L % 4 = 1 := by
    rw [hc, pow_mul, Nat.pow_mod, show Nat.card k₀ ^ 2 % 4 = 1 by
      rw [Nat.pow_mod]
      have h : Nat.card k₀ % 4 = 1 ∨ Nat.card k₀ % 4 = 3 := by omega
      rcases h with h | h <;> rw [h]]
    simp
  have he := traceFunction_legendreSheaf_extension (l := l) (-1 : k₀) h₀ h₁
    (by omega : 1 ≤ 2 * m)
  rw [← trace_pow] at he
  have hs (t : L) : quadraticChar L (t * (t - 1) * (t - algebraMap k₀ L (-1))) =
      quadraticChar L (t * (1 - t ^ 2)) := by
    rw [map_neg, map_one, show t * (t - 1) * (t - -1) = -1 * (t * (1 - t ^ 2)) by ring,
      map_mul, Basic.quadraticChar_neg_one_of_card_mod_four hL, one_mul]
  unfold x
  rw [he, map_neg, map_sum]
  have hsum : (∑ t : L,
      (quadraticChar L (t * (t - 1) * (t - algebraMap k₀ L (-1))) : ℂ)) =
      ∑ t : L, (quadraticChar L (t * (1 - t ^ 2)) : ℂ) :=
    Finset.sum_congr rfl fun t _ ↦ congrArg (Int.cast : ℤ → ℂ) (hs t)
  simp only [map_intCast]
  rw [hsum]
  refine ⟨?_, -∑ t : L, quadraticChar L (t * (1 - t ^ 2)), ?_, by push_cast; rfl⟩
  · rw [norm_neg]
    apply (norm_specialSum_le hL).trans_eq
    rw [hc, mul_comm 2 m, pow_mul, Nat.cast_pow, Nat.cast_pow, Real.sqrt_sq (by positivity)]
  · have := specialSum_mod_four hL
    omega

/-- Lissity on the geometrically irreducible punctured line transports the rank computed
at the parameter `-1` to every stalk. -/
theorem finrank_stalk_legendreSheaf (k₀ : Type u) [Field k₀] [Finite k₀]
    [Fact (ringChar k₀ ≠ 2)] (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
    (x : (legendreBase k₀).finitePoints) :
    Module.finrank (PadicAlgCl l) ((legendreSheaf k₀ l).stalk x).carrier = 2 := by
  let _ := Fintype.ofFinite k₀
  have hF := isLisse_legendreSheaf k₀ l
  have : IrreducibleSpace (legendreBase k₀ ↘ Spec (.of k₀)).geometricFiber :=
    (NecklaceMC.puncturedDatum _ _ hF).irreducibleSpace_geometricFiber
  have hn := neg_one_ne (Fact.out : ringChar k₀ ≠ 2)
  have hz : (-1 : k₀) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let s := (legendreBase k₀ ↘ Spec (.of k₀)).geometricFiberPointOfFinitePoint
  exact (ProEtale.IsAdicLisseSheaf.finrank_geometricStalkFunctor_eq hF
    (s x) (s (parameterPoint _ hz hn))).trans (special_rank l hz hn)

/-- The Frobenius determinant at a rational parameter, by the alternating pairing on
the first cohomology of the fiber. -/
theorem det_frob_legendreSheaf :
    LinearMap.det ((legendreSheaf k₀ l).stalk (parameterPoint a h₀ h₁)).frobeniusEnd =
      (Nat.card k₀ : PadicAlgCl l) := by
  let M := (legendreSheaf k₀ l).stalk (parameterPoint a h₀ h₁)
  let N := (WeilSheaf.adicConstant k₀ l (legendreFiber a h₀)).cohomology 1
  have h := charpolyRev_eq_cohomology (l := l) a h₀ h₁
  have hM : IsUnit (LinearMap.det M.frobeniusEnd) := LinearEquiv.isUnit_det' M.frobenius
  have hN : IsUnit (LinearMap.det N.frobeniusEnd) := LinearEquiv.isUnit_det' N.frobenius
  change M.frobeniusEnd.charpolyRev = N.frobeniusEnd.charpolyRev at h
  have hd := congrArg Polynomial.natDegree h
  have hr : Module.finrank (PadicAlgCl l) M.carrier = 2 := finrank_stalk_legendreSheaf _ _ _
  rw [LinearMap.natDegree_charpolyRev hM, LinearMap.natDegree_charpolyRev hN, hr] at hd
  have ht := congrArg Polynomial.leadingCoeff h
  have := smooth_legendreFiber a h₀ h₁
  have hn : LinearMap.det N.frobeniusEnd = Nat.card k₀ :=
    Scheme.det_frobeniusEnd_cohomology_one_of_finrank_eq_two k₀ l (legendreFiber a h₀) hd.symm
  rw [LinearMap.leadingCoeff_charpolyRev hM, LinearMap.leadingCoeff_charpolyRev hN,
    hn, hr, ← hd, neg_one_sq, one_mul, one_mul] at ht
  exact ht

open Polynomial in
/-- The characteristic polynomial on the degree-one stalk over a rational parameter. -/
theorem charpoly_frob_legendreSheaf [Fintype k₀] [DecidableEq k₀] :
    ((legendreSheaf k₀ l).stalk (parameterPoint a h₀ h₁)).frobeniusEnd.charpoly =
      X ^ 2 - C (-∑ t : k₀, (quadraticChar k₀ (t * (t - 1) * (t - a)) : PadicAlgCl l)) * X +
        C (Fintype.card k₀ : PadicAlgCl l) := by
  let b := Module.finBasisOfFinrankEq (PadicAlgCl l) _
    (finrank_stalk_legendreSheaf k₀ l (parameterPoint a h₀ h₁))
  rw [← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly_fin_two,
    ← LinearMap.trace_eq_matrix_trace, LinearMap.det_toMatrix,
    ← traceFunction_one, traceFunction_legendreSheaf, det_frob_legendreSheaf,
    Nat.card_eq_fintype_card]

end Geometry

section GeometricRank

variable {k₀ : Type u} [Field k₀] [Finite k₀] [Fact (ringChar k₀ ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

private lemma geometric_rank {F : WeilSheaf k₀ l (legendreBase k₀)} (hF : F.IsLisse)
    (s : Spec (.of (AlgebraicClosure k₀)) ⟶ (legendreBase k₀ ↘ Spec (.of k₀)).geometricFiber)
    {r : ℕ} (hr : ∀ x, Module.finrank (PadicAlgCl l) (F.stalk x).carrier = r) :
    Module.finrank (PadicAlgCl l) ((WeilCoefficients.toModuleCat l).obj (F.stalkObj s)) = r := by
  let _ := Fintype.ofFinite k₀
  have : IrreducibleSpace (legendreBase k₀ ↘ Spec (.of k₀)).geometricFiber :=
    (NecklaceMC.puncturedDatum _ _ hF).irreducibleSpace_geometricFiber
  let x := parameterPoint (-1 : k₀) (neg_ne_zero.mpr one_ne_zero) (neg_one_ne Fact.out)
  exact (ProEtale.IsAdicLisseSheaf.finrank_geometricStalkFunctor_eq hF s
    ((legendreBase k₀ ↘ Spec (.of k₀)).geometricFiberPointOfFinitePoint x)).trans (hr x)

theorem finrank_stalkObj_legendreSheaf
    (s : Spec (.of (AlgebraicClosure k₀)) ⟶ (legendreBase k₀ ↘ Spec (.of k₀)).geometricFiber) :
    Module.finrank (PadicAlgCl l)
      ((WeilCoefficients.toModuleCat l).obj ((legendreSheaf k₀ l).stalkObj s)) = 2 :=
  geometric_rank (isLisse_legendreSheaf k₀ l) s (finrank_stalk_legendreSheaf k₀ l)

end GeometricRank

section Swap

open MonoidalCategory Limits Functor.LaxMonoidal
open scoped TensorProduct

universe w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]
  [SymmetricCategory C] [IsCommMonObj A] [Abelian C] [MonoidalPreadditive C]
  [IsGrothendieckAbelian.{v} C]
  [∀ X : C, PreservesColimitsOfSize.{v, v} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{v, v} (MonoidalCategory.tensorRight X)]
  {R : Type w} [CommRing R] (Φ : C ⥤ ModuleCat.{w} R) [Φ.LaxBraided]

open CategoryTheory.Mod in
private lemma pairing_comp (M N K : Mod C A)
    (g : Φ.obj ((ihom N).obj K).X) (f : Φ.obj ((ihom M).obj N).X) (x : Φ.obj M.X) :
    evaluationPairing Φ M K (evaluationPairing Φ ((ihom M).obj N) ((ihom M).obj K)
      ((Φ.map (ihomComp M N K).hom).hom g) f) x =
    evaluationPairing Φ N K g (evaluationPairing Φ M N f x) := by
  have h := congrArg (fun m ↦ (μ Φ _ _ ▷ Φ.obj M.X ≫ μ Φ _ _ ≫ Φ.map m).hom
    ((g ⊗ₜ f) ⊗ₜ x)) (uncurryHom_ihomComp M N K)
  simp only [uncurryHom, ihomCompUncurried, Functor.map_comp,
    ← μ_natural_left_assoc, associativity_assoc, ← μ_natural_right_assoc] at h
  rw [← comp_whiskerRight_assoc, ← μ_natural_left_assoc] at h
  exact h

open CategoryTheory.Mod in
private lemma pairing_swap (D K : Mod C A)
    (f : Φ.obj ((ihom D).obj ((ihom D).obj K)).X) (x y : Φ.obj D.X) :
    evaluationPairing Φ D K (evaluationPairing Φ D ((ihom D).obj K)
      ((Φ.map (ihomSwap D D K).hom).hom f) x) y =
    evaluationPairing Φ D K (evaluationPairing Φ D ((ihom D).obj K) f y) x := by
  rw [ihomSwap, evaluationPairing_transpose, Mod.comp_hom', Functor.map_comp,
    ModuleCat.comp_apply, pairing_comp, evaluationPairing_transpose, Mod.id_hom',
    Φ.map_id, ModuleCat.id_apply]

end Swap

section Tensors

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime]
  [Fact (ringChar k₀ ≠ l)] {X : Scheme.{u}} [X.Over (Spec (.of k₀))]
  {F : WeilSheaf k₀ l X} (hF : F.IsLisse)

local notation "L" => PadicAlgCl l
local notation "D" => F.dual hF
local notation "T" => F.tensorPow hF
local notation "hs" x =>
  Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow
    (X ↘ Spec (CommRingCat.of k₀)) x
local notation "pt" x =>
  Scheme.Hom.geometricFiberPointOfFinitePoint (X ↘ Spec (CommRingCat.of k₀)) x

/-- The map on a closed stalk. -/
abbrev onStalk (x : X.finitePoints) {G H : WeilSheaf k₀ l X} (f : G ⟶ H) :
    (G.stalk x).carrier →ₗ[L] (H.stalk x).carrier :=
  WeilSheaf.stalkAtMap _ _ (hs x) f

variable (x : X.finitePoints)

def homEquiv {K : Type} [Field K] {A B C : FrobeniusModule.{v} K}
    (e : A.Equiv (B.linearHom C)) :
    A.carrier ≃ₗ[K] (B.carrier →ₗ[K] C.carrier) := e.toLinearEquiv

def tensorStalkEquiv (G : WeilSheaf k₀ l X) :
    ((F.tensorObj G hF).stalk x).Equiv (((D).stalk x).linearHom (G.stalk x)) :=
  WeilSheaf.stalkAtTensorObjEquiv _ _ (hs x) hF G

local notation:max "ev " G:max => homEquiv (tensorStalkEquiv hF x G)

private def nextMap {G H : WeilSheaf k₀ l X} (g : G ⟶ H) :
    F.tensorObj G hF ⟶ F.tensorObj H hF :=
  ObjectProperty.homMk ((ProEtaleWeilSheaf.ihomFunctor k₀ l X (D).obj).map g.hom)

private theorem ev_next {G H : WeilSheaf k₀ l X} (g : G ⟶ H)
    (v : ((F.tensorObj G hF).stalk x).carrier) (d : ((D).stalk x).carrier) :
    ev H (onStalk x (nextMap hF g) v) d = onStalk x g (ev G v d) :=
  CategoryTheory.Mod.evaluationPairing_naturality (ProEtale.stalkFunctor l (pt x))
    (D).obj.carrier g.hom.hom.f v d

private def swapMap (G : WeilSheaf k₀ l X) :
    F.tensorObj (F.tensorObj G hF) hF ⟶ F.tensorObj (F.tensorObj G hF) hF :=
  ObjectProperty.homMk ((ProEtaleWeilSheaf.ihomFunctorCompIhomFunctorIso
    (D).obj (D).obj).hom.app G.obj)

set_option maxRecDepth 4000 in
-- Comparing the underlying iterated internal homs traverses both Weil structures.
attribute [local instance] Sheaf.symmetricCategory in
private theorem ev_swap (G : WeilSheaf k₀ l X)
    (v : ((F.tensorObj (F.tensorObj G hF) hF).stalk x).carrier) (d e : ((D).stalk x).carrier) :
    ev G (ev (F.tensorObj G hF) (onStalk x (swapMap hF G) v) d) e =
      ev G (ev (F.tensorObj G hF) v e) d :=
  pairing_swap (ProEtale.stalkFunctor l (pt x)) (D).obj.carrier G.obj.carrier v d e

def unitCoord :
    ((WeilSheaf.adicConstant k₀ l X).stalk x).carrier ≃ₗ[L] L :=
  LinearEquiv.ofFinrankEq _ _
    ((ProEtale.finrank_geometricStalkFunctor_unit (l := l) (pt x)).trans
      (Module.finrank_self _).symm)

/-- Evaluate a tensor on a tuple of covectors. -/
def coord : ∀ n : ℕ, (Fin n → ((D).stalk x).carrier) →
    ((T n).stalk x).carrier →ₗ[L] L
  | 0, _ => (unitCoord x).toLinearMap
  | n + 1, t => (coord n (Fin.tail t)).comp
    ((LinearMap.applyₗ (R := L) (t 0)).comp (ev (T n)).toLinearMap)

private theorem coord_succ {n : ℕ} (t : Fin (n + 1) → ((D).stalk x).carrier)
    (v : ((T (n + 1)).stalk x).carrier) :
    coord hF x (n + 1) t v = coord hF x n (Fin.tail t) (ev (T n) v (t 0)) := by
  rw [coord]
  rfl

private lemma swap_tail {n : ℕ} {V : Type*} (t : Fin (n + 1) → V) (i j : Fin n) :
    Fin.tail (t ∘ Equiv.swap i.succ j.succ) = Fin.tail t ∘ Equiv.swap i j := by
  funext k
  exact congrArg t (Fin.succ_injective _ |>.map_swap i j k).symm

/-- A morphism permutes the tensor factors if it does so on all tuples of covectors. -/
def Permutes {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : T n ⟶ T n) : Prop :=
  ∀ (x : X.finitePoints) (t : Fin n → ((D).stalk x).carrier) (v : ((T n).stalk x).carrier),
    coord hF x n t (onStalk x g v) = coord hF x n (t ∘ σ) v

set_option maxRecDepth 4000 in
-- Unfold two successive tensor powers to apply the internal hom swap.
private theorem adjacent : ∀ (n : ℕ) (i : Fin n),
    ∃ g, Permutes hF (Equiv.swap i.castSucc i.succ) g := by
  intro n
  induction n with
  | zero => exact fun i ↦ i.elim0
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨swapMap hF (T n), fun x t v ↦ ?_⟩
      rw [coord_succ, coord_succ, coord_succ, coord_succ]
      have ht : Fin.tail (Fin.tail (t ∘ Equiv.swap 0 (0 : Fin (n + 1)).succ)) =
          Fin.tail (Fin.tail t) := by
        funext i
        exact congrArg t (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun e ↦ Fin.succ_ne_zero i (Fin.succ_injective _ e)))
      rw [Fin.castSucc_zero, ht, Function.comp_apply, Equiv.swap_apply_left,
        show Fin.tail (t ∘ Equiv.swap 0 (0 : Fin (n + 1)).succ) 0 = t 0 from
          congrArg t (Equiv.swap_apply_right _ _)]
      exact congrArg (coord hF x n (Fin.tail (Fin.tail t)))
        (ev_swap hF x (T n) v (t 0) (Fin.tail t 0))
    | succ i =>
      obtain ⟨g, hg⟩ := ih i
      refine ⟨nextMap hF g, fun x t v ↦ ?_⟩
      rw [coord_succ (n := n + 1), coord_succ (n := n + 1), Fin.castSucc_succ, swap_tail,
        Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
          (Fin.succ_ne_zero _).symm]
      exact (congrArg (coord hF x (n + 1) (Fin.tail t))
        (ev_next hF x g v (t 0))).trans (hg x (Fin.tail t) _)

private lemma onStalk_id (G : WeilSheaf k₀ l X) (v : (G.stalk x).carrier) :
    onStalk x (𝟙 G) v = v := WeilSheaf.stalkAtMap_id _ _ (hs x) G v

theorem exists_permMap {n : ℕ} (σ : Equiv.Perm (Fin n)) : ∃ g, Permutes hF σ g := by
  cases n with
  | zero =>
    refine ⟨𝟙 _, fun x t v ↦ ?_⟩
    rw [onStalk_id, Subsingleton.elim (t ∘ σ) t]
  | succ n =>
    have hh : σ ∈ Submonoid.closure
        (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hh using Submonoid.closure_induction with
    | mem σ h =>
      obtain ⟨i, rfl⟩ := h
      exact adjacent hF n i
    | one =>
      refine ⟨𝟙 _, fun x t v ↦ ?_⟩
      rw [onStalk_id]
      rfl
    | mul σ τ _ _ hσ hτ =>
      obtain ⟨f, hf⟩ := hσ
      obtain ⟨g, hg⟩ := hτ
      refine ⟨g ≫ f, fun x t v ↦ ?_⟩
      have hc : onStalk x (g ≫ f) v = onStalk x f (onStalk x g v) :=
        WeilSheaf.stalkAtMap_comp _ _ (hs x) g f v
      rw [hc, hf, hg]
      rfl

/-- The action of a permutation on a tensor power. -/
def permMap {n : ℕ} (σ : Equiv.Perm (Fin n)) : T n ⟶ T n :=
  (exists_permMap hF σ).choose

/-- Average over all permutations, including the empty permutation in degree zero. -/
def symmetrizer (n : ℕ) : T n ⟶ T n :=
  (∑ σ : Equiv.Perm (Fin n), permMap hF σ) ≫
    WeilSheaf.smulEnd (n.factorial : L)⁻¹ (T n)

variable [LocallyOfFiniteType (X ↘ Spec (.of k₀))]

/-- The symmetric power of a lisse Weil sheaf. -/
abbrev symPowerSheaf (F : WeilSheaf k₀ l X) (hF : F.IsLisse) (k : ℕ) : WeilSheaf k₀ l X :=
  Limits.image (symmetrizer hF k)

theorem isPunctuallyPureOfWeight_symPowerSheaf {ι : L →+* ℂ} {w : ℝ}
    (hw : F.IsPunctuallyPureOfWeight ι w) (k : ℕ) :
    (symPowerSheaf F hF k).IsPunctuallyPureOfWeight ι (k * w) := by
  apply WeilSheaf.IsPunctuallyPureOfWeight.of_mono (Limits.image.ι (symmetrizer hF k))
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact WeilSheaf.isPunctuallyPureOfWeight_adicConstant
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) * w = w + k * w by push_cast; ring]
    exact hw.tensorObj hF ih

omit [LocallyOfFiniteType (X ↘ Spec (.of k₀))] in
open scoped AlgebraicGeometry.ProEtale in
private lemma onStalk_smul (G : WeilSheaf k₀ l X) (a : L) (v : (G.stalk x).carrier) :
    onStalk x (WeilSheaf.smulEnd a G) v = a • v := by
  have : (Sheaf.Γ (Scheme.ProEt.topology (Spec (.of (AlgebraicClosure k₀))))
      (WeilCoefficients.{u} l)).Linear (ULift.{u + 1} L) :=
    (constantSheafΓAdj _ _).right_adjoint_linear
  have he := congrArg CategoryTheory.Mod.Hom.hom
    (ProEtale.AdicSheaf.adicUpperStar_map_smul (pt x) (ULift.up a) G.obj.carrier)
  rw [ProEtale.adicUpperStar_map_hom, ProEtale.AdicSheaf.smul_hom,
    ProEtale.AdicSheaf.smul_hom] at he
  change ((WeilCoefficients.toModuleCat l).map
    ((Sheaf.Γ _ _).map (((pt x)^*[WeilCoefficients.{u} l]).map
      (ULift.up a • 𝟙 G.obj.carrier.X)))).hom v = _
  rw [he]
  erw [Functor.map_smul (Sheaf.Γ _ (WeilCoefficients.{u} l)) (ULift.up a),
    CategoryTheory.Functor.map_id]
  rfl

omit [LocallyOfFiniteType (X ↘ Spec (.of k₀))] in
private lemma onStalk_sum {I : Type*} (s : Finset I) (G : WeilSheaf k₀ l X)
    (f : I → (G ⟶ G)) (v : (G.stalk x).carrier) :
    onStalk x (∑ i ∈ s, f i) v = ∑ i ∈ s, onStalk x (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact WeilSheaf.stalkAtMap_zero _ _ (hs x) v
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact WeilSheaf.stalkAtMap_add _ _ (hs x) _ _ _

omit [LocallyOfFiniteType (X ↘ Spec (.of k₀))] in
theorem coord_symmetrizer {n : ℕ} (t : Fin n → ((D).stalk x).carrier)
    (v : ((T n).stalk x).carrier) :
    coord hF x n t (onStalk x (symmetrizer hF n) v) =
      (n.factorial : L)⁻¹ * ∑ σ : Equiv.Perm (Fin n), coord hF x n (t ∘ σ) v := by
  have hc : onStalk x (symmetrizer hF n) v =
      onStalk x (WeilSheaf.smulEnd (n.factorial : L)⁻¹ (T n))
        (onStalk x (∑ σ : Equiv.Perm (Fin n), permMap hF σ) v) :=
    WeilSheaf.stalkAtMap_comp _ _ (hs x) _ _ _
  rw [hc, onStalk_smul, onStalk_sum, map_smul, smul_eq_mul, map_sum]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ ↦
    (exists_permMap hF σ).choose_spec x t v)

omit [LocallyOfFiniteType (X ↘ Spec (.of k₀))] in
/-- Evaluations of a tensor on basis covectors give all its coordinates. -/
theorem bijective_coord {I : Type*} (b : Module.Basis I L ((D).stalk x).carrier) (n : ℕ) :
    Function.Bijective (fun v : ((T n).stalk x).carrier ↦
      fun w : Fin n → I ↦ coord hF x n (b ∘ w) v) := by
  induction n with
  | zero =>
    constructor
    · intro v v' h
      exact (unitCoord x).injective (congrFun h Fin.elim0)
    · intro f
      refine ⟨(unitCoord x).symm (f Fin.elim0), funext fun w ↦ ?_⟩
      rw [Subsingleton.elim w (Fin.elim0 : Fin 0 → I)]
      exact (unitCoord x).apply_symm_apply _
  | succ n ih =>
    constructor
    · intro v v' h
      apply (ev (T n)).injective
      apply b.ext
      intro i
      apply ih.1
      funext w
      have he := congrFun h (Fin.cons i w)
      simp only [coord_succ, Function.comp_apply, Fin.cons_zero,
        show Fin.tail (b ∘ Fin.cons i w) = b ∘ w from funext fun j ↦
          congrArg b (Fin.cons_succ (α := fun _ ↦ I) i w j)] at he
      exact he
    · intro f
      choose y hy using fun i : I ↦ ih.2 (fun w ↦ f (Fin.cons i w))
      refine ⟨(ev (T n)).symm (b.constr L y), funext fun w ↦ ?_⟩
      dsimp only
      erw [coord_succ, LinearEquiv.apply_symm_apply, Function.comp_apply,
        Module.Basis.constr_basis]
      have he := congrFun (hy (w 0)) (Fin.tail w)
      dsimp only at he
      rw [Fin.cons_self_tail] at he
      exact he

/-- Evaluation of the inclusion of the symmetric power. -/
def symCoord (n : ℕ) (t : Fin n → ((D).stalk x).carrier) :
    ((symPowerSheaf F hF n).stalk x).carrier →ₗ[L] L :=
  (coord hF x n t).comp (onStalk x (Limits.image.ι (symmetrizer hF n)))

private lemma symCoord_perm {n : ℕ} (t : Fin n → ((D).stalk x).carrier)
    (σ : Equiv.Perm (Fin n)) (v : ((symPowerSheaf F hF n).stalk x).carrier) :
    symCoord hF x n (t ∘ σ) v = symCoord hF x n t v := by
  have sur : Function.Surjective
      (onStalk x (Limits.factorThruImage (symmetrizer hF n))) :=
    WeilSheaf.surjective_stalkMap (pt x) _
  obtain ⟨u, hu⟩ := sur v
  have he : onStalk x (Limits.image.ι (symmetrizer hF n)) v =
      onStalk x (symmetrizer hF n) u := by
    rw [← hu]
    exact (WeilSheaf.stalkAtMap_comp _ _ (hs x) _ _ u).symm.trans
      (congrArg (fun f ↦ onStalk x f u) (Limits.image.fac _))
  rw [symCoord, symCoord, LinearMap.comp_apply, LinearMap.comp_apply, he,
    coord_symmetrizer, coord_symmetrizer]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl

/-- Averaging twice is averaging once. Equality on closed stalks detects equality of maps. -/
theorem symmetrizer_idempotent (n : ℕ) :
    symmetrizer hF n ≫ symmetrizer hF n = symmetrizer hF n := by
  let e := symmetrizer hF n
  apply sub_eq_zero.mp
  apply WeilSheaf.eq_zero_of_forall_stalkAtMap
  intro x v
  have h (t : Fin n → ((D).stalk x).carrier) (σ : Equiv.Perm (Fin n)) :
      coord hF x n (t ∘ σ) (onStalk x e v) = coord hF x n t (onStalk x e v) := by
    unfold e
    rw [coord_symmetrizer, coord_symmetrizer]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl
  have he : onStalk x (e ≫ e) v = onStalk x e v := by
    have hc : onStalk x (e ≫ e) v = onStalk x e (onStalk x e v) :=
      WeilSheaf.stalkAtMap_comp _ _ (hs x) e e v
    rw [hc]
    apply (bijective_coord hF x (Module.finBasis L _) n).1
    funext w
    dsimp only
    change coord hF x n _ (onStalk x (symmetrizer hF n) (onStalk x e v)) = _
    rw [coord_symmetrizer hF x _ (onStalk x e v)]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) _
  change onStalk x ((e ≫ e) - e) v = 0
  have ha : onStalk x ((e ≫ e) - e) v + onStalk x e v =
      onStalk x (((e ≫ e) - e) + e) v :=
    (WeilSheaf.stalkAtMap_add _ _ (hs x) _ _ _).symm
  rw [sub_add_cancel, he] at ha
  exact add_right_cancel (ha.trans (zero_add _).symm)

/-- Splitting the image of a projector. -/
def imageRetract {C : Type*} [Category* C] [Abelian C] {Y : C}
    (e : Y ⟶ Y) (he : e ≫ e = e) : Retract (Limits.image e) Y where
  i := Limits.image.ι e
  r := Limits.factorThruImage e
  retract := by
    apply (cancel_epi (Limits.factorThruImage e)).mp
    apply (cancel_mono (Limits.image.ι e)).mp
    rw [Category.comp_id, Category.assoc, Category.assoc, Limits.image.fac,
      Limits.image.fac_assoc, he]

/-- The symmetric power splits off the tensor power. -/
def symPowerRetract (k : ℕ) : Retract (symPowerSheaf F hF k) (T k) :=
  imageRetract (symmetrizer hF k) (symmetrizer_idempotent hF k)

theorem isLisse_symPowerSheaf (k : ℕ) : (symPowerSheaf F hF k).IsLisse :=
  ProEtale.IsAdicLisseSheaf.of_retract
    ((symPowerRetract hF k).map (WeilSheaf.carrierFunctor k₀ l X)) (F.isLisse_tensorPow hF k)

end Tensors

section Words

/-- Number of copies of the second basis covector in a tensor coordinate. -/
def ones {n : ℕ} (w : Fin n → Fin 2) : ℕ := ∑ i, if w i = 1 then 1 else 0

private theorem ones_le {n : ℕ} (w : Fin n → Fin 2) : ones w ≤ n := by
  rw [ones, Finset.sum_boole]
  simpa using Finset.card_filter_le Finset.univ (fun i ↦ w i = 1)

private theorem ones_perm {n : ℕ} (w : Fin n → Fin 2) (σ : Equiv.Perm (Fin n)) :
    ones (w ∘ σ) = ones w :=
  Fintype.sum_equiv σ _ _ fun _ ↦ rfl

private theorem ones_succ {n : ℕ} (w : Fin (n + 1) → Fin 2) :
    ones w = (if w 0 = 1 then 1 else 0) + ones (Fin.tail w) :=
  Fin.sum_univ_succ _

private theorem perm_of_ones {n : ℕ} {w u : Fin n → Fin 2} (h : ones w = ones u) :
    ∃ σ : Equiv.Perm (Fin n), w = u ∘ σ := by
  have hc : Fintype.card {i // w i = 1} = Fintype.card {i // u i = 1} := by
    simpa only [Fintype.card_subtype, ones, Finset.sum_boole, Nat.cast_id] using h
  have hz (t : Fin n → Fin 2) :
      Fintype.card {i // t i = 0} = n - Fintype.card {i // t i = 1} := by
    have he := Fintype.card_subtype_compl (fun i ↦ t i = 1)
    rw [Fintype.card_fin] at he
    rw [← he]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun i ↦ by omega))
  have hc' (c : Fin 2) : Fintype.card {i // w i = c} = Fintype.card {i // u i = c} := by
    fin_cases c
    · exact (hz w).trans ((congrArg (n - ·) hc).trans (hz u).symm)
    · exact hc
  let e := fun c ↦ Fintype.equivOfCardEq (hc' c)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i ↦ (Equiv.ofFiberEquiv_map e i).symm⟩

private theorem exists_word (n : ℕ) (j : Fin (n + 1)) :
    ∃ w : Fin n → Fin 2, ones w = j.val := by
  induction n with
  | zero => exact ⟨Fin.elim0, by simp [ones, Fin.eq_zero j]⟩
  | succ n ih =>
    cases j using Fin.cases with
    | zero => exact ⟨fun _ ↦ 0, by simp [ones]⟩
    | succ j =>
      obtain ⟨w, hw⟩ := ih j
      exact ⟨Fin.cons 1 w, by rw [ones_succ, Fin.tail_cons, Fin.cons_zero, hw]; simp [add_comm]⟩

private def word {n : ℕ} (j : Fin (n + 1)) : Fin n → Fin 2 := (exists_word n j).choose

private theorem ones_word {n : ℕ} (j : Fin (n + 1)) : ones (word j) = j.val :=
  (exists_word n j).choose_spec

end Words

section Binary

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime]
  [Fact (ringChar k₀ ≠ l)] {X : Scheme.{u}} [X.Over (Spec (.of k₀))]
  [LocallyOfFiniteType (X ↘ Spec (.of k₀))]
  {F : WeilSheaf k₀ l X} (hF : F.IsLisse) (x : X.finitePoints)

local notation "L" => PadicAlgCl l
local notation "V" => FrobeniusModule.carrier (WeilSheaf.stalk (WeilSheaf.dual F hF) x)
local notation "S" n => WeilSheaf.stalk (symPowerSheaf F hF n) x
local notation "hs" =>
  Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow
    (X ↘ Spec (CommRingCat.of k₀)) x
local notation "pt" =>
  Scheme.Hom.geometricFiberPointOfFinitePoint (X ↘ Spec (CommRingCat.of k₀)) x


private def readCoords (b : Module.Basis (Fin 2) L V) (n : ℕ) :
    (S n).carrier →ₗ[L] (Fin (n + 1) → L) :=
  LinearMap.pi fun j : Fin (n + 1) ↦ symCoord hF x n (b ∘ word j)

private theorem readCoords_apply (b : Module.Basis (Fin 2) L V)
    {n : ℕ} (w : Fin n → Fin 2) (v : (S n).carrier) :
    readCoords hF x b n v ⟨ones w, Nat.lt_succ_of_le (ones_le w)⟩ =
      symCoord hF x n (b ∘ w) v := by
  let j : Fin (n + 1) := ⟨ones w, Nat.lt_succ_of_le (ones_le w)⟩
  obtain ⟨σ, hσ⟩ := perm_of_ones (w := word j) (u := w) (ones_word j)
  change symCoord hF x n (b ∘ word j) v = _
  rw [hσ]
  exact symCoord_perm hF x (b ∘ w) σ v

private theorem readCoords_bijective (b : Module.Basis (Fin 2) L V)
    (n : ℕ) :
    Function.Bijective (readCoords hF x b n) := by
  constructor
  · intro u v huv
    apply WeilSheaf.injective_stalkMap (pt) (Limits.image.ι (symmetrizer hF n))
    apply (bijective_coord hF x b n).1
    funext w
    change symCoord hF x n (b ∘ w) u = symCoord hF x n (b ∘ w) v
    rw [← readCoords_apply, ← readCoords_apply, huv]
  · intro f
    obtain ⟨v, hv⟩ := (bijective_coord hF x b n).2
      (fun w ↦ f ⟨ones w, Nat.lt_succ_of_le (ones_le w)⟩)
    refine ⟨onStalk x (Limits.factorThruImage (symmetrizer hF n)) v, funext fun j ↦ ?_⟩
    have he : onStalk x (Limits.image.ι (symmetrizer hF n))
        (onStalk x (Limits.factorThruImage (symmetrizer hF n)) v) =
        onStalk x (symmetrizer hF n) v :=
      (WeilSheaf.stalkAtMap_comp _ _ hs _ _ v).symm.trans
        (congrArg (fun g ↦ onStalk x g v) (Limits.image.fac _))
    change coord hF x n (b ∘ word j) (onStalk x (Limits.image.ι (symmetrizer hF n))
      (onStalk x (Limits.factorThruImage (symmetrizer hF n)) v)) = _
    rw [he, coord_symmetrizer]
    have ha (σ : Equiv.Perm (Fin n)) : coord hF x n ((b ∘ word j) ∘ σ) v = f j := by
      refine (congrFun hv (word j ∘ σ)).trans (congrArg f (Fin.ext ?_))
      exact (ones_perm (word j) σ).trans (ones_word j)
    simp only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) _

private def binaryEquiv (b : Module.Basis (Fin 2) L V) (n : ℕ) :
    (S n).carrier ≃ₗ[L] (Fin (n + 1) → L) :=
  LinearEquiv.ofBijective (readCoords hF x b n) (readCoords_bijective hF x b n)

omit [LocallyOfFiniteType (X ↘ Spec (.of k₀))] in
private theorem dual_rank (hr : Module.finrank L (F.stalk x).carrier = 2) :
    Module.finrank L V = 2 := by
  obtain ⟨e⟩ := WeilSheaf.nonempty_equiv_stalk_dual hF x
  exact e.toLinearEquiv.finrank_eq.trans ((Subspace.dual_finrank_eq).trans hr)

/-- Symmetric tensors of rank two have one coordinate for each possible number of ones. -/
theorem finrank_stalk_symPowerSheaf_two (hr : Module.finrank L (F.stalk x).carrier = 2)
    (n : ℕ) : Module.finrank L (S n).carrier = n + 1 := by
  let b := Module.finBasisOfFinrankEq L V (dual_rank hF x hr)
  rw [(binaryEquiv hF x b n).finrank_eq, Module.finrank_pi, Fintype.card_fin]

end Binary

section Linear

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

private theorem triangular [IsAlgClosed K] (M : Module.End K E) (hr : Module.finrank K E = 2) :
    ∃ (b : Module.Basis (Fin 2) K E) (α β c : K),
      M (b 0) = β • b 0 ∧ M (b 1) = c • b 0 + α • b 1 ∧
      LinearMap.trace K _ M = α + β ∧ LinearMap.det M = α * β := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank K E)
  obtain ⟨β, hβ⟩ := Module.End.exists_eigenvalue M
  obtain ⟨v, hv⟩ := hβ.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
  obtain ⟨w, hw⟩ := (Submodule.span K {v}).exists_of_finrank_lt (by
    rw [finrank_span_singleton hv.2, hr]; decide)
  have hli : LinearIndependent K ![v, w] := by
    refine linearIndependent_fin2.mpr ⟨?_, fun a ha ↦ ?_⟩
    · change w ≠ 0
      rintro rfl
      exact hw 1 one_ne_zero (by simp)
    · change a • w = v at ha
      by_cases hz : a = 0
      · exact hv.2 (by simpa [hz] using ha.symm)
      exact hw a hz (by rw [ha]; exact Submodule.subset_span (by simp))
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hr])
  have hb : M (b 0) = β • b 0 := by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    exact hv.1
  let α := b.repr (M (b 1)) 1
  let c := b.repr (M (b 1)) 0
  refine ⟨b, α, β, c, hb, ?_, ?_, ?_⟩
  · simpa only [Fin.sum_univ_two] using (b.sum_repr (M (b 1))).symm
  · rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace, Fin.sum_univ_two]
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply, hb, α,
      add_comm]
  · rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hb, α, mul_comm]

/-- The complete homogeneous symmetric polynomial in two variables. -/
def twoSum (α β : K) (n : ℕ) := ∑ j ∈ Finset.range (n + 1), α ^ j * β ^ (n - j)

private theorem twoSum_succ (α β : K) (n : ℕ) :
    twoSum α β (n + 1) = α * twoSum α β n + β ^ (n + 1) := by
  rw [twoSum, Finset.sum_range_succ', twoSum, Finset.mul_sum]
  simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_zero, one_mul, pow_succ' α, mul_assoc]

theorem twoSum_add_two (α β : K) (n : ℕ) :
    twoSum α β (n + 2) = (α + β) * twoSum α β (n + 1) - α * β * twoSum α β n := by
  rw [twoSum_succ, twoSum_succ, pow_succ β (n + 1)]
  ring

/-- Trace recurrence for the symmetric powers of a two-dimensional endomorphism. -/
def symTrace (a d : K) : ℕ → K
  | 0 => 1
  | 1 => a
  | n + 2 => a * symTrace a d (n + 1) - d * symTrace a d n

theorem symTrace_eq_twoSum (α β : K) (n : ℕ) :
    symTrace (α + β) (α * β) n = twoSum α β n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [symTrace, twoSum]
  | one => rw [symTrace, twoSum_succ]; simp [twoSum]
  | more n h₀ h₁ => rw [symTrace, h₀, h₁, twoSum_add_two]

end Linear

section Action

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime]
  [Fact (ringChar k₀ ≠ l)] {X : Scheme.{u}} [X.Over (Spec (.of k₀))]
  {F : WeilSheaf k₀ l X} (hF : F.IsLisse) (x : X.finitePoints)

local notation "L" => PadicAlgCl l
local notation "V" => FrobeniusModule.carrier (WeilSheaf.stalk (WeilSheaf.dual F hF) x)
local notation "T" => F.tensorPow hF
local notation "hs" =>
  Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow
    (X ↘ Spec (CommRingCat.of k₀)) x

local notation:max "ev " G:max => homEquiv (tensorStalkEquiv hF x G)
local notation "Adual" => LinearEquiv.toLinearMap
  (LinearEquiv.symm (FrobeniusModule.frobenius (WeilSheaf.stalk (F.dual hF) x)))

private theorem dual_invariants {K : Type} [Field K] {M N : FrobeniusModule.{v} K}
    (e : N.Equiv M.dual) (m : ℕ) :
    LinearMap.trace K _ (N.frobenius.symm.toLinearMap ^ m) =
        LinearMap.trace K _ (M.frobeniusEnd ^ m) ∧
      LinearMap.det (N.frobenius.symm.toLinearMap ^ m) = LinearMap.det (M.frobeniusEnd ^ m) := by
  let A := M.frobeniusEnd
  have h (v : N.carrier) : e.toLinearEquiv (N.frobenius.symm.toLinearMap v) =
      A.dualMap (e.toLinearEquiv v) := by
    apply M.dual.frobenius.injective
    rw [← e.map_frobenius]
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    exact (LinearEquiv.apply_symm_apply M.dual.frobenius _).symm
  have he (v : N.carrier) : e.toLinearEquiv ((N.frobenius.symm.toLinearMap ^ m) v) =
      (A ^ m).dualMap (e.toLinearEquiv v) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, h, ih, pow_succ A]
      rfl
  have hc : e.toLinearEquiv.conj (N.frobenius.symm.toLinearMap ^ m) = (A ^ m).dualMap := by
    refine LinearMap.ext fun v ↦ ?_
    change e.toLinearEquiv ((N.frobenius.symm.toLinearMap ^ m) (e.toLinearEquiv.symm v)) = _
    rw [he, LinearEquiv.apply_symm_apply]
    rfl
  constructor
  · rw [← LinearMap.trace_conj' _ e.toLinearEquiv, hc, LinearMap.dualMap_def]
    exact LinearMap.trace_transpose' (A ^ m)
  · rw [← LinearMap.det_conj _ e.toLinearEquiv]
    exact (congrArg LinearMap.det hc).trans (LinearMap.det_dualMap (A ^ m))

private theorem dual_conj (m : ℕ) :
    LinearMap.trace L _ (Adual ^ m) =
        LinearMap.trace L _ ((F.stalk x).frobeniusEnd ^ m) ∧
      LinearMap.det (Adual ^ m) = LinearMap.det ((F.stalk x).frobeniusEnd ^ m) := by
  obtain ⟨e⟩ := WeilSheaf.nonempty_equiv_stalk_dual hF x
  exact dual_invariants e m

private theorem eval_linearHom {K : Type} [Field K] {A B C : FrobeniusModule.{v} K}
    (e : A.Equiv (B.linearHom C)) (v : A.carrier) (t : B.carrier) :
    homEquiv e (A.frobeniusEnd v) t =
      C.frobeniusEnd (homEquiv e v (B.frobenius.symm.toLinearMap t)) := by
  have he : homEquiv e (A.frobenius v) =
      C.frobenius.toLinearMap ∘ₗ homEquiv e v ∘ₗ B.frobenius.symm.toLinearMap :=
    e.map_frobenius v
  rw [FrobeniusModule.frobeniusEnd, LinearEquiv.coe_toLinearMap, he]
  rfl

private def tensorStep (n : ℕ) :
    ((T (n + 1)).stalk x).Equiv (((F.dual hF).stalk x).linearHom ((T n).stalk x)) :=
  tensorStalkEquiv hF x (T n)

private theorem coord_step {n : ℕ} (t : Fin (n + 1) → V)
    (v : ((T (n + 1)).stalk x).carrier) :
    coord hF x (n + 1) t v =
      coord hF x n (Fin.tail t) (homEquiv (tensorStep hF x n) v (t 0)) := by
  rw [coord_succ]
  rfl

private theorem tensor_zero_frob :
    ((T 0).stalk x).frobenius = LinearEquiv.refl _ _ :=
  WeilSheaf.adicConstant_stalkAt_frobenius _ _ hs

private theorem eval_pow {K : Type} [Field K] (M : ℕ → FrobeniusModule.{v} K)
    (B : FrobeniusModule.{v} K) (E : ∀ i, (M (i + 1)).Equiv (B.linearHom (M i)))
    (c : ∀ i, (Fin i → B.carrier) → (M i).carrier →ₗ[K] K)
    (hz : (M 0).frobenius = LinearEquiv.refl _ _)
    (hsuc : ∀ {i} (t : Fin (i + 1) → B.carrier) (v : (M (i + 1)).carrier),
      c (i + 1) t v = c i (Fin.tail t) (homEquiv (E i) v (t 0)))
    (n m : ℕ) (t : Fin n → B.carrier) (v : (M n).carrier) :
    c n t (((M n).frobeniusEnd ^ m) v) =
      c n ((B.frobenius.symm.toLinearMap ^ m) ∘ t) v := by
  let A := B.frobenius.symm.toLinearMap
  have he (i : ℕ) (u : Fin i → B.carrier) (w : (M i).carrier) :
      c i u ((M i).frobeniusEnd w) = c i (A ∘ u) w := by
    induction i with
    | zero =>
      rw [FrobeniusModule.frobeniusEnd, hz, Subsingleton.elim (A ∘ u) u]
      rfl
    | succ i ih =>
      rw [hsuc, hsuc (i := i), eval_linearHom, ih]
      rfl
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, he, ih, pow_succ]
    rfl

private theorem coord_pow (n m : ℕ) (t : Fin n → V) (v : ((T n).stalk x).carrier) :
    coord hF x n t ((((T n).stalk x).frobeniusEnd ^ m) v) =
      coord hF x n ((Adual ^ m) ∘ t) v :=
  eval_pow (fun i ↦ (T i).stalk x) ((F.dual hF).stalk x) (tensorStep hF x)
    (coord hF x) (tensor_zero_frob hF x) (coord_step hF x) n m t v

private theorem coord_diag (b : Module.Basis (Fin 2) L V) (A : Module.End L V)
    (α β c : L) (h₀ : A (b 0) = β • b 0) (h₁ : A (b 1) = c • b 0 + α • b 1)
    (n : ℕ) (w : Fin n → Fin 2) (v : ((T n).stalk x).carrier)
    (hv : ∀ u : Fin n → Fin 2, ones u < ones w → coord hF x n (b ∘ u) v = 0) :
    coord hF x n (A ∘ (b ∘ w)) v =
      α ^ ones w * β ^ (n - ones w) * coord hF x n (b ∘ w) v := by
  induction n with
  | zero =>
    rw [Subsingleton.elim (A ∘ (b ∘ w)) (b ∘ w)]
    simp [ones]
  | succ n ih =>
    let z (i : Fin 2) := ev (T n) v (b i)
    have hz (i : Fin 2) (u : Fin n → Fin 2)
        (hu : (if i = 1 then 1 else 0) + ones u < ones w) :
        coord hF x n (b ∘ u) (z i) = 0 := by
      have h := hv (Fin.cons i u) (by rw [ones_succ, Fin.tail_cons, Fin.cons_zero]; exact hu)
      rw [coord_succ] at h
      exact h
    let t := Fin.tail w
    have ht : ones t ≤ n := ones_le _
    rw [coord_succ, coord_succ (n := n), ones_succ]
    change coord hF x n (A ∘ (b ∘ t)) (ev (T n) v (A (b (w 0)))) =
      _ * coord hF x n (b ∘ t) (ev (T n) v (b (w 0)))
    have hw : ones w = (if w 0 = 1 then 1 else 0) + ones t := ones_succ w
    rcases (show w 0 = 0 ∨ w 0 = 1 by omega) with h | h
    · have ih₀ := ih t (z 0) (fun u hu ↦ hz _ _ (by simp [hw, h, hu]))
      rw [h, h₀, map_smul, map_smul, smul_eq_mul]
      simp only [Fin.zero_ne_one, ↓reduceIte, zero_add]
      rw [ih₀, show n + 1 - ones t = n - ones t + 1 by omega, pow_succ]
      ring
    · have ih₀ := ih t (z 0) (fun u hu ↦ hz _ _ (by simp [hw, h]; omega))
      have ih₁ := ih t (z 1) (fun u hu ↦ hz _ _ (by simp [hw, h, hu]))
      have hz₀ := hz 0 t (by simp [hw, h])
      rw [h, h₁, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul]
      simp only [↓reduceIte]
      rw [ih₀, ih₁, hz₀, show n + 1 - (1 + ones t) = n - ones t by omega, pow_add]
      ring

variable [LocallyOfFiniteType (X ↘ Spec (.of k₀))]
local notation "S" n => WeilSheaf.stalk (symPowerSheaf F hF n) x

private theorem map_frob_pow {K : Type} [Field K] (M N : FrobeniusModule.{v} K)
    (f : M.carrier →ₗ[K] N.carrier) (hf : ∀ v, f (M.frobenius v) = N.frobenius (f v))
    (m : ℕ) (v : M.carrier) :
    f ((M.frobeniusEnd ^ m) v) = (N.frobeniusEnd ^ m) (f v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ' N.frobeniusEnd, mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
    exact hf _

omit [LocallyOfFiniteType (X ↘ Spec (.of k₀))] in
private theorem onStalk_pow {G H : WeilSheaf k₀ l X} (f : G ⟶ H)
    (m : ℕ) (v : (G.stalk x).carrier) :
    onStalk x f (((G.stalk x).frobeniusEnd ^ m) v) =
      ((H.stalk x).frobeniusEnd ^ m) (onStalk x f v) :=
  map_frob_pow (G.stalkAt _ _ hs) (H.stalkAt _ _ hs) (WeilSheaf.stalkAtMap _ _ hs f)
    (WeilSheaf.stalkAtMap_frobenius _ _ hs f) m v

private theorem symCoord_pow (n m : ℕ) (t : Fin n → V) (v : (S n).carrier) :
    symCoord hF x n t (((S n).frobeniusEnd ^ m) v) =
      symCoord hF x n ((Adual ^ m) ∘ t) v := by
  simp only [symCoord, LinearMap.comp_apply, onStalk_pow, coord_pow]

omit [LocallyOfFiniteType (X ↘ Spec (.of k₀))] in
private lemma coord_ext (b : Module.Basis (Fin 2) L V) (A : Module.End L V)
    (n : ℕ) (u v : ((T n).stalk x).carrier)
    (he : ∀ w : Fin n → Fin 2, coord hF x n (b ∘ w) u = coord hF x n (A ∘ (b ∘ w)) v)
    (t : Fin n → V) : coord hF x n t u = coord hF x n (A ∘ t) v := by
  induction n with
  | zero =>
    rw [Subsingleton.elim t (b ∘ Fin.elim0)]
    exact he Fin.elim0
  | succ n ih =>
    let U := ev (T n) u
    let W := ev (T n) v
    have hi (i : Fin 2) (w : Fin n → Fin 2) :
        coord hF x n (b ∘ w) (U (b i)) = coord hF x n (A ∘ (b ∘ w)) (W (A (b i))) := by
      have h := he (Fin.cons i w)
      rw [coord_succ, coord_succ (n := n)] at h
      exact h
    have hlin : (coord hF x n (Fin.tail t)).comp U =
        ((coord hF x n (A ∘ Fin.tail t)).comp W).comp A :=
      b.ext fun i ↦ ih _ _ (hi i) (Fin.tail t)
    rw [coord_succ, coord_succ (n := n)]
    exact LinearMap.congr_fun hlin (t 0)

/-- Pullback in every covector defines a unique endomorphism on the symmetric stalk. -/
theorem existsUnique_symPowerMap (hr : Module.finrank L (F.stalk x).carrier = 2)
    (A : Module.End L V) (k : ℕ) :
    ∃! B : Module.End L (S k).carrier,
      ∀ t v, symCoord hF x k t (B v) = symCoord hF x k (A ∘ t) v := by
  let b := Module.finBasisOfFinrankEq L V (dual_rank hF x hr)
  let e := binaryEquiv hF x b k
  let f := LinearMap.pi fun j : Fin (k + 1) ↦ symCoord hF x k (A ∘ (b ∘ word j))
  let B := e.symm.toLinearMap.comp f
  have he (v : (S k).carrier) : e (B v) = f v := e.apply_symm_apply _
  refine ⟨B, ?_, ?_⟩
  · intro t v
    let g := onStalk x (Limits.image.ι (symmetrizer hF k))
    refine coord_ext hF x b A k (g (B v)) (g v) ?_ t
    intro w
    let j : Fin (k + 1) := ⟨ones w, Nat.lt_succ_of_le (ones_le w)⟩
    obtain ⟨σ, hσ⟩ := perm_of_ones (w := word j) (u := w) (ones_word j)
    change symCoord hF x k (b ∘ w) (B v) = symCoord hF x k (A ∘ (b ∘ w)) v
    rw [← readCoords_apply]
    refine (congrFun (he v) j).trans ?_
    change symCoord hF x k (A ∘ (b ∘ word j)) v = _
    rw [hσ]
    exact symCoord_perm hF x (A ∘ (b ∘ w)) σ v
  · intro C hC
    refine LinearMap.ext fun v ↦ e.injective ?_
    rw [he]
    exact funext fun j ↦ hC (b ∘ word j) v

private theorem diag_entry (b : Module.Basis (Fin 2) L V) (A : Module.End L V)
    (α β c : L) (h₀ : A (b 0) = β • b 0)
    (h₁ : A (b 1) = c • b 0 + α • b 1)
    (n : ℕ) (B : Module.End L (S n).carrier)
    (hB : ∀ t v, symCoord hF x n t (B v) = symCoord hF x n (A ∘ t) v)
    (j : Fin (n + 1)) :
    let e := binaryEquiv hF x b n
    e (B (e.symm (Pi.basisFun L _ j))) j =
      α ^ j.val * β ^ (n - j.val) := by
  intro e
  let v := e.symm (Pi.basisFun L _ j)
  have hv : e v = Pi.basisFun L _ j := e.apply_symm_apply _
  have hz (u : Fin n → Fin 2) (hu : ones u < ones (word j)) :
      symCoord hF x n (b ∘ u) v = 0 := by
    rw [ones_word] at hu
    rw [← readCoords_apply]
    let i : Fin (n + 1) := ⟨ones u, Nat.lt_succ_of_le (ones_le u)⟩
    change e v i = 0
    have hne : i ≠ j := ne_of_lt hu
    rw [hv]
    simp [Pi.basisFun_apply, hne]
  have ho : symCoord hF x n (b ∘ word j) v = 1 := by
    change e v j = 1
    rw [hv]
    simp
  change symCoord hF x n (b ∘ word j) (B v) = _
  rw [hB]
  exact (coord_diag hF x b _ α β c h₀ h₁ n (word j)
    (onStalk x (Limits.image.ι (symmetrizer hF n)) v) hz).trans (by
      change _ * symCoord hF x n (b ∘ word j) v = _
      rw [ho, mul_one, ones_word])

/-- Trace of the symmetric action of any endomorphism on the dual coordinates.
Neither invertibility nor diagonalizability is required. -/
theorem trace_symPowerMap (hr : Module.finrank L (F.stalk x).carrier = 2)
    (A : Module.End L V) (k : ℕ) (B : Module.End L (S k).carrier)
    (hB : ∀ t v, symCoord hF x k t (B v) = symCoord hF x k (A ∘ t) v) :
    LinearMap.trace L _ B = symTrace (LinearMap.trace L _ A) (LinearMap.det A) k := by
  obtain ⟨b, α, β, c, h₀, h₁, ht, hd⟩ := triangular A (dual_rank hF x hr)
  rw [ht, hd, symTrace_eq_twoSum]
  let e := binaryEquiv hF x b k
  rw [← LinearMap.trace_conj' _ e, LinearMap.trace_eq_matrix_trace L (Pi.basisFun L _),
    Matrix.trace, twoSum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr]
  exact diag_entry hF x b A α β c h₀ h₁ k B hB j

/-- Every endomorphism of the original rank-two stalk induces an endomorphism with the
symmetric trace recurrence. The identification of the dual stalk is explicit. -/
theorem symPower_endomorphism_rankTwo (hr : Module.finrank L (F.stalk x).carrier = 2)
    (e : V ≃ₗ[L] Module.Dual L (F.stalk x).carrier)
    (M : Module.End L (F.stalk x).carrier) (k : ℕ) :
    ∃! B : Module.End L (S k).carrier,
      (∀ t v, symCoord hF x k t (B v) =
        symCoord hF x k (e.symm.conj M.dualMap ∘ t) v) ∧
      LinearMap.trace L _ B = symTrace (LinearMap.trace L _ M) (LinearMap.det M) k := by
  obtain ⟨B, hB, hu⟩ := existsUnique_symPowerMap hF x hr (e.symm.conj M.dualMap) k
  refine ⟨B, ⟨hB, ?_⟩, fun C hC ↦ hu C hC.1⟩
  have hd : LinearMap.det (e.symm.conj M.dualMap) = LinearMap.det M :=
    (LinearMap.det_conj M.dualMap e.symm).trans (LinearMap.det_dualMap M)
  have ht : LinearMap.trace L _ M.dualMap = LinearMap.trace L _ M := by
    rw [LinearMap.dualMap_def]
    exact LinearMap.trace_transpose' M
  rw [trace_symPowerMap hF x hr _ _ _ hB, LinearMap.trace_conj', hd, ht]

/-- The trace formula holds for all powers of Frobenius and includes nonsemisimple stalks. -/
theorem trace_symPowerSheaf_rankTwo (hr : Module.finrank L (F.stalk x).carrier = 2)
    (k m : ℕ) :
    LinearMap.trace L _ ((S k).frobeniusEnd ^ m) =
      symTrace (LinearMap.trace L _ ((F.stalk x).frobeniusEnd ^ m))
        (LinearMap.det ((F.stalk x).frobeniusEnd ^ m)) k := by
  rw [← (dual_conj hF x m).1, ← (dual_conj hF x m).2]
  exact trace_symPowerMap hF x hr (Adual ^ m) k _ (symCoord_pow hF x k m)

/-- The degree of the closed point divides the extension degree. The endomorphism in
the recurrence is the corresponding power of the local Frobenius. -/
theorem traceFunction_symPowerSheaf_rankTwo (k m : ℕ)
    (y : (X ↘ Spec (.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ m))
    (hr : Module.finrank L (F.stalk (WeilSheaf.finitePointOfFieldPoint y)).carrier = 2) :
    let z := WeilSheaf.finitePointOfFieldPoint y
    let r := m / (X ↘ Spec (.of k₀)).degreeOver z.val
    (symPowerSheaf F hF k).traceFunction m y =
      symTrace (F.traceFunction m y) (LinearMap.det ((F.stalk z).frobeniusEnd ^ r)) k := by
  dsimp only
  rw [WeilSheaf.traceFunction_eq_trace, WeilSheaf.traceFunction_eq_trace]
  exact trace_symPowerSheaf_rankTwo hF _ hr k _

end Action

section Normalization

open Polynomial Chebyshev

/-- The recurrence after scaling the two roots by the square root of the determinant. -/
theorem map_symTrace {K : Type*} [Field K] (ι : K →+* ℂ) (a d : K) {t q : ℝ}
    (ha : ι a = t) (hd : ι d = q) (hq : 0 < q) (k : ℕ) :
    ι (symTrace a d k) =
      ↑(q ^ ((k : ℝ) / 2) * (U ℝ k).eval (t / (2 * Real.sqrt q))) := by
  have hs := Real.sqrt_pos_of_pos hq
  have hp (j : ℕ) : q ^ ((j : ℝ) / 2) = Real.sqrt q ^ j := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hq.le]
    congr 1
    ring
  rw [hp]
  induction k using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one =>
    rw [symTrace, ha, pow_one, Nat.cast_one, U_one, eval_mul, eval_ofNat, eval_X]
    congr 1
    field_simp
  | more n h₀ h₁ =>
    rw [symTrace, map_sub, map_mul, map_mul, ha, hd, h₁, h₀,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    push_cast
    rw [U_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
    have ht : 2 * (t / (2 * Real.sqrt q)) = t / Real.sqrt q := by field_simp
    rw [ht, pow_succ _ (n + 1), pow_succ _ n]
    field_simp
    linear_combination (U ℝ n).eval (t / (Real.sqrt q * 2)) * Real.sq_sqrt hq.le

/-- The normalized cubic sum before restricting to localized vertices. -/
def legendreV (K : Type u) [Field K] [Fintype K] [DecidableEq K] (a : K) : ℝ :=
  (∑ t : K, (quadraticChar K (t * (t - 1) * (t - a)) : ℝ)) / Real.sqrt (Fintype.card K)

theorem vertexV_eq_legendreV {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (x : Spectral.localSet K) :
    Quartet.vertexV K x = legendreV K x.val := by
  rw [Quartet.vertexV, Quartet.quartetV, Fintype.sum_option, legendreV, one_div,
    div_eq_inv_mul]
  simp only [Spectral.projConfR_diag hq, zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Spectral.projConfR_none_some hq, Spectral.projConfR_some_some hq,
    Spectral.projConfR_some_some hq, Spectral.projConfR_some_some hq,
    Basic.quadraticChar_sub_comm hq 0 z, Basic.quadraticChar_sub_comm hq 1 z,
    Basic.quadraticChar_sub_comm hq x.val z, sub_zero, one_mul, map_mul, map_mul,
    Int.cast_mul, Int.cast_mul]

end Normalization

section Legendre

variable (k₀ : Type u) [Field k₀] [Finite k₀] [Fact (ringChar k₀ ≠ 2)]
  (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

/-- The symmetric powers of the Legendre sheaf on the twice-punctured affine line. -/
def legendreSymPower (k : ℕ) : WeilSheaf k₀ l (legendreBase k₀) :=
  symPowerSheaf (legendreSheaf k₀ l) (isLisse_legendreSheaf k₀ l) k

theorem isLisse_legendreSymPower (k : ℕ) : (legendreSymPower k₀ l k).IsLisse :=
  isLisse_symPowerSheaf (isLisse_legendreSheaf k₀ l) k

theorem finrank_stalk_legendreSymPower (k : ℕ) (x : (legendreBase k₀).finitePoints) :
    Module.finrank (PadicAlgCl l) ((legendreSymPower k₀ l k).stalk x).carrier = k + 1 :=
  finrank_stalk_symPowerSheaf_two (isLisse_legendreSheaf k₀ l) x
    (finrank_stalk_legendreSheaf k₀ l x) k

theorem finrank_stalkObj_legendreSymPower (k : ℕ)
    (s : Spec (.of (AlgebraicClosure k₀)) ⟶ (legendreBase k₀ ↘ Spec (.of k₀)).geometricFiber) :
    Module.finrank (PadicAlgCl l)
      ((WeilCoefficients.toModuleCat l).obj ((legendreSymPower k₀ l k).stalkObj s)) = k + 1 :=
  geometric_rank (isLisse_legendreSymPower k₀ l k) s (finrank_stalk_legendreSymPower k₀ l k)

theorem isPunctuallyPureOfWeight_legendreSymPower (ι : PadicAlgCl l →+* ℂ) (k : ℕ) :
    (legendreSymPower k₀ l k).IsPunctuallyPureOfWeight ι k := by
  simpa only [legendreSymPower, mul_one] using isPunctuallyPureOfWeight_symPowerSheaf
    (isLisse_legendreSheaf k₀ l) (isPunctuallyPureOfWeight_legendreSheaf k₀ l ι) k

/-- At positive symmetric degree geometric irreducibility suffices for vanishing. -/
theorem subsingleton_geometricCoinvariants_legendreSymPower (k : ℕ) (hk : 1 ≤ k)
    (hirr : (legendreSymPower k₀ l k).IsGeometricallyIrreducible) :
    Subsingleton ((legendreSymPower k₀ l k).geometricCoinvariants
      (isLisse_legendreSymPower k₀ l k)).carrier := by
  let _ := Fintype.ofFinite k₀
  have : IrreducibleSpace (legendreBase k₀ ↘ Spec (.of k₀)).geometricFiber :=
    (NecklaceMC.puncturedDatum _ _ (isLisse_legendreSheaf k₀ l)).irreducibleSpace_geometricFiber
  let x := parameterPoint (-1 : k₀) (neg_ne_zero.mpr one_ne_zero) (neg_one_ne Fact.out)
  apply NecklaceMC.subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank
    (x := x) hirr
  rw [finrank_stalk_legendreSymPower]
  omega

variable {k₀ l} (k : ℕ) (a : k₀) (h₀ : a ≠ 0) (h₁ : a ≠ 1)

/-- Trace recurrence with determinant equal to the size of the field. -/
theorem traceFunction_legendreSymPower :
    (legendreSymPower k₀ l k).traceFunction 1 (legendreBasePoint k₀ a h₀ h₁) =
      symTrace ((legendreSheaf k₀ l).traceFunction 1 (legendreBasePoint k₀ a h₀ h₁))
        (Nat.card k₀) k := by
  rw [legendreSymPower, traceFunction_symPowerSheaf_rankTwo _
    k 1 _ (finrank_stalk_legendreSheaf k₀ l _)]
  rw [show (legendreBase k₀ ↘ Spec (.of k₀)).degreeOver
    (WeilSheaf.finitePointOfFieldPoint (legendreBasePoint k₀ a h₀ h₁)).val = 1 from
    degree_parameterPoint a h₀ h₁, Nat.div_one, pow_one]
  congr 1
  exact det_frob_legendreSheaf a h₀ h₁

end Legendre

section TraceFormula

open Polynomial Chebyshev

variable {k₀ : Type u} [Field k₀] [Fintype k₀] [DecidableEq k₀] [Fact (ringChar k₀ ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)] (ι : PadicAlgCl l →+* ℂ)
  (k : ℕ) (a : k₀) (h₀ : a ≠ 0) (h₁ : a ≠ 1)

/-- Exact Chebyshev trace in the convention of the first higher direct image. -/
theorem map_traceFunction_legendreSymPower :
    ι ((legendreSymPower k₀ l k).traceFunction 1 (legendreBasePoint k₀ a h₀ h₁)) =
      ↑((Fintype.card k₀ : ℝ) ^ ((k : ℝ) / 2) * (U ℝ k).eval
        (-(∑ t : k₀, (quadraticChar k₀ (t * (t - 1) * (t - a)) : ℝ)) /
          (2 * Real.sqrt (Fintype.card k₀)))) := by
  rw [traceFunction_legendreSymPower]
  apply map_symTrace
  · rw [map_traceFunction_legendreSheaf]
    push_cast
    rfl
  · rw [map_natCast, Nat.card_eq_fintype_card, Complex.ofReal_natCast]
  · positivity

/-- For the positive cubic sum convention the parity factor is explicit. -/
theorem map_traceFunction_legendreSymPower_signed :
    ι ((legendreSymPower k₀ l k).traceFunction 1 (legendreBasePoint k₀ a h₀ h₁)) =
      ↑((-1 : ℝ) ^ k * (Fintype.card k₀ : ℝ) ^ ((k : ℝ) / 2) *
        (U ℝ k).eval (legendreV k₀ a / 2)) := by
  rw [map_traceFunction_legendreSymPower, neg_div, mul_comm (2 : ℝ), ← div_div,
    U_eval_neg, Int.cast_negOnePow_natCast, legendreV]
  congr 1
  ring

end TraceFormula

section ParameterBound

open Polynomial Chebyshev

variable {k₀ : Type u} [Field k₀] [Fintype k₀] [DecidableEq k₀]
  [Fact (ringChar k₀ ≠ 2)] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

omit [Fact (ringChar k₀ ≠ 2)] in
private lemma unpunctured :
    (Finset.univ.filter (· ∉ punctures k₀)) =
      (Finset.univ.erase (0 : k₀)).erase 1 := by
  ext a
  simp [punctures, and_comm]

/-- The two cohomological inputs give ordinary symmetric-power cancellation over
parameters on the Legendre base. -/
theorem norm_sum_legendreV_of_symPower_cohomology (k : ℕ)
    (hcoinv : Subsingleton ((legendreSymPower k₀ l k).geometricCoinvariants
      (isLisse_legendreSymPower k₀ l k)).carrier)
    (hr : Module.finrank (PadicAlgCl l)
      ((legendreSymPower k₀ l k).compactlySupportedCohomology 1).carrier ≤ k + 1) :
    |∑ a ∈ (Finset.univ.erase (0 : k₀)).erase 1, (U ℝ k).eval (legendreV k₀ a / 2)| ≤
      (k + 1 : ℝ) * Real.sqrt (Fintype.card k₀) := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex l
  have hc : (punctures k₀).card = 2 := by rw [punctures_eq]; simp
  have h := norm_sum_puncturedAffineLine_le_of_finrank_le (S := punctures k₀) (r := k + 1)
    (isLisse_legendreSymPower k₀ l k) hcoinv
    (isPunctuallyPureOfWeight_legendreSymPower k₀ l ι k) (by simpa [hc] using hr)
  let q := (Fintype.card k₀ : ℝ)
  let c := (-1 : ℝ) ^ k * q ^ ((k : ℝ) / 2)
  have ht : (∑ a ∈ Finset.univ.filter (· ∉ punctures k₀),
      if ha : a ∉ punctures k₀ then
        ι ((legendreSymPower k₀ l k).traceFunction 1
          (puncturedAffineLinePoint k₀ (punctures k₀) a ha)) else 0) =
      ((c * ∑ a ∈ (Finset.univ.erase (0 : k₀)).erase 1,
        (U ℝ k).eval (legendreV k₀ a / 2) : ℝ) : ℂ) := by
    rw [← unpunctured, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hne := (Finset.mem_filter.mp ha).2
    rw [dite_eq_left hne]
    simp only [punctures, Finset.mem_cons, Finset.mem_singleton, not_or] at hne
    exact map_traceFunction_legendreSymPower_signed ι k a hne.1 hne.2
  rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_mul, hc, Nat.card_eq_fintype_card] at h
  have hq : 0 < q := by unfold q; positivity
  have hpow : q ^ (((k : ℝ) + 1) / 2) = q ^ ((k : ℝ) / 2) * Real.sqrt q := by
    rw [add_div, Real.rpow_add hq, Real.sqrt_eq_rpow]
  have hnorm : |c| = q ^ ((k : ℝ) / 2) := by
    unfold c
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos hq _)]
  rw [hnorm, hpow, show (2 + 1 - 2) * (k + 1) = k + 1 by omega, Nat.cast_add,
    Nat.cast_one, mul_left_comm] at h
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hq _)).mp h

/-- The frozen signed Mellin observable is the transform of the twisted degree-one trace.
The shift accounts for the minus sign. -/
theorem mellinSignedSum_eq_traceFunction (ι : PadicAlgCl l →+* ℂ)
    (hq : Fintype.card k₀ % 4 = 1) (η : MulChar k₀ ℂ) :
    mellinSignedSum k₀ hq η = -(Fintype.card k₀ : ℂ)⁻¹ *
      ∑ a ∈ (Finset.univ.erase (0 : k₀)).erase 1,
        if ha : a ≠ 0 ∧ a ≠ 1 then
          η a * (quadraticChar k₀ (1 - a) : ℂ) *
            ι ((legendreSymPower k₀ l 1).traceFunction 1
              (legendreBasePoint k₀ a ha.1 ha.2)) else 0 := by
  rw [mellinSignedSum, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun a ha ↦ ?_)
  have h : a ≠ 0 ∧ a ≠ 1 :=
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1, (Finset.mem_erase.mp ha).1⟩
  rw [dite_eq_left h, traceFunction_legendreSymPower, symTrace, map_traceFunction_legendreSheaf,
    mul_neg, neg_neg]

end ParameterBound

section Inversion

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The unnormalized multiplicative transform used for convolution on the torus. -/
def mellinTransform (f : Kˣ → ℂ) (η : MulChar K ℂ) : ℂ := ∑ x : Kˣ, η x * f x

variable [Fintype (MulChar K ℂ)]

theorem sum_mellinTransform (f : Kˣ → ℂ) :
    ∑ η : MulChar K ℂ, mellinTransform f η = Fintype.card (MulChar K ℂ) * f 1 := by
  classical
  unfold mellinTransform
  rw [Finset.sum_comm, Finset.sum_eq_single 1]
  · simp
  · intro x _ hx
    have hz : ∑ η : MulChar K ℂ, η x = 0 := by
      obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity K ℂ
        (show (x : K) ≠ 1 from fun h ↦ hx (Units.ext h))
      refine eq_zero_of_mul_eq_self_left hχ ?_
      simp only [Finset.mul_sum, ← MulChar.mul_apply]
      exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun η ↦ rfl
    rw [← Finset.sum_mul, hz, zero_mul]
  · simp

private lemma mean_bound {a b q D R y : ℝ} (ha : 0 < a) (hq : 1 ≤ q) (hb : b ≤ 4)
    (ht : a + b ≤ 5 * a) (hc : q ≤ 6 * a) (hd : 0 ≤ D) (hr : 0 ≤ R)
    (hy : y ≤ (a + b) * (R / Real.sqrt q) + b * D) :
    a⁻¹ * y ≤ 24 * (D + R) / Real.sqrt q := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos_of_pos (by linarith)
  rw [inv_mul_le_iff₀ ha, ← mul_div_assoc, le_div_iff₀ hs]
  calc
    _ ≤ ((5 * a) * (R / Real.sqrt q) + 4 * D) * Real.sqrt q := by
      apply mul_le_mul_of_nonneg_right (hy.trans ?_) hs.le
      exact add_le_add (mul_le_mul_of_nonneg_right ht (by positivity))
        (mul_le_mul_of_nonneg_right hb hd)
    _ = 5 * a * R + 4 * D * Real.sqrt q := by
      rw [add_mul, mul_assoc (5 * a), div_mul_cancel₀ _ hs.ne']
    _ ≤ 24 * a * R + 4 * D * (6 * a) := by
      have hsq := (Real.sqrt_le_self_iff.mpr (Or.inr hq)).trans hc
      gcongr
      norm_num
    _ = _ := by ring

variable [DecidableEq (MulChar K ℂ)]

/-- Mellin inversion at one, allowing for the removal of all fourth roots of unity. -/
theorem norm_admissible_mean_le (f : Kˣ → ℂ) {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hid : ‖f 1‖ ≤ R / Real.sqrt (Fintype.card K))
    (hbad : ∀ η : MulChar K ℂ, η ^ 4 = 1 → ‖mellinTransform f η‖ ≤ D)
    (hadm : (Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)).Nonempty) :
    let adm := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)
    ‖(adm.card : ℂ)⁻¹ * ∑ η ∈ adm, mellinTransform f η‖ ≤
      24 * (D + R) / Real.sqrt (Fintype.card K) := by
  intro adm
  let bad := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 = 1)
  have hcyc : IsCyclic (MulChar K ℂ) :=
    (MulChar.mulEquiv_units K ℂ).some.isCyclic.mpr inferInstance
  have hb : bad.card ≤ 4 := IsCyclic.card_pow_eq_one_le (by decide)
  have ha : 0 < adm.card := Finset.card_pos.mpr hadm
  have ht : adm.card + bad.card = Fintype.card (MulChar K ℂ) := by
    rw [add_comm, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (fun η : MulChar K ℂ ↦ η ^ 4 = 1)
  have hq : Fintype.card (MulChar K ℂ) = Fintype.card K - 1 :=
    (Fintype.card_congr (MulChar.mulEquiv_units K ℂ).some.toEquiv).trans (Fintype.card_units K)
  have hs : ∑ η ∈ adm, mellinTransform f η =
      Fintype.card (MulChar K ℂ) * f 1 - ∑ η ∈ bad, mellinTransform f η := by
    rw [eq_sub_iff_add_eq, add_comm, ← sum_mellinTransform f]
    exact Finset.sum_filter_add_sum_filter_not _ (fun η : MulChar K ℂ ↦ η ^ 4 = 1) _
  rw [hs, norm_mul, norm_inv, Complex.norm_natCast]
  apply mean_bound (b := bad.card) (by exact_mod_cast ha)
    (by exact_mod_cast Fintype.card_pos (α := K)) (by exact_mod_cast hb)
    (by exact_mod_cast (show adm.card + bad.card ≤ 5 * adm.card by omega))
    (by exact_mod_cast (show Fintype.card K ≤ 6 * adm.card by omega)) hD hR
  rw [← Nat.cast_add, ht]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hid (by positivity)
  · refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := bad) fun η h ↦ hbad η (Finset.mem_filter.mp h).2)

end Inversion

section Convolution

open Polynomial Chebyshev

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  [Fact (ringChar K ≠ 2)] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- Mellin transform of the shifted, twisted Legendre trace, with its Tate normalization. -/
def twistedMellin (ι : PadicAlgCl l →+* ℂ) (η : MulChar K ℂ) : ℂ :=
  -(Fintype.card K : ℂ)⁻¹ * ∑ a ∈ (Finset.univ.erase (0 : K)).erase 1,
    if ha : a ≠ 0 ∧ a ≠ 1 then
      η a * (quadraticChar K (1 - a) : ℂ) *
        ι ((legendreSymPower K l 1).traceFunction 1
          (legendreBasePoint K a ha.1 ha.2)) else 0

/-- Additional inputs for the character average. The structure records only the numerical rank
recurrence bounds `r` and an existential weight-`-1` Frobenius module realizing the value at `1`
(so nongeometric witnesses exist on small fields); the intended geometric realization comes from
multiplicative middle convolution of the two twists and the Jacobi sheaf (Katz, Chapter 7). Only
the individual Mellin coefficients are specified, with a bound at the deleted characters; no bound
on a character average is assumed. -/
structure MellinConvolutionData (hq : Fintype.card K % 4 = 1) (ι : PadicAlgCl l →+* ℂ)
    (r : ℕ → ℕ → ℤ → ℝ) : Prop where
  phase : ∀ j, r 0 0 j ≤ |(j : ℝ)|
  firstRight : ∀ j, r 0 1 j ≤ 2 * r 0 0 j + 2
  stepRight : ∀ n j, r 0 (n + 2) j - 2 * r 0 (n + 1) j + r 0 n j ≤ 2 * (n + 2 : ℝ)
  firstLeft : ∀ n j, r 1 n j ≤ 2 * r 0 n j + 2 * (n + 1 : ℝ)
  stepLeft : ∀ m n j, r (m + 2) n j - 2 * r (m + 1) n j + r m n j ≤
    2 * (m + 2 : ℝ) * (n + 1 : ℝ)
  fiber : ∀ (m n : ℕ) (j : ℤ), (m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0) →
    ∃ (f : Kˣ → ℂ) (M : FrobeniusModule.{1} (PadicAlgCl l)),
      M.HasWeightsAtMost ι (Fintype.card K) (-1) ∧
      (Module.finrank (PadicAlgCl l) M.carrier : ℝ) ≤ r m n j ∧
      ‖f 1‖ = ‖ι (LinearMap.trace (PadicAlgCl l) _ M.frobeniusEnd)‖ ∧
      (∀ η : MulChar K ℂ, η ^ 4 = 1 → ‖mellinTransform f η‖ ≤ (m + 1 : ℝ) * (n + 1 : ℝ)) ∧
      ∀ η : MulChar K ℂ, η ^ 4 ≠ 1 →
        let χ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        mellinTransform f η =
          (U ℂ m).eval (twistedMellin ι η / 2) *
          (U ℂ n).eval (twistedMellin ι (η * χ) / 2) * jacobiPhase K hq η ^ j

private theorem identity_bound (ι : PadicAlgCl l →+* ℂ) {q : ℕ}
    (M : FrobeniusModule.{1} (PadicAlgCl l)) (hw : M.HasWeightsAtMost ι q (-1))
    {r : ℝ} (hr : (Module.finrank (PadicAlgCl l) M.carrier : ℝ) ≤ r) :
    ‖ι (LinearMap.trace (PadicAlgCl l) _ M.frobeniusEnd)‖ ≤ r / Real.sqrt q := by
  have h := hw.norm_map_trace_frobeniusEnd_pow_le 1
  rw [pow_one, pow_one, neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    ← div_eq_mul_inv] at h
  exact h.trans (div_le_div_of_nonneg_right hr (Real.sqrt_nonneg _))

/-- The frozen character average follows from convolution data over all finite fields.
The constant includes the cost of removing the characters of order dividing four. -/
theorem mellin_marginal_of_convolution
    (h : ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] (hq : Fintype.card k % 4 = 1),
      letI : Fact (ringChar k ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Fact (ringChar k ≠ p))
        (ι : PadicAlgCl p →+* ℂ) (r : ℕ → ℕ → ℤ → ℝ), MellinConvolutionData hq ι r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
        (hq : Fintype.card K % 4 = 1),
        letI : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        letI : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η => η ^ 4 ≠ 1)
        adm.Nonempty →
      ∀ (m n : ℕ) (j : ℤ), (m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0) →
        let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        ‖(adm.card : ℂ)⁻¹ *
          ∑ η ∈ adm,
            (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (mellinSignedSum K hq η / 2) *
            (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (mellinSignedSum K hq (η * χℂ) / 2) *
            (jacobiPhase K hq η) ^ j‖ ≤
          C * ((m + 1 : ℝ) * (n + 1 : ℝ) *
            (1 + (|j| : ℝ) + (m : ℝ) * (m + 2) + (n : ℝ) * (n + 2))) /
            Real.sqrt (Fintype.card K : ℝ) := by
  refine ⟨24, by norm_num, ?_⟩
  intro K _ _ _ hq
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨p, hp, hchar, ι, r, hconv⟩ := h K hq
  let : Fintype (MulChar K ℂ) := Fintype.ofFinite _
  let : DecidableEq (MulChar K ℂ) := Classical.decEq _
  intro adm ha m n j hmn χ
  obtain ⟨f, M, hw, hr, hi, hb, hg⟩ := hconv.fiber m n j hmn
  have hid : ‖f 1‖ ≤ r m n j / Real.sqrt (Fintype.card K) :=
    hi.trans_le (identity_bound ι M hw hr)
  have hn : 0 ≤ r m n j := le_trans (Nat.cast_nonneg _) hr
  have hs : (∑ η ∈ adm,
      (U ℂ m).eval (mellinSignedSum K hq η / 2) *
      (U ℂ n).eval (mellinSignedSum K hq (η * χ) / 2) * jacobiPhase K hq η ^ j) =
      ∑ η ∈ adm, mellinTransform f η := by
    refine Finset.sum_congr rfl fun η hη ↦ ?_
    rw [mellinSignedSum_eq_traceFunction ι, mellinSignedSum_eq_traceFunction ι]
    exact (hg η (Finset.mem_filter.mp hη).2).symm
  rw [hs]
  refine (norm_admissible_mean_le f hn (by positivity) hid hb ha).trans ?_
  have hR := clebschGordan_rank_bound r hconv.phase hconv.firstRight hconv.stepRight
    hconv.firstLeft hconv.stepLeft m n j
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (add_le_add_right hR _).trans ?_
  nth_rw 1 [← mul_one ((m + 1 : ℝ) * (n + 1 : ℝ))]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [show 0 ≤ (m : ℝ) * (m + 2) by positivity,
    show 0 ≤ (n : ℝ) * (n + 2) by positivity]

end Convolution

end Paley.Arithmetic.LegendreSymPower

end

end
