/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.TameEulerChar
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import all Paley.Arithmetic.TameEulerChar

/-!
# Weil's bound for quadratic character sums of polynomials

For a finite field `k` of odd characteristic and a polynomial `P` over `k` that is not a
constant times a square, we prove
`‖∑ x : k, χ(P(x))‖ ≤ (deg P - 1) √|k|`, where `χ` is the quadratic character of `k`.

The proof runs on the open set `D(P)` of the affine line with the pullback of the
quadratic Kummer sheaf along `P`.
For monic squarefree `P` we compute the L-function of this sheaf with a multiplicative
weight on monic polynomials, `f ↦ χ(Res(f, P))`.
Its value on the norm polynomial of a point `x` of a finite extension is the quadratic
character of `P(x)` there, by the reciprocity `Res(orbit(x), P) = N(P(x))`, and its sums over
monic polynomials of degree at least `deg P` vanish.
The L-function is therefore a polynomial of degree at most `deg P - 1`.
The weight gap then rules out top cohomology, so the first compactly supported Betti number
is at most `deg P - 1`, and Deligne's weight bound gives the estimate.
The squarefree and general cases follow by elementary reductions.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open Paley.Arithmetic QuadraticKummer TameCurveBound TameEulerChar

universe u

namespace Paley.Arithmetic.WeilQuadraticPolyBound

section Geometry

variable {k : Type u} [Field k] (P : k[X])

instance : IsAffine (polyOpen P).toScheme :=
  (isAffineOpen_top (affineLine k)).basicOpen (polySection P)

instance : IsSeparated ((polyOpen P).toScheme ↘ Spec (.of k)) :=
  inferInstanceAs (IsSeparated ((polyOpen P).ι ≫ affineLine k ↘ Spec (.of k)))

instance : LocallyOfFiniteType ((polyOpen P).toScheme ↘ Spec (.of k)) :=
  inferInstanceAs (LocallyOfFiniteType ((polyOpen P).ι ≫ affineLine k ↘ Spec (.of k)))

instance : QuasiCompact ((polyOpen P).toScheme ↘ Spec (.of k)) :=
  (quasiCompact_iff_compactSpace _).2 inferInstance

instance : SmoothOfRelativeDimension 1 ((polyOpen P).toScheme ↘ Spec (.of k)) :=
  AffineSpace.smoothOfRelativeDimension_one_of_isOpenImmersion (polyOpen P).ι

variable (K : Type u) [Field K] [Algebra k K]

/-- Evaluate the section `P(t)` at a field point of the affine line. -/
theorem eval_polySection (x : (affineLine k ↘ Spec (.of k)).fieldPoints K) :
    (Scheme.ΓSpecIso (.of K)).hom.hom (x.val.appTop (polySection P)) =
      aeval (AffineSpace.fieldPointsEquiv k K x) P := by
  let f := (Scheme.ΓSpecIso (.of K)).hom.hom.comp x.val.appTop.hom
  change f (polySection P) = _
  rw [polySection, Polynomial.hom_eval₂, aeval_def]
  have he : f.comp ((affineLine k ↘ Spec (.of k)).appTop.hom.comp
      (Scheme.ΓSpecIso (.of k)).inv.hom) = algebraMap k K :=
    RingHom.ext (affineLine.appTop_structure_apply x.val x.property)
  rw [he]
  rfl

/-- A field point lies in `D(P)` exactly when `P` does not vanish at its coordinate. -/
theorem mem_polyOpen_iff (x : (affineLine k ↘ Spec (.of k)).fieldPoints K) :
    x.val default ∈ polyOpen P ↔ aeval (AffineSpace.fieldPointsEquiv k K x) P ≠ 0 := by
  have h : x.val default ∈ polyOpen P ↔ IsUnit (x.val.appTop (polySection P)) := by
    rw [← Scheme.Hom.mem_preimage, polyOpen, Scheme.preimage_basicOpen_top]
    refine ⟨fun hx ↦ Scheme.isUnit_of_le_basicOpen ?_, fun hu ↦ ?_⟩
    · intro y _
      rwa [Unique.eq_default y]
    · rw [Scheme.basicOpen_of_isUnit _ hu]
      trivial
  rw [h, ← MulEquiv.isUnit_map (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv]
  change IsUnit ((Scheme.ΓSpecIso (.of K)).hom.hom _) ↔ _
  rw [eval_polySection, isUnit_iff_ne_zero]

/-- Coordinates of the field points of `D(P)`. -/
def polyOpenPointsEquiv :
    ((polyOpen P).toScheme ↘ Spec (.of k)).fieldPoints K ≃ {x : K // aeval x P ≠ 0} :=
  ((affineLine k ↘ Spec (.of k)).fieldPointsOpensEquiv (polyOpen P) K).trans
    ((AffineSpace.fieldPointsEquiv k K).subtypeEquiv (mem_polyOpen_iff P K))

/-- The coordinate of a point of `D(P)` is the one given by `polyOpenPointsEquiv`. -/
theorem lineValue_eq (x : ((polyOpen P).toScheme ↘ Spec (.of k)).fieldPoints K) :
    lineValue (polyOpen P) x = (polyOpenPointsEquiv P K x).val := rfl

/-- A nonzero polynomial leaves a geometric point of the line. -/
theorem nonempty_polyOpen (hP : P ≠ 0) : Nonempty (polyOpen P).toScheme := by
  classical
  let L := AlgebraicClosure k
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (P.map (algebraMap k L)).roots.toFinset
  have hne : aeval a P ≠ 0 := by
    intro h
    apply ha
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hP), IsRoot.def, eval_map,
      ← aeval_def, h]
  exact ⟨((polyOpenPointsEquiv P L).symm ⟨a, hne⟩).val default⟩

/-- For nonzero `P`, the open `D(P)` is geometrically connected. -/
theorem geometricallyConnected_polyOpen (hP : P ≠ 0) :
    GeometricallyConnected ((polyOpen P).toScheme ↘ Spec (.of k)) :=
  have := nonempty_polyOpen P hP
  AffineSpace.geometricallyConnected_of_isOpenImmersion (polyOpen P).ι

end Geometry

section Resultant

open IntermediateField

variable {k : Type u} [Field k]

local notation "Ω" => AlgebraicClosure k

/-- For monic `P` the resultant `Res(P, g)` is the product of the values of `g` at the
roots of `P` in an algebraic closure. -/
theorem algebraMap_resultant_of_monic {P : k[X]} (hP : P.Monic) (g : k[X]) :
    algebraMap k Ω (resultant P g) = ((P.aroots Ω).map fun β ↦ aeval β g).prod := by
  rw [← resultant_map_map]
  have h := resultant_eq_prod_eval (P.map (algebraMap k Ω)) (g.map (algebraMap k Ω))
    g.natDegree (natDegree_map_le) (IsAlgClosed.splits _)
  rw [natDegree_map, (hP.map _).leadingCoeff, one_pow, one_mul] at h
  rw [h, aroots_def]
  simp only [eval_map_algebraMap]

/-- For monic `P`, `Res(P, g)` only depends on `g` modulo `P`. -/
theorem resultant_modByMonic {P : k[X]} (hP : P.Monic) (g : k[X]) :
    resultant P (g %ₘ P) = resultant P g := by
  apply (algebraMap k Ω).injective
  rw [algebraMap_resultant_of_monic hP, algebraMap_resultant_of_monic hP]
  congr 1
  refine Multiset.map_congr rfl fun β hβ ↦ ?_
  have h : aeval β P = 0 := (mem_aroots.mp hβ).2
  conv_rhs => rw [← modByMonic_add_div g P]
  rw [map_add, map_mul, h, zero_mul, add_zero]

/-- For monic `P`, `Res(P, ·)` is multiplicative. -/
theorem resultant_mul_of_monic {P : k[X]} (hP : P.Monic) (f g : k[X]) :
    resultant P (f * g) = resultant P f * resultant P g := by
  apply (algebraMap k Ω).injective
  rw [map_mul, algebraMap_resultant_of_monic hP, algebraMap_resultant_of_monic hP,
    algebraMap_resultant_of_monic hP, ← Multiset.prod_map_mul]
  simp only [map_mul]

/-- Replace the remainder of `f` modulo `P` by the remainder of `v * f`. -/
private def shiftRem (P v f : k[X]) : k[X] := f - f %ₘ P + (v * f) %ₘ P

private lemma shiftRem_mod {P : k[X]} (hP : P.Monic) (v f : k[X]) :
    shiftRem P v f %ₘ P = (v * f) %ₘ P := by
  apply modByMonic_eq_of_dvd_sub hP
  refine ⟨f /ₘ P - (v * f) /ₘ P, ?_⟩
  have h₁ := modByMonic_add_div f P
  have h₂ := modByMonic_add_div (v * f) P
  rw [shiftRem]
  linear_combination -h₁ + h₂

private lemma shiftRem_sub {P : k[X]} (hP : P.Monic) (v f : k[X]) :
    shiftRem P v f - shiftRem P v f %ₘ P = f - f %ₘ P := by
  rw [shiftRem_mod hP, shiftRem]
  ring

private lemma shiftRem_shiftRem {P : k[X]} (hP : P.Monic) {v w : k[X]}
    (hvw : (w * v) %ₘ P = 1 %ₘ P) (f : k[X]) : shiftRem P w (shiftRem P v f) = f := by
  have h1 : (w * shiftRem P v f) %ₘ P = f %ₘ P := by
    have e1 : (w * shiftRem P v f) %ₘ P = (w * (v * f)) %ₘ P := by
      apply modByMonic_eq_of_dvd_sub hP
      have h := shiftRem_mod hP v f
      obtain ⟨c, hc⟩ : P ∣ shiftRem P v f - v * f := by
        rw [← modByMonic_eq_zero_iff_dvd hP, sub_modByMonic, h, sub_self]
      exact ⟨w * c, by rw [← mul_sub, hc]; ring⟩
    have e2 : (w * (v * f)) %ₘ P = f %ₘ P := by
      apply modByMonic_eq_of_dvd_sub hP
      obtain ⟨c, hc⟩ : P ∣ w * v - 1 := by
        rw [← modByMonic_eq_zero_iff_dvd hP, sub_modByMonic, hvw, sub_self]
      exact ⟨c * f, by linear_combination f * hc⟩
    rw [e1, e2]
  calc shiftRem P w (shiftRem P v f)
      = (shiftRem P v f - shiftRem P v f %ₘ P) + (w * shiftRem P v f) %ₘ P := rfl
    _ = (f - f %ₘ P) + f %ₘ P := by rw [shiftRem_sub hP, h1]
    _ = f := by ring

variable [Finite k]

private lemma shiftRem_mem {P : k[X]} (hP : P.Monic) {n : ℕ} (hn : P.natDegree ≤ n)
    (hd : 1 ≤ P.natDegree) (v : k[X]) {f : k[X]} (hf : f ∈ monics k n) :
    shiftRem P v f ∈ monics k n := by
  rw [mem_monics] at hf ⊢
  have hlt (g : k[X]) : (g %ₘ P).natDegree < n := by
    have := degree_modByMonic_lt g hP
    rw [degree_eq_natDegree hP.ne_zero] at this
    by_cases h0 : g %ₘ P = 0
    · rw [h0, natDegree_zero]
      omega
    rw [degree_eq_natDegree h0, Nat.cast_lt] at this
    omega
  have h := hf.add_right (q := (v * f) %ₘ P - f %ₘ P)
    (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (hlt _) (hlt _)))
  rw [shiftRem]
  convert h using 1
  ring

/-- The norm of `h(x)` for a primitive element `x` is the resultant of the minimal polynomial
of `x` and `h`. -/
theorem norm_aeval_gen_eq_resultant {S : Type u} [Field S] [Algebra k S] (pb : PowerBasis k S)
    (h : k[X]) : Algebra.norm k (aeval pb.gen h) = resultant (minpoly k pb.gen) h := by
  classical
  have : FiniteDimensional k S := pb.finite
  apply (algebraMap k Ω).injective
  rw [Algebra.norm_eq_prod_embeddings k Ω,
    algebraMap_resultant_of_monic (minpoly.monic pb.isIntegral_gen)]
  simp_rw [← aeval_algHom_apply]
  rw [Fintype.prod_equiv pb.liftEquiv' (fun σ ↦ aeval (σ pb.gen) h) (fun y ↦ aeval y.val h)
    (fun σ ↦ by rw [PowerBasis.liftEquiv'_apply_coe]),
    Finset.prod_mem_multiset _ _ (fun y ↦ aeval y h) (fun _ ↦ rfl),
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr]
  exact nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable k pb.gen))

/-- Reciprocity: the norm of `h(x)` is the resultant of the norm polynomial
`minpoly(x) ^ [K : k(x)]` of `x` and `h`. -/
theorem norm_aeval_eq_resultant_minpoly_pow {K : Type u} [Field K] [Algebra k K]
    [FiniteDimensional k K] (x : K) (h : k[X]) :
    Algebra.norm k (aeval x h) = resultant (minpoly k x ^ Module.finrank k⟮x⟯ K) h := by
  have hx := IsIntegral.of_finite k x
  have hg : aeval x h = algebraMap k⟮x⟯ K (aeval (AdjoinSimple.gen k x) h) := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hn := norm_aeval_gen_eq_resultant (adjoin.powerBasis hx) h
  rw [adjoin.powerBasis_gen, minpoly_gen] at hn
  rw [hg, ← Algebra.norm_norm (S := k⟮x⟯), Algebra.norm_algebraMap, map_pow, hn,
    resultant_pow_left _ _ _ _
      (by rw [(minpoly.monic hx).leadingCoeff, one_pow]; exact one_ne_zero) le_rfl]

end Resultant

section Weight

variable {k : Type u} [Field k] [Fintype k] [DecidableEq k]

/-- The quadratic character of `Res(f, P)`, as a multiplicative weight on polynomials. -/
def resWeight (l : ℕ) [Fact l.Prime] (P f : k[X]) : PadicAlgCl l :=
  (quadraticChar k (resultant f P) : PadicAlgCl l)

variable {l : ℕ} [Fact l.Prime] {P : k[X]}

/-- Multiplicativity of the weight, including at the zero polynomial. -/
theorem resWeight_mul (hd : 1 ≤ P.natDegree) (f g : k[X]) :
    resWeight l P (f * g) = resWeight l P f * resWeight l P g := by
  have hz : resultant 0 P = 0 := by
    rw [resultant_zero_left, zero_pow (by omega), zero_mul]
  by_cases hf : f = 0
  · rw [hf, zero_mul, resWeight, hz, quadraticChar_zero, Int.cast_zero, zero_mul]
  by_cases hg : g = 0
  · rw [hg, mul_zero, resWeight, hz, quadraticChar_zero, Int.cast_zero, mul_zero]
  rw [resWeight, natDegree_mul hf hg, resultant_mul_left f g P _ le_rfl, map_mul,
    Int.cast_mul]
  rfl

/-- The weight of the norm polynomial of a point is the quadratic character of `P` there. -/
private lemma resWeight_orbitPoly (hk : ringChar k ≠ 2) {K : Type u} [Field K] [Fintype K]
    [DecidableEq K] [Algebra k K] [FiniteDimensional k K] (x : K) :
    resWeight l P (orbitPoly k x) = (quadraticChar K (aeval x P) : PadicAlgCl l) := by
  rw [resWeight, orbitPoly, ← norm_aeval_eq_resultant_minpoly_pow, quadratic_norm hk]

/-- Some residue class has a nonsquare resultant with a monic squarefree `P`. Take an
irreducible factor `Q`, a nonsquare in `k[X]/(Q)`, and lift it by the Chinese remainder
theorem to be one modulo the complementary factor. -/
theorem exists_quadraticChar_resultant_eq_neg_one (hk : ringChar k ≠ 2) (hP : P.Monic)
    (hsq : Squarefree P) (hd : 1 ≤ P.natDegree) :
    ∃ u : k[X], quadraticChar k (resultant P u) = -1 := by
  classical
  obtain ⟨Q, hQm, hQi, R, rfl⟩ := exists_monic_irreducible_factor P
    (not_isUnit_of_natDegree_pos _ hd)
  have hRm : R.Monic := hQm.of_mul_monic_left hP
  have hcop : IsCoprime Q R := by
    rw [hQi.coprime_iff_not_dvd]
    rintro ⟨S, rfl⟩
    exact hQi.not_isUnit (hsq Q ⟨S, by ring⟩)
  obtain ⟨a, b, hab⟩ := hcop
  have : Fact (Irreducible Q) := ⟨hQi⟩
  let pb := AdjoinRoot.powerBasis hQi.ne_zero
  have : Module.Finite k (AdjoinRoot Q) := pb.finite
  have : Finite (AdjoinRoot Q) := Module.finite_of_finite k
  let : Fintype (AdjoinRoot Q) := Fintype.ofFinite _
  have hF : ringChar (AdjoinRoot Q) ≠ 2 := by
    rw [← Algebra.ringChar_eq k (AdjoinRoot Q)]
    exact hk
  obtain ⟨y, hy⟩ := quadraticChar_exists_neg_one hF
  obtain ⟨w, rfl⟩ := AdjoinRoot.mk_surjective y
  have hN : Algebra.norm k (AdjoinRoot.mk Q w) = resultant Q w := by
    have h := norm_aeval_gen_eq_resultant pb w
    rwa [AdjoinRoot.powerBasis_gen, AdjoinRoot.aeval_eq, AdjoinRoot.minpoly_root hQi.ne_zero,
      hQm.leadingCoeff, inv_one, C_1, mul_one] at h
  refine ⟨a * Q + b * R * w, ?_⟩
  have hres : resultant (Q * R) (a * Q + b * R * w) = resultant Q w := by
    apply (algebraMap k (AlgebraicClosure k)).injective
    rw [algebraMap_resultant_of_monic (hQm.mul hRm), algebraMap_resultant_of_monic hQm,
      aroots_mul (hQm.mul hRm).ne_zero, Multiset.map_add, Multiset.prod_add]
    have hab' (β : AlgebraicClosure k) :
        aeval β a * aeval β Q + aeval β b * aeval β R = 1 := by
      simpa using congrArg (aeval β) hab
    have h1 : ∀ β ∈ Q.aroots (AlgebraicClosure k),
        aeval β (a * Q + b * R * w) = aeval β w := by
      intro β hβ
      have hq := (mem_aroots.mp hβ).2
      have := hab' β
      rw [hq, mul_zero, zero_add] at this
      simp [hq, this]
    have h2 : ∀ β ∈ R.aroots (AlgebraicClosure k), aeval β (a * Q + b * R * w) = 1 := by
      intro β hβ
      have hr := (mem_aroots.mp hβ).2
      have := hab' β
      rw [hr, mul_zero, add_zero] at this
      simp [hr, this]
    rw [Multiset.map_congr rfl h1, Multiset.map_congr rfl h2, Multiset.map_const',
      Multiset.prod_replicate, one_pow, mul_one]
  rw [hres, ← hN, quadratic_norm hk]
  exact hy

/-- The sums of `χ(Res(P, f))` over monic `f` of degree at least `deg P` vanish. -/
private lemma sum_monics_quadraticChar_resultant (hk : ringChar k ≠ 2) (hP : P.Monic)
    (hsq : Squarefree P) (hd : 1 ≤ P.natDegree) {n : ℕ} (hn : P.natDegree ≤ n) :
    ∑ f ∈ monics k n, quadraticChar k (resultant P f) = 0 := by
  obtain ⟨u, hu⟩ := exists_quadraticChar_resultant_eq_neg_one hk hP hsq hd
  have hu0 : resultant P u ≠ 0 := fun h ↦ by simp [h] at hu
  obtain ⟨a, b, hab⟩ := (isUnit_resultant_iff_isCoprime hP).mp (isUnit_iff_ne_zero.mpr hu0)
  have hvw : (b * u) %ₘ P = 1 %ₘ P := by
    apply modByMonic_eq_of_dvd_sub hP
    exact ⟨-a, by linear_combination hab⟩
  have hvw' : (u * b) %ₘ P = 1 %ₘ P := by rw [mul_comm]; exact hvw
  have hsum : ∑ f ∈ monics k n, quadraticChar k (resultant P f) =
      ∑ f ∈ monics k n, quadraticChar k (resultant P (shiftRem P u f)) :=
    (Finset.sum_nbij' (shiftRem P u) (shiftRem P b) (fun f hf ↦ shiftRem_mem hP hn hd u hf)
      (fun f hf ↦ shiftRem_mem hP hn hd b hf) (fun f _ ↦ shiftRem_shiftRem hP hvw f)
      (fun f _ ↦ shiftRem_shiftRem hP hvw' f) (fun _ _ ↦ rfl)).symm
  have he (f : k[X]) : quadraticChar k (resultant P (shiftRem P u f)) =
      -quadraticChar k (resultant P f) := by
    rw [← resultant_modByMonic hP, shiftRem_mod hP, resultant_modByMonic hP,
      resultant_mul_of_monic hP, map_mul, hu, neg_one_mul]
  simp_rw [he, Finset.sum_neg_distrib] at hsum
  linarith

/-- The L-function of the weight is a polynomial of degree less than `deg P`. -/
private lemma exists_lPolynomial (hk : ringChar k ≠ 2) (hmon : P.Monic) (hsq : Squarefree P)
    (hdeg : 1 ≤ P.natDegree) :
    ∃ Lp : (PadicAlgCl l)[X], (∀ n, Lp.coeff n = coeffSum (resWeight l P) n) ∧
      Lp.coeff 0 = 1 ∧ Lp.natDegree ≤ P.natDegree - 1 := by
  have hvan (n : ℕ) (hn : P.natDegree ≤ n) : coeffSum (resWeight l P) n = 0 := by
    have he (f : k[X]) (hf : f ∈ monics k n) : resWeight l P f =
        (quadraticChar k ((-1) ^ (n * P.natDegree)) : PadicAlgCl l) *
          (quadraticChar k (resultant P f) : PadicAlgCl l) := by
      rw [resWeight, resultant_comm, map_mul, Int.cast_mul, (mem_monics.mp hf).natDegree_eq]
    rw [coeffSum, Finset.sum_congr rfl he, ← Finset.mul_sum, ← Int.cast_sum,
      sum_monics_quadraticChar_resultant hk hmon hsq hdeg hn, Int.cast_zero, mul_zero]
  let Lp := ∑ j ∈ Finset.range P.natDegree, monomial j (coeffSum (resWeight l P) j)
  have hP (n : ℕ) : Lp.coeff n = coeffSum (resWeight l P) n := by
    simp only [Lp, finsetSum_coeff, coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_range]
    split
    · rfl
    · exact (hvan n (by omega)).symm
  refine ⟨Lp, hP, ?_, ?_⟩
  · have hm : monics k 0 = {1} := by ext p; simp
    rw [hP, coeffSum, hm, Finset.sum_singleton, resWeight, natDegree_one,
      resultant_zero_left_deg]
    simp
  exact natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ (hP n).trans (hvan n (by omega))

end Weight

section Cohomology

open FiniteField

variable {k : Type u} [Field k] [Finite k] (l : ℕ) [Fact l.Prime]
  [Fact (ringChar k ≠ l)] [Fact (ringChar k ≠ 2)] (P : k[X])

local notation "F" => quadraticKummerPoly (polyOpen P) P l le_rfl

attribute [local instance] extFinite

/-- The Kummer sheaf of `P` is lisse on `D(P)`. -/
theorem isLisse_quadraticKummerPolyOpen : (F).IsLisse :=
  isLisse_quadraticKummerPullback l _

/-- The Kummer sheaf of `P` is punctually pure of weight zero. -/
theorem isPunctuallyPureOfWeight_quadraticKummerPolyOpen (ι : PadicAlgCl l →+* ℂ) :
    (F).IsPunctuallyPureOfWeight ι 0 :=
  isPunctuallyPureOfWeight_quadraticKummerPullback l _ ι

/-- The trace sum over the degree-`m` extension is the character sum of `P` there. -/
theorem sum_traceFunction_quadraticKummerPolyOpen {m : ℕ} (hm : m ≠ 0)
    [Fintype (galoisExtension k m)] [DecidableEq (galoisExtension k m)] :
    ∑ᶠ y, (F).traceFunction m y = ∑ x : galoisExtension k m,
      (quadraticChar (galoisExtension k m) (aeval x P) : PadicAlgCl l) := by
  classical
  let e := polyOpenPointsEquiv P (galoisExtension k m)
  rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype,
    ← Fintype.sum_subtype_add_sum_subtype (fun x : galoisExtension k m ↦ aeval x P ≠ 0)]
  have hz : ∑ x : {x : galoisExtension k m // ¬aeval x P ≠ 0},
      (quadraticChar _ (aeval x.val P) : PadicAlgCl l) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [not_not.mp x.property, quadraticChar_zero, Int.cast_zero]
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [traceFunction_quadraticKummerPoly _ _ l hm, lineValue_eq, e.apply_symm_apply]

private lemma trace_resWeight [Fintype k] [DecidableEq k] {m : ℕ} (hm : m ≠ 0) :
    ∑ᶠ y, (F).traceFunction m y =
      ∑ x : galoisExtension k m, resWeight l P (orbitPoly k x) := by
  classical
  rw [sum_traceFunction_quadraticKummerPolyOpen l P hm]
  exact Finset.sum_congr rfl fun x _ ↦ (resWeight_orbitPoly Fact.out x).symm

variable {P}

/-- The L-function of the Kummer sheaf of a monic squarefree `P` is a polynomial of degree at
most `deg P - 1` times the L-factor of its top cohomology. -/
theorem exists_factorization_quadraticKummerPolyOpen (hmon : P.Monic) (hsq : Squarefree P)
    (hdeg : 1 ≤ P.natDegree) :
    ∃ Lp : (PadicAlgCl l)[X], Lp.natDegree ≤ P.natDegree - 1 ∧ Lp.coeff 0 = 1 ∧
      ((F).compactlySupportedCohomology 1).localPolynomial =
        Lp * ((F).compactlySupportedCohomology 2).localPolynomial := by
  classical
  let := Fintype.ofFinite k
  have := geometricallyConnected_polyOpen P hmon.ne_zero
  obtain ⟨Lp, hP, h₀, hd⟩ := exists_lPolynomial (l := l) Fact.out hmon hsq hdeg
  refine ⟨Lp, hd, h₀, localPolynomial_eq_mul _ _ Lp h₀ ?_⟩
  rw [derivative_coeffSum _ (resWeight_mul hdeg) Lp hP]
  congr 1
  ext n
  simp only [powers, map_sub, PowerSeries.coeff_mk]
  split
  · simp
  next hn =>
    rw [← trace_resWeight l P hn]
    exact trace_curve (isLisse_quadraticKummerPolyOpen l P) hn

/-- The top compactly supported cohomology vanishes for monic squarefree `P` of positive
degree. -/
theorem subsingleton_h2_quadraticKummerPoly (hmon : P.Monic) (hsq : Squarefree P)
    (hdeg : 1 ≤ P.natDegree) :
    Subsingleton ((F).compactlySupportedCohomology 2).carrier := by
  obtain ⟨Lp, -, -, he⟩ := exists_factorization_quadraticKummerPolyOpen l hmon hsq hdeg
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex l
  apply subsingleton_h2_of_localPolynomial_dvd (isLisse_quadraticKummerPolyOpen l P)
    (isPunctuallyPureOfWeight_quadraticKummerPolyOpen l P ι)
  rw [he]
  exact dvd_mul_left _ _

/-- The geometric coinvariants vanish, by the description of top cohomology. -/
theorem subsingleton_geometricCoinvariants_quadraticKummerPoly (hmon : P.Monic)
    (hsq : Squarefree P) (hdeg : 1 ≤ P.natDegree) :
    Subsingleton ((F).geometricCoinvariants (isLisse_quadraticKummerPolyOpen l P)).carrier := by
  have := geometricallyConnected_polyOpen P hmon.ne_zero
  obtain ⟨e⟩ := (F).nonempty_equiv_compactlySupportedCohomology_two
    (isLisse_quadraticKummerPolyOpen l P)
  have := subsingleton_h2_quadraticKummerPoly l hmon hsq hdeg
  exact e.toLinearEquiv.symm.injective.subsingleton

/-- The first compactly supported Betti number is at most `deg P - 1`. -/
theorem finrank_h1_quadraticKummerPoly_le (hmon : P.Monic) (hsq : Squarefree P)
    (hdeg : 1 ≤ P.natDegree) :
    Module.finrank (PadicAlgCl l) ((F).compactlySupportedCohomology 1).carrier ≤
      P.natDegree - 1 := by
  obtain ⟨Lp, hd, h₀, he⟩ := exists_factorization_quadraticKummerPolyOpen l hmon hsq hdeg
  have hp : Lp ≠ 0 := fun h ↦ by simp [h] at h₀
  have hb : ((F).compactlySupportedCohomology 2).localPolynomial ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mp (FrobeniusModule.leadingCoeff_localPolynomial_ne_zero _)
  have := subsingleton_h2_quadraticKummerPoly l hmon hsq hdeg
  rw [← FrobeniusModule.natDegree_localPolynomial, he, Polynomial.natDegree_mul hp hb,
    FrobeniusModule.natDegree_localPolynomial, Module.finrank_zero_of_subsingleton, add_zero]
  exact hd

end Cohomology

private lemma norm_sum_intCast {α : Type*} (s : Finset α) (f : α → ℤ) :
    ‖∑ x ∈ s, (f x : ℂ)‖ = |∑ x ∈ s, (f x : ℝ)| := by
  rw [show (∑ x ∈ s, (f x : ℂ)) = ((∑ x ∈ s, (f x : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs]

section Squarefree

variable {k : Type u} [Field k]

/-- Every nonzero polynomial is a constant times a square times a monic squarefree
polynomial. -/
theorem exists_squarefree_part {P : k[X]} (hP : P ≠ 0) :
    ∃ (c : k) (R Q : k[X]), c ≠ 0 ∧ R ≠ 0 ∧ Q.Monic ∧ Squarefree Q ∧
      P = C c * R ^ 2 * Q ∧ 2 * R.natDegree + Q.natDegree = P.natDegree := by
  obtain ⟨n, hn⟩ : ∃ n, P.natDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases hs : Squarefree P
  · have hc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
    have hPQ : P = C P.leadingCoeff * (C P.leadingCoeff⁻¹ * P) := by
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
    refine ⟨P.leadingCoeff, 1, C P.leadingCoeff⁻¹ * P, hc, one_ne_zero,
      monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hc),
      (hPQ ▸ hs).of_mul_right, by rw [one_pow, mul_one]; exact hPQ, ?_⟩
    rw [natDegree_one, natDegree_C_mul (inv_ne_zero hc)]
    ring
  unfold Squarefree at hs
  push Not at hs
  obtain ⟨D, ⟨P', rfl⟩, hD⟩ := hs
  have hD0 : D ≠ 0 := fun h ↦ hP (by simp [h])
  have hP'0 : P' ≠ 0 := fun h ↦ hP (by simp [h])
  have hDd : 1 ≤ D.natDegree := by
    by_contra h
    exact hD (isUnit_iff_degree_eq_zero.mpr
      (by rw [degree_eq_natDegree hD0]; exact_mod_cast (by omega : D.natDegree = 0)))
  have hdeg : (D * D * P').natDegree = D.natDegree + D.natDegree + P'.natDegree := by
    rw [natDegree_mul (mul_ne_zero hD0 hD0) hP'0, natDegree_mul hD0 hD0]
  obtain ⟨c, R, Q, hc, hR, hQ, hsq, rfl, hd⟩ := ih P'.natDegree (by omega) hP'0 rfl
  refine ⟨c, D * R, Q, hc, mul_ne_zero hD0 hR, hQ, hsq, by ring, ?_⟩
  rw [hdeg, natDegree_mul hD0 hR, ← hd]
  ring

/-- A squarefree polynomial of positive degree is not a constant times a square. -/
theorem ne_C_mul_sq_of_squarefree {P : k[X]} (hsq : Squarefree P) (hdeg : 1 ≤ P.natDegree)
    (c : k) (R : k[X]) : P ≠ C c * R ^ 2 := by
  rintro rfl
  have hRu : IsUnit R := hsq R ⟨C c, by ring⟩
  obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.mp hRu
  rw [← C_pow, ← C_mul, natDegree_C] at hdeg
  omega

end Squarefree

section Bounds

open FiniteField

variable {k : Type u} [Field k] [Fintype k] [DecidableEq k]

attribute [local instance] extFinite

private lemma abs_quadraticChar_le_one (a : k) : |(quadraticChar k a : ℝ)| ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  rcases quadraticChar_dichotomy ha with h | h <;> simp [h]

/-- **Weil's bound** for a monic squarefree polynomial of positive degree. -/
theorem norm_sum_quadraticChar_monic_squarefree_le (hk : ringChar k ≠ 2) {P : k[X]}
    (hmon : P.Monic) (hsq : Squarefree P) (hdeg : 1 ≤ P.natDegree) :
    ‖∑ x : k, (quadraticChar k (P.eval x) : ℂ)‖ ≤
      ((P.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card k : ℝ) := by
  have : Fact (ringChar k ≠ 2) := ⟨hk⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have := geometricallyConnected_polyOpen P hmon.ne_zero
  have h := norm_sum_traceFunction_one_le_finrank_h1_of_isPunctuallyPureOfWeight
    (isLisse_quadraticKummerPolyOpen 2 P)
    (subsingleton_geometricCoinvariants_quadraticKummerPoly 2 hmon hsq hdeg)
    (isPunctuallyPureOfWeight_quadraticKummerPolyOpen 2 P ι)
  rw [Nat.card_eq_fintype_card, zero_add, ← Real.sqrt_eq_rpow] at h
  have hsum : ι (∑ᶠ y, (quadraticKummerPoly (polyOpen P) P 2 le_rfl).traceFunction 1 y) =
      ∑ x : k, (quadraticChar k (P.eval x) : ℂ) := by
    classical
    rw [sum_traceFunction_quadraticKummerPolyOpen 2 P one_ne_zero, map_sum]
    have hb : Function.Bijective (algebraMap k (galoisExtension k 1)) :=
      Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
        (finrank_galoisExtension k 1 one_ne_zero)
    refine (Fintype.sum_bijective _ hb _ _ fun a ↦ ?_).symm
    rw [map_intCast, aeval_algebraMap_apply, ← quadratic_norm (K := galoisExtension k 1) hk,
      Algebra.norm_algebraMap,
      finrank_galoisExtension k 1 one_ne_zero, pow_one, coe_aeval_eq_eval]
  rw [← hsum]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact_mod_cast finrank_h1_quadraticKummerPoly_le 2 hmon hsq hdeg

/-- The real form of the bound for a monic squarefree polynomial. -/
theorem abs_sum_quadraticChar_monic_squarefree_le (hk : ringChar k ≠ 2) {P : k[X]}
    (hmon : P.Monic) (hsq : Squarefree P) (hdeg : 1 ≤ P.natDegree) :
    |∑ x : k, (quadraticChar k (P.eval x) : ℝ)| ≤
      ((P.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card k : ℝ) := by
  rw [← norm_sum_intCast]
  exact norm_sum_quadraticChar_monic_squarefree_le hk hmon hsq hdeg

/-- The bound with the square factor kept separate. Zeros of `R` contribute at most
`deg R` exceptional terms. -/
theorem abs_sum_quadraticChar_mul_sq_le (hk : ringChar k ≠ 2) {c : k} (hc : c ≠ 0)
    {R Q : k[X]} (hR : R ≠ 0) (hQ : Q.Monic) (hsq : Squarefree Q) (hdeg : 1 ≤ Q.natDegree) :
    |∑ x : k, (quadraticChar k ((C c * R ^ 2 * Q).eval x) : ℝ)| ≤
      ((Q.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card k : ℝ) + (R.natDegree : ℝ) := by
  have hterm (x : k) : (quadraticChar k ((C c * R ^ 2 * Q).eval x) : ℝ) =
      quadraticChar k c * ((quadraticChar k (Q.eval x) : ℝ) -
        if R.eval x = 0 then (quadraticChar k (Q.eval x) : ℝ) else 0) := by
    simp only [eval_mul, eval_C, eval_pow, map_mul, map_pow, Int.cast_mul]
    split_ifs with h
    · simp [h]
    · rw [quadraticChar_sq_one h]
      simp
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, abs_mul]
  have hc1 : |(quadraticChar k c : ℝ)| = 1 := by
    rcases quadraticChar_dichotomy hc with h | h <;> simp [h]
  rw [hc1, one_mul]
  have hZ : ((Finset.univ.filter fun x ↦ R.eval x = 0).card : ℝ) ≤ R.natDegree := by
    have hsub : (Finset.univ.filter fun x ↦ R.eval x = 0) ⊆ R.roots.toFinset := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, mem_roots hR]
      exact hx.2
    exact_mod_cast (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' R))
  have hS : |∑ x ∈ Finset.univ.filter (fun x ↦ R.eval x = 0),
      (quadraticChar k (Q.eval x) : ℝ)| ≤ R.natDegree := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hZ)
    simpa using Finset.sum_le_card_nsmul _ _ 1 fun x _ ↦ abs_quadraticChar_le_one (Q.eval x)
  exact (abs_sub _ _).trans
    (add_le_add (abs_sum_quadraticChar_monic_squarefree_le hk hQ hsq hdeg) hS)

/-- **Weil's bound** for every polynomial that is not a constant times a square. -/
theorem abs_sum_quadraticChar_poly_le (hk : ringChar k ≠ 2) {P : k[X]}
    (hns : ∀ (c : k) (R : k[X]), P ≠ C c * R ^ 2) :
    |∑ x : k, (quadraticChar k (P.eval x) : ℝ)| ≤
      ((P.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card k : ℝ) := by
  have hP : P ≠ 0 := fun h ↦ hns 0 0 (by simp [h])
  obtain ⟨c, R, Q, hc, hR, hQ, hsq, rfl, hdeg⟩ := exists_squarefree_part hP
  have hQd : 1 ≤ Q.natDegree := by
    by_contra h
    have h1 : Q = 1 := eq_one_of_monic_natDegree_zero hQ (by omega)
    exact hns c R (by rw [h1, mul_one])
  refine (abs_sum_quadraticChar_mul_sq_le hk hc hR hQ hsq hQd).trans ?_
  have hs : 1 ≤ Real.sqrt (Fintype.card k : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have h0 : (0 : ℝ) ≤ R.natDegree := Nat.cast_nonneg _
  rw [← hdeg, show 2 * R.natDegree + Q.natDegree - 1 = (Q.natDegree - 1) + 2 * R.natDegree by
    omega, Nat.cast_add, add_mul]
  push_cast
  nlinarith

/-- The complex form of the bound for a polynomial that is not a constant times a square. -/
theorem norm_sum_quadraticChar_poly_le (hk : ringChar k ≠ 2) {P : k[X]}
    (hns : ∀ (c : k) (R : k[X]), P ≠ C c * R ^ 2) :
    ‖∑ x : k, (quadraticChar k (P.eval x) : ℂ)‖ ≤
      ((P.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card k : ℝ) := by
  rw [norm_sum_intCast]
  exact abs_sum_quadraticChar_poly_le hk hns

/-- The bound for a squarefree polynomial of positive degree, not necessarily monic. -/
theorem abs_sum_quadraticChar_squarefree_le (hk : ringChar k ≠ 2) {P : k[X]}
    (hsq : Squarefree P) (hdeg : 1 ≤ P.natDegree) :
    |∑ x : k, (quadraticChar k (P.eval x) : ℝ)| ≤
      ((P.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card k : ℝ) :=
  abs_sum_quadraticChar_poly_le hk (ne_C_mul_sq_of_squarefree hsq hdeg)

/-- The complex form of the bound for a squarefree polynomial of positive degree. -/
theorem norm_sum_quadraticChar_squarefree_le (hk : ringChar k ≠ 2) {P : k[X]}
    (hsq : Squarefree P) (hdeg : 1 ≤ P.natDegree) :
    ‖∑ x : k, (quadraticChar k (P.eval x) : ℂ)‖ ≤
      ((P.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card k : ℝ) :=
  norm_sum_quadraticChar_poly_le hk (ne_C_mul_sq_of_squarefree hsq hdeg)

/-- The bound for the sum over the complement of a finite set. -/
theorem abs_sum_quadraticChar_poly_filter_le (hk : ringChar k ≠ 2) {P : k[X]}
    (hns : ∀ (c : k) (R : k[X]), P ≠ C c * R ^ 2) (S : Finset k) :
    |∑ x ∈ Finset.univ.filter (· ∉ S), (quadraticChar k (P.eval x) : ℝ)| ≤
      ((P.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card k : ℝ) + (S.card : ℝ) := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)
    (fun x ↦ (quadraticChar k (P.eval x) : ℝ))
  rw [show (∑ x ∈ Finset.univ.filter (· ∉ S), (quadraticChar k (P.eval x) : ℝ)) =
    ∑ x : k, (quadraticChar k (P.eval x) : ℝ) -
      ∑ x ∈ Finset.univ.filter (· ∈ S), (quadraticChar k (P.eval x) : ℝ) by
    rw [← h]; ring]
  have hS : |∑ x ∈ Finset.univ.filter (· ∈ S), (quadraticChar k (P.eval x) : ℝ)| ≤ S.card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (Nat.cast_le.mpr
      (Finset.card_le_card (s := Finset.univ.filter (· ∈ S))
        fun x hx ↦ (Finset.mem_filter.mp hx).2)))
    simpa using Finset.sum_le_card_nsmul _ _ 1 fun x _ ↦ abs_quadraticChar_le_one (P.eval x)
  exact (abs_sub _ _).trans (add_le_add (abs_sum_quadraticChar_poly_le hk hns) hS)

/-- The bound for the sum over the units. -/
theorem abs_sum_quadraticChar_poly_units_le (hk : ringChar k ≠ 2) {P : k[X]}
    (hns : ∀ (c : k) (R : k[X]), P ≠ C c * R ^ 2) :
    |∑ x : kˣ, (quadraticChar k (P.eval x.val) : ℝ)| ≤
      ((P.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card k : ℝ) + 1 := by
  have h := abs_sum_quadraticChar_poly_filter_le hk hns {0}
  rw [Finset.card_singleton, Nat.cast_one] at h
  convert h using 2
  refine Finset.sum_bij' (fun x _ ↦ x.val) (fun x hx ↦ Units.mk0 x (by simpa using hx))
    (fun x _ ↦ by simp [x.ne_zero]) (fun _ _ ↦ Finset.mem_univ _)
    (fun x _ ↦ Units.mk0_val x _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end Bounds

end Paley.Arithmetic.WeilQuadraticPolyBound
