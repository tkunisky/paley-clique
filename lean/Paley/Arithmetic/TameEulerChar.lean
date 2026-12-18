/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuadraticGaussAndConvolution
public import WeilConjectures.AlgebraicGeometry.ResidueFieldFiniteEtale
public import WeilConjectures.WeilSheaf.Triangle
public import WeilConjectures.ZetaFunction.SmoothProper
public import WeilConjectures.ZetaFunction.HasseWeil
public import WeilConjectures.ZetaLinearAlgebra.FrobeniusModule.TraceSeries
import WeilConjectures.Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Lagrange
import WeilConjectures.ZetaFunction.TraceFormulaExamples
import WeilConjectures.ZetaFunction.WeilObjectComparisonOpenClosed
import WeilConjectures.AlgebraicGeometry.Curve.Compactification
import WeilConjectures.AlgebraicGeometry.Compactification.GeometricallyConnectedAlgebraicClosure
import WeilConjectures.AlgebraicGeometry.GeometricFiberFiniteEtale

/-!
# Euler characteristics on punctured curves

We use the alternating trace of the identity to compute compactly supported Euler
characteristics. For quadratic masks we compare the Frobenius traces over all finite
extensions with sums over monic polynomials.
Interpolation and quadratic Gauss sums give both the degree and the absolute value
of the leading coefficient of the resulting polynomial.
The weight gap between the first and second compactly supported cohomology then
rules out cancellation and gives the first Betti number.

For the quadratic cover, the determinant on a smooth proper model recovers the
genus, since the finite boundary has weight zero.
The coordinate calculation at infinity is independent of the choice of proper model.
The final sections give the Euler formula for filtrations by twisted quadratic
factors and express the general multiplicativity question in terms of the genus.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open CategoryTheory Limits AlgebraicGeometry WeilSheaf
open Paley.Arithmetic TameCurveBound QuadraticGauss QuadraticKummer

universe u

namespace Paley.Arithmetic.TameEulerChar

section Calculus

attribute [local instance 1100] CategoryTheory.instOverClass

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {X : Scheme.{u}} [X.Over (Spec (.of k₀))] [IsSeparated (X ↘ Spec (.of k₀))]
  [LocallyOfFiniteType (X ↘ Spec (.of k₀))] [QuasiCompact (X ↘ Spec (.of k₀))]

/-- The compactly supported Euler characteristic with geometric coefficients. -/
abbrev eulerChar (F : WeilSheaf k₀ l X) : ℤ := compactlySupportedEulerChar F

theorem eulerChar_of_iso {F G : WeilSheaf k₀ l X} (e : F ≅ G) :
    eulerChar F = eulerChar G :=
  compactlySupportedEulerChar_congr e

private theorem cast_eulerChar (F : WeilSheaf k₀ l X) :
    (eulerChar F : PadicAlgCl l) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl l) _
        (((toComplex.obj F).compactlySupportedCohomology i).frobeniusEnd ^ 0) := by
  refine ((Int.castAddHom (PadicAlgCl l)).map_finsum_of_injective
    Int.cast_injective _).trans (finsum_congr fun i ↦ ?_)
  simp only [Int.coe_castAddHom, Int.cast_mul, Int.cast_natCast, pow_zero,
    LinearMap.trace_one, zsmul_eq_mul]
  rfl

/-- Additivity for a short exact sequence, in any dimension. Apply the alternating
trace identity for the associated triangle to the zeroth power of Frobenius. -/
theorem eulerChar_shortExact {S : ShortComplex (WeilSheaf k₀ l X)} (h : S.ShortExact) :
    eulerChar S.X₂ = eulerChar S.X₁ + eulerChar S.X₃ := by
  apply Int.cast_injective (α := PadicAlgCl l)
  rw [Int.cast_add, cast_eulerChar, cast_eulerChar, cast_eulerChar]
  exact WeilComplex.finsum_trace_cohomologyFrobeniusModule_eq_add_of_distTriang _
    ((WeilComplex.derivedLowerShriek k₀ l (X ↘ Spec (.of k₀))).map_distinguished _
      (singleTriangle_distinguished h)) 0

set_option maxHeartbeats 600000 in
-- Unfolding the split short complex compares two presentations of the middle term.
theorem eulerChar_biproduct (F G : WeilSheaf k₀ l X) :
    eulerChar (F ⊞ G) = eulerChar F + eulerChar G := by
  let S := ShortComplex.mk (biprod.inl : F ⟶ F ⊞ G) biprod.snd biprod.inl_snd
  have h : S.Splitting :=
    ⟨biprod.fst, biprod.inr, biprod.inl_fst, biprod.inr_snd, biprod.total⟩
  exact eulerChar_shortExact (S := S) h.shortExact

variable {U : Scheme.{u}} [U.Over (Spec (.of k₀))] [IsSeparated (U ↘ Spec (.of k₀))]
  [LocallyOfFiniteType (U ↘ Spec (.of k₀))] [QuasiCompact (U ↘ Spec (.of k₀))]

/-- Finite maps have no higher direct images. -/
def finitePushforwardIso (π : U ⟶ X) [π.IsOver (Spec (.of k₀))]
    [IsFinite π] (G : WeilSheaf k₀ l U) :
    (WeilComplex.derivedLowerShriek k₀ l π).obj (toComplex.obj G) ≅
      toComplex.obj ((lowerStar π).obj G) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k₀))
  let Φ := ProEtaleWeilSheaf.lowerStar k₀ l π
  have : PreservesFiniteColimits Φ :=
    ProEtaleWeilSheaf.preservesFiniteColimits_lowerStar_of_isFinite k₀ l π
  exact WeilComplex.derivedLowerShriekObjIsoDerivedLowerStar _ _ ≪≫ ObjectProperty.isoMk _
      (Φ.rightDerivedFunctorIsoMapDerivedCategory.app _ ≪≫
        (Φ.mapDerivedCategorySingleFunctor 0).app G.obj)

/-- For finite maps the ordinary direct image computes the derived direct image
with proper supports. This comparison retains the Frobenius action. -/
theorem nonempty_equiv_finitePushforward (π : U ⟶ X) [π.IsOver (Spec (.of k₀))]
    [IsFinite π] (G : WeilSheaf k₀ l U) (n : ℤ) :
    Nonempty ((((lowerStar π).obj G).compactlySupportedCohomology n).Equiv
      (G.compactlySupportedCohomology n)) := by
  let e := finitePushforwardIso π G
  obtain ⟨c⟩ := WeilComplex.nonempty_iso_derivedLowerShriek_comp (k₀ := k₀) (l := l)
    π (X ↘ Spec (.of k₀))
  let E := (WeilComplex.derivedLowerShriekIsoOfEq (comp_over π (Spec (.of k₀))).symm).app
    (toComplex.obj G) ≪≫ c.app _ ≪≫
      (WeilComplex.derivedLowerShriek k₀ l (X ↘ Spec (.of k₀))).mapIso e
  exact ⟨WeilComplex.cohomologyEquivOfIso E.symm n⟩

/-- The finite étale pushforward formula holds for every finite morphism. -/
theorem eulerChar_finiteEtalePushforward (π : U ⟶ X) [π.IsOver (Spec (.of k₀))]
    [IsFinite π] (G : WeilSheaf k₀ l U) :
    eulerChar ((lowerStar π).obj G) = eulerChar G := by
  refine finsum_congr fun n ↦ ?_
  obtain ⟨e⟩ := nonempty_equiv_finitePushforward π G n
  rw [e.toLinearEquiv.finrank_eq]

/-- Removing a rational point subtracts its geometric stalk dimension.
The stalk is computed as the geometric sections of the pullback to the point. -/
theorem eulerChar_open_puncture_sub_sections (j : U ⟶ X) [IsOpenImmersion j]
    [j.IsOver (Spec (.of k₀))] (i : Spec (.of k₀) ⟶ X) [i.IsOver (Spec (.of k₀))]
    (hij : Set.range i = (Set.range j)ᶜ) (F : WeilSheaf k₀ l X) :
    eulerChar ((upperStar j).obj F) = eulerChar F -
      Module.finrank (PadicAlgCl l) ((upperStar i).obj F).globalSections.carrier := by
  have : IsClosedImmersion i :=
    isClosedImmersion_of_comp_eq_id (X ↘ Spec (.of k₀)) i (comp_over i (Spec (.of k₀)))
  rw [← compactlySupportedEulerChar_spec]
  exact eq_sub_of_add_eq (compactlySupportedEulerChar_openClosed j i hij F).symm

omit [IsSeparated (X ↘ Spec (.of k₀))] [LocallyOfFiniteType (X ↘ Spec (.of k₀))]
  [QuasiCompact (X ↘ Spec (.of k₀))] in
/-- The rank of a sheaf restricted along a rational point. -/
theorem finrank_sections_at_point (i : Spec (.of k₀) ⟶ X) [i.IsOver (Spec (.of k₀))]
    (F : WeilSheaf k₀ l X) :
    Module.finrank (PadicAlgCl l) ((upperStar i).obj F).globalSections.carrier =
      Module.finrank (PadicAlgCl l) (F.stalk ⟨i (IsLocalRing.closedPoint k₀),
        i.map_mem_finitePoints closedPoint_mem_finitePoints⟩).carrier := by
  let x : (Spec (.of k₀)).finitePoints := ⟨_, closedPoint_mem_finitePoints⟩
  let p := Spec (.of k₀) ↘ Spec (.of k₀)
  let s := p.geometricFiberPointOfFinitePoint x
  have : IsIso p := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso p.geometricFiberToAlgebraicClosure := pullback_snd_iso_of_left_iso _ _
  have hs : s ≫ p.geometricFiberToAlgebraicClosure = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsIso s := isIso_of_comp_hom_eq_id _ hs
  rw [← finrank_stalk_upperStar i F x]
  exact (WeilCoefficients.linearEquivOfIso
    (asIso (((upperStar i).obj F).globalSectionsToStalkObj s))).finrank_eq

/-- Excision at a rational point, with the rank evaluated at that specific
point. Neither smoothness nor lissity is needed. -/
theorem eulerChar_open_puncture_sub (j : U ⟶ X) [IsOpenImmersion j]
    [j.IsOver (Spec (.of k₀))] (i : Spec (.of k₀) ⟶ X) [i.IsOver (Spec (.of k₀))]
    (hij : Set.range i = (Set.range j)ᶜ) (F : WeilSheaf k₀ l X) :
    eulerChar ((upperStar j).obj F) = eulerChar F -
      Module.finrank (PadicAlgCl l) (F.stalk ⟨i (IsLocalRing.closedPoint k₀),
        i.map_mem_finitePoints closedPoint_mem_finitePoints⟩).carrier := by
  rw [eulerChar_open_puncture_sub_sections j i hij, finrank_sections_at_point]

end Calculus

section Constant

attribute [local instance 1100] CategoryTheory.instOverClass

variable (k₀ : Type u) [Field k₀] [Finite k₀] (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

private theorem finrank_discrete (Z : Scheme.{u}) [Finite Z] [DiscreteTopology Z] :
    Module.finrank (PadicAlgCl l) ((WeilCoefficients.toModuleCat l).obj
      ((Sheaf.Γ (Scheme.ProEt.topology Z) (WeilCoefficients.{u} l)).obj
        (ProEtale.adicConstantSheaf l Z))) = Nat.card Z := by
  let := Fintype.ofFinite Z
  let e : (WeilCoefficients.toModuleCat l).obj
      (ModuleCat.of _ (ULift.{u + 1} (PadicAlgCl.locallyFiniteFunctions l Z))) ≃ₗ[PadicAlgCl l]
      (Z → PadicAlgCl l) :=
    { toFun x := x.down.val
      invFun f := ULift.up ⟨⟨f, continuous_of_discreteTopology⟩,
        PadicAlgCl.mem_locallyFiniteFunctions_of_finiteDimensional
          (FiniteDimensional.span_of_finite _ (Set.finite_range _))⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ((WeilCoefficients.linearEquivOfIso ((Sheaf.ΓNatIsoSheafSections _ _
    (Scheme.ProEt.isTerminalMkId Z)).app (ProEtale.adicConstantSheaf l Z))).trans
      e).finrank_eq.trans ((Module.finrank_pi _).trans Nat.card_eq_fintype_card.symm)

/-- A finite boundary contributes its number of geometric points, with no
multiplicities or rationality assumption. -/
theorem eulerChar_constant_finite (Z : Scheme.{u}) [Z.Over (Spec (.of k₀))]
    [IsFinite (Z ↘ Spec (.of k₀))] :
    eulerChar (adicConstant k₀ l Z) = Nat.card (Z ↘ Spec (.of k₀)).geometricFiber := by
  let p := Z ↘ Spec (.of k₀)
  have : IsFinite p.geometricFiberToAlgebraicClosure :=
    inferInstanceAs (IsFinite (pullback.snd p (Scheme.specAlgebraicClosure k₀).hom))
  obtain ⟨_, _⟩ := finite_and_discreteTopology_of_isFinite p.geometricFiberToAlgebraicClosure
  rw [← eulerChar_finiteEtalePushforward p, eulerChar, compactlySupportedEulerChar_spec,
    (globalSectionsLowerStarEquiv p (adicConstant k₀ l Z)).toLinearEquiv.finrank_eq]
  exact congrArg Nat.cast (finrank_discrete l p.geometricFiber)

variable (C : Scheme.{u}) [C.Over (Spec (.of k₀))] [IsProper (C ↘ Spec (.of k₀))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k₀))]
  [GeometricallyConnected (C ↘ Spec (.of k₀))]

/-- The middle Betti number is the degree of the middle Weil factor. -/
theorem finrank_h1_constant_properCurve :
    Module.finrank (PadicAlgCl l) ((adicConstant k₀ l C).cohomology 1).carrier =
      2 * (C ↘ Spec (.of k₀)).genus := by
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k₀))
  have := GeometricallyIntegral.of_smooth_of_geometricallyConnected (C ↘ Spec (.of k₀))
  obtain ⟨P, h, -, -, he⟩ := Scheme.exists_isWeilFactorization_of_prime k₀ l C 1
  have h₁ : (P 1).map (Int.castRingHom (PadicAlgCl l)) =
      ((adicConstant k₀ l C).cohomology 1).localPolynomial := by
    simpa only [Fin.val_one, Nat.cast_one, Scheme.frobeniusCharpolyRev] using he 1
  rw [← FrobeniusModule.natDegree_localPolynomial, ← h₁,
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
    Scheme.Hom.natDegree_eq_two_mul_genus_of_isWeilFactorization _ h]

theorem eulerChar_constant_properCurve :
    eulerChar (adicConstant k₀ l C) = 2 - 2 * ((C ↘ Spec (.of k₀)).genus : ℤ) := by
  let F := adicConstant k₀ l C
  have he (i : ℤ) : Module.finrank (PadicAlgCl l) (F.compactlySupportedCohomology i).carrier =
      Module.finrank (PadicAlgCl l) (F.cohomology i).carrier :=
    (nonempty_equiv_compactlySupportedCohomology_cohomology k₀ l C F i).some.toLinearEquiv
      |>.finrank_eq
  obtain ⟨e, -⟩ := (traceIsomorphism_adicConstant k₀ l C 1).2.2.2 inferInstance
  have h₂ : Module.finrank (PadicAlgCl l) (F.cohomology 2).carrier = 1 :=
    e.finrank_eq.trans (Module.finrank_self _)
  change compactlySupportedEulerChar F = _
  unfold compactlySupportedEulerChar
  simp_rw [he]
  rw [finsum_eq_sum_of_support_subset _ (s := {0, 1, 2})]
  · have hneg : (2 : ℤ).negOnePow = 1 := by decide
    simp [hneg, h₂, show Module.finrank (PadicAlgCl l) (F.cohomology 0).carrier = 1 from
      finrank_cohomology_zero_adicConstant k₀ l C, F, finrank_h1_constant_properCurve]
    ring
  intro i hi
  by_contra h
  change i ∉ ({0, 1, 2} : Finset ℤ) at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  have : Subsingleton (F.cohomology i).carrier :=
    subsingleton_cohomology_adicConstant k₀ l C 1 (by omega)
  exact hi (by simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])

/-- The Euler characteristic of a smooth proper curve minus a finite subscheme. -/
theorem eulerChar_constant_puncturedCurve {U Z : Scheme.{u}} [U.Over (Spec (.of k₀))]
    [IsSeparated (U ↘ Spec (.of k₀))] [LocallyOfFiniteType (U ↘ Spec (.of k₀))]
    [QuasiCompact (U ↘ Spec (.of k₀))] [Z.Over (Spec (.of k₀))]
    [IsFinite (Z ↘ Spec (.of k₀))]
    (j : U ⟶ C) [IsOpenImmersion j] [j.IsOver (Spec (.of k₀))]
    (i : Z ⟶ C) [IsClosedImmersion i] [i.IsOver (Spec (.of k₀))]
    (hij : Set.range i = (Set.range j)ᶜ) :
    eulerChar (adicConstant k₀ l U) =
      2 - 2 * ((C ↘ Spec (.of k₀)).genus : ℤ) - Nat.card (Z ↘ Spec (.of k₀)).geometricFiber := by
  rw [← eulerChar_constant_properCurve k₀ l C, ← eulerChar_constant_finite k₀ l Z]
  have h := compactlySupportedEulerChar_openClosed j i hij (adicConstant k₀ l C)
  rw [compactlySupportedEulerChar_congr (upperStarAdicConstantIso (l := l) j),
    compactlySupportedEulerChar_congr (upperStarAdicConstantIso (l := l) i)] at h
  exact eq_sub_of_add_eq h.symm

end Constant

section TraceBound

variable {k₀ : Type u} [Field k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {S : Finset k₀} {r : ℕ}

/-- The tame Euler formula determines the first Betti number when coinvariants vanish. -/
theorem finrank_h1_eq_of_tame_eulerChar [Finite k₀]
    {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)} (hS : S.Nonempty)
    (hF : F.IsLisse) (hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier)
    (hχ : eulerChar F = (1 - (S.card : ℤ)) * r) :
    Module.finrank (PadicAlgCl l) (F.compactlySupportedCohomology 1).carrier =
      (S.card - 1) * r := by
  have hb : 2 ≤ S.card + 1 := Nat.succ_le_succ hS.card_pos
  rw [show S.card - 1 = S.card + 1 - 2 by omega]
  apply finrank_h1_eq_of_eulerChar hF hcoinv hb
  rw [← show 1 - (S.card : ℤ) = 2 - ((S.card + 1 : ℕ) : ℤ) by omega]
  exact hχ

/-- The ground-field trace bound for a punctually pure sheaf satisfying the tame
Euler formula, with the finite punctures counted by `S`. -/
theorem lem_curve_of_tame_eulerChar [Fintype k₀] [DecidableEq k₀]
    {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)} {ι : PadicAlgCl l →+* ℂ} {w : ℝ}
    (hS : S.Nonempty) (hF : F.IsLisse) (hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier)
    (hw : F.IsPunctuallyPureOfWeight ι w) (hχ : eulerChar F = (1 - (S.card : ℤ)) * r) :
    ‖∑ x ∈ Finset.univ.filter (· ∉ S),
      if hx : x ∉ S then ι (F.traceFunction 1 (puncturedAffineLinePoint k₀ S x hx)) else 0‖ ≤
      ((S.card : ℝ) - 1) * r * (Fintype.card k₀ : ℝ) ^ ((w + 1) / 2) := by
  have h := norm_sum_puncturedAffineLine_le_finrank_h1 hF hcoinv hw
  rw [finrank_h1_eq_of_tame_eulerChar hS hF hcoinv hχ, Nat.cast_mul,
    Nat.cast_sub hS.card_pos, Nat.cast_one, Nat.card_eq_fintype_card] at h
  exact h

end TraceBound

section Polynomials

open Polynomial IntermediateField FiniteField

variable {k : Type u} [Field k] [Finite k]

open Classical in
private def monics (k : Type u) [Field k] [Finite k] (n : ℕ) : Finset k[X] := by
  have hf : Set.Finite {p : k[X] | p.IsMonicOfDegree n} := by
    apply Finite.of_injective (fun p : {p : k[X] | p.IsMonicOfDegree n} ↦
      fun i : Fin n ↦ p.val.coeff i)
    rintro ⟨p, hp⟩ ⟨q, hq⟩ he
    apply Subtype.ext
    ext i
    rcases lt_or_ge i n with hi | hi
    · exact congrFun he ⟨i, hi⟩
    exact IsMonicOfDegree.coeff_eq hp hq hi
  exact hf.toFinset

@[simp] private lemma mem_monics {p : k[X]} {n : ℕ} :
    p ∈ monics k n ↔ p.IsMonicOfDegree n :=
  Set.Finite.mem_toFinset _

/-- The product of the linear factors over a full cycle of length `[L : k]`.
An element of a proper subfield contributes a repeated irreducible factor. -/
private def orbitPoly (k : Type u) [Field k] {L : Type u} [Field L] [Algebra k L] (x : L) :
    k[X] := minpoly k x ^ Module.finrank k⟮x⟯ L

private lemma orbit_monic (k : Type u) [Field k] {L : Type u} [Field L] [Algebra k L]
    [Module.Finite k L] (x : L) :
    (orbitPoly k x).IsMonicOfDegree (Module.finrank k L) := by
  refine ⟨?_, (minpoly.monic (IsIntegral.of_finite k x)).pow _⟩
  rw [orbitPoly, natDegree_pow, mul_comm, ← adjoin.finrank (IsIntegral.of_finite k x),
    Module.finrank_mul_finrank]

local notation "L" n => galoisExtension k n

local instance extFinite (n : ℕ) : Fintype (L n) :=
  @Fintype.ofFinite _ (Module.finite_of_finite k)

open Classical in
private lemma count_minpoly {p : k[X]} (hp : p.Monic) (hir : Irreducible p)
    {m : ℕ} (hm : m ≠ 0) (hd : p.natDegree ∣ m) :
    (Finset.univ.filter (fun x : L m ↦ p = minpoly k x)).card = p.natDegree := by
  have hcard : Nat.card (L m) = Nat.card k ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := k), finrank_galoisExtension k m hm]
  have hs : (p.map (algebraMap k (L m))).Splits := by
    apply (Polynomial.splits_X_pow_nat_card_sub_X (K := L m)).of_dvd
    · apply ne_zero_of_natDegree_gt (n := 0)
      rw [natDegree_X_pow_sub_X (Finite.one_lt_card (α := L m))]
      exact Nat.card_pos
    simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, hcard] using
      Polynomial.map_dvd (algebraMap k (L m))
        (hir.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd)
  rw [← card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hir) hs]
  symm
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [mem_rootSet, hir.ne_zero, minpoly.eq_iff_aeval_eq_zero hir hp]

open Classical in
private def countOrbits (q : k[X]) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : L m ↦ orbitPoly k x ∣ q)).card

private lemma countOrbits_mul {p q : k[X]} (hp : p.Monic) (hir : Irreducible p)
    (hq : q ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    countOrbits (p * q) m = countOrbits q m +
      if m = p.natDegree * (multiplicity p q + 1) then p.natDegree else 0 := by
  classical
  have he (x : L m) :
      (if orbitPoly k x ∣ p * q then 1 else 0 : ℕ) =
        (if orbitPoly k x ∣ q then 1 else 0) +
        if m = p.natDegree * (multiplicity p q + 1) then
          (if p = minpoly k x then 1 else 0) else 0 := by
    let a := minpoly k x
    have ha : Irreducible a := minpoly.irreducible (IsIntegral.of_finite k x)
    have hf := FiniteMultiplicity.of_not_isUnit ha.not_isUnit (mul_ne_zero hir.ne_zero hq)
    have hf' := FiniteMultiplicity.of_not_isUnit ha.not_isUnit hq
    have hdeg : a.natDegree * Module.finrank k⟮x⟯ (L m) = m := by
      rw [← adjoin.finrank (IsIntegral.of_finite k x), Module.finrank_mul_finrank,
        finrank_galoisExtension k m hm]
    unfold orbitPoly
    rw [hf.pow_dvd_iff_le_multiplicity, hf'.pow_dvd_iff_le_multiplicity,
      multiplicity_mul ha.prime hf]
    by_cases h : p = a
    · subst p
      have hh : m = a.natDegree * (multiplicity a q + 1) ↔
          Module.finrank k⟮x⟯ (L m) = multiplicity a q + 1 :=
        by
          constructor
          · intro e
            exact (mul_right_inj' ha.natDegree_pos.ne').mp (hdeg.trans e)
          · intro e
            exact hdeg.symm.trans (congrArg _ e)
      rw [multiplicity_self (FiniteMultiplicity.of_not_isUnit ha.not_isUnit ha.ne_zero),
        ite_eq_left (show a = minpoly k x from rfl)]
      simp only [hh]
      split_ifs <;> omega
    have hnd : ¬a ∣ p := fun hd ↦ h (eq_of_monic_of_associated hp
      (minpoly.monic (IsIntegral.of_finite k x)) (ha.associated_of_dvd hir hd).symm)
    simp [multiplicity_eq_zero_of_not_dvd hnd, show p ≠ minpoly k x from h]
  unfold countOrbits
  simp_rw [Finset.card_filter, he]
  rw [Finset.sum_add_distrib, Finset.sum_ite_irrel, ← Finset.card_filter]
  split
  · next h =>
      rw [← Finset.card_filter, count_minpoly hp hir hm (by rw [h]; exact dvd_mul_right _ _)]
  · simp

/-- Count a degree-`d` prime factor once for each of its roots and each power
dividing the polynomial. The sum thus counts degree with multiplicity. -/
private lemma sum_countOrbits (q : k[X]) (hq : q.Monic) (n : ℕ) (hn : q.natDegree ≤ n) :
    ∑ i ∈ Finset.range n, countOrbits q (i + 1) = q.natDegree := by
  classical
  induction q using WellFounded.induction (measure (natDegree (R := k))).wf with
  | h q ih =>
    by_cases hu : IsUnit q
    · rw [natDegree_eq_zero_of_isUnit hu]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro x _ hd
      have hz := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_unit hd hu)
      rw [(orbit_monic k x).natDegree_eq, finrank_galoisExtension k _ (Nat.succ_ne_zero _)] at hz
      exact Nat.succ_ne_zero _ hz
    obtain ⟨p, hp, hir, r, rfl⟩ := exists_monic_irreducible_factor q hu
    have hr := hp.of_mul_monic_left hq
    have hd := natDegree_mul hp.ne_zero hr.ne_zero
    have hpos := hir.natDegree_pos
    have hrec := ih r (show r.natDegree < (p * r).natDegree by omega) hr (by omega)
    let d := p.natDegree * (multiplicity p r + 1)
    have hdpos : 0 < d := Nat.mul_pos hpos (Nat.succ_pos _)
    have hdle : d ≤ n := by
      have hdiv : p ^ multiplicity p r ∣ r := pow_multiplicity_dvd _ _
      have h := natDegree_le_of_dvd hdiv hr.ne_zero
      rw [natDegree_pow, mul_comm] at h
      unfold d
      rw [mul_add, mul_one]
      omega
    simp_rw [countOrbits_mul hp hir hr.ne_zero (Nat.succ_ne_zero _)]
    rw [Finset.sum_add_distrib, hrec, hd, add_comm r.natDegree]
    congr 1
    rw [Finset.sum_eq_single_of_mem (d - 1) (Finset.mem_range.mpr (by omega))]
    · exact ite_eq_left (Nat.sub_add_cancel hdpos)
    intro i _ hi
    exact ite_eq_right (show i + 1 ≠ d by omega)

variable {E : Type*} [Field E]

private def coeffSum (W : k[X] → E) (n : ℕ) : E := ∑ p ∈ monics k n, W p

open Classical in
private lemma sum_divisors (W : k[X] → E) (hmul : ∀ p q, W (p * q) = W p * W q)
    {n m : ℕ} (hm : m ≤ n) {a : k[X]} (ha : a.IsMonicOfDegree m) :
    W a * coeffSum W (n - m) = ∑ p ∈ (monics k n).filter (a ∣ ·), W p := by
  classical
  rw [coeffSum, Finset.mul_sum]
  refine Finset.sum_bij (fun q _ ↦ a * q) ?_ ?_ ?_ (fun q _ ↦ (hmul _ _).symm)
  · intro q hq
    exact Finset.mem_filter.mpr ⟨mem_monics.mpr (Nat.add_sub_of_le hm ▸
      ha.mul (mem_monics.mp hq)), dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h ↦ mul_left_cancel₀ ha.ne_zero h
  · intro p hp
    obtain ⟨h, q, rfl⟩ := Finset.mem_filter.mp hp
    refine ⟨q, mem_monics.mpr (IsMonicOfDegree.of_mul_left ha ?_), rfl⟩
    rw [Nat.add_sub_of_le hm]
    exact mem_monics.mp h

open PowerSeries in
private lemma derivative_coeffSum (W : k[X] → E) (hmul : ∀ p q, W (p * q) = W p * W q)
    (P : E[X]) (hP : ∀ n, P.coeff n = coeffSum W n) :
    PowerSeries.X * derivative (R := E) (P : E⟦X⟧) =
      (PowerSeries.mk fun m ↦ if m = 0 then 0 else ∑ x : L m, W (orbitPoly k x)) *
        (P : E⟦X⟧) := by
  classical
  ext n
  rw [coeff_X_mul_derivative, PowerSeries.coeff_mul]
  simp only [coeff_mk, Polynomial.coeff_coe, hP]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (if i = 0 then 0 else ∑ x : L i, W (orbitPoly k x)) * coeffSum W j),
    Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero]
  have he (i : ℕ) (hi : i ∈ Finset.range n) :
      (∑ x : L (i + 1), W (orbitPoly k x)) * coeffSum W (n - (i + 1)) =
        ∑ p ∈ monics k n, (countOrbits p (i + 1) : E) * W p := by
    rw [Finset.sum_mul]
    have hm (x : L (i + 1)) : (orbitPoly k x).IsMonicOfDegree (i + 1) := by
      simpa only [finrank_galoisExtension k _ (Nat.succ_ne_zero i)] using orbit_monic k x
    simp_rw [fun x ↦ sum_divisors W hmul (Finset.mem_range.mp hi) (hm x), Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [Finset.sum_congr rfl he, Finset.sum_comm, coeffSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have H := mem_monics.mp hp
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_countOrbits p H.monic n H.natDegree_eq.le,
    H.natDegree_eq]

omit [Finite k] in
private lemma norm_orbit {K : Type u} [Field K] [Algebra k K] [Module.Finite k K]
    (x : K) (s : k) :
    Algebra.norm k (x - algebraMap k K s) =
      (-1) ^ Module.finrank k K * (orbitPoly k x).eval s := by
  have h (y : K) : Algebra.norm k y =
      (-1) ^ Module.finrank k K *
        ((minpoly k y).coeff 0 ^ Module.finrank k⟮y⟯ K) := by
    have hy := IsIntegral.of_finite k y
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hy,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen,
      adjoin.powerBasis_dim, minpoly_gen, mul_pow, ← pow_mul,
      ← adjoin.finrank hy, Module.finrank_mul_finrank]
  have hd : (minpoly k (x - algebraMap k K s)).natDegree = (minpoly k x).natDegree := by
    rw [sub_eq_add_neg, ← map_neg, minpoly.add_algebraMap, natDegree_comp,
      natDegree_X_sub_C, mul_one]
  have he : Module.finrank k⟮x - algebraMap k K s⟯ K = Module.finrank k⟮x⟯ K := by
    apply (mul_right_inj' (minpoly.natDegree_pos (IsIntegral.of_finite k x)).ne').mp
    conv_lhs => rw [← hd, ← adjoin.finrank (IsIntegral.of_finite k _), Module.finrank_mul_finrank]
    rw [← adjoin.finrank (IsIntegral.of_finite k x), Module.finrank_mul_finrank]
  rw [h, he, orbitPoly, eval_pow, coeff_zero_eq_eval_zero, sub_eq_add_neg, ← map_neg,
    minpoly.add_algebraMap, eval_comp, eval_sub, eval_X, eval_C, zero_sub, neg_neg]

end Polynomials

section Characters

open Polynomial FiniteField

variable {k : Type u} [Field k] [Fintype k] [DecidableEq k]

private lemma quadratic_norm (hk : ringChar k ≠ 2) {K : Type u} [Field K] [Fintype K]
    [DecidableEq K] [Algebra k K] [Module.Finite k K] (x : K) :
    quadraticChar k (Algebra.norm k x) = quadraticChar K x := by
  by_cases hx : x = 0
  · simp [hx]
  have hK : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq k K]; exact hk
  have hd : Fintype.card k - 1 ∣ Fintype.card K - 1 := by
    rw [Module.card_eq_pow_finrank (K := k) (V := K)]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  have he : ((Fintype.card K - 1) / (Fintype.card k - 1)) * (Fintype.card k / 2) =
      Fintype.card K / 2 := by
    have h₁ := odd_card_of_char_ne_two hk
    have h₂ := odd_card_of_char_ne_two hK
    have h := Nat.div_mul_cancel hd
    rw [show Fintype.card k - 1 = (Fintype.card k / 2) * 2 by omega, ← mul_assoc] at h
    rw [show Fintype.card k - 1 = (Fintype.card k / 2) * 2 by omega]
    omega
  rw [quadraticChar_eq_pow_of_char_ne_two hk (mt Algebra.norm_eq_zero_iff.mp hx),
    quadraticChar_eq_pow_of_char_ne_two hK hx]
  have ht : Algebra.norm k x ^ (Fintype.card k / 2) = 1 ↔ x ^ (Fintype.card K / 2) = 1 := by
    rw [← (algebraMap k K).injective.eq_iff, map_one, map_pow, algebraMap_norm_eq_pow,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← pow_mul, he]
  simp only [ht]

end Characters

section Interpolation

open Polynomial

variable {k : Type u} [Field k] [Fintype k] {E : Type*} [Field E] [CharZero E]
  {I : Type u} [Fintype I]
  {v : I → k} (hv : Function.Injective v) (w : I → k → E)

include hv in
private lemma coeffSum_vanish (a : I) (ha : ∑ t, w a t = 0)
    {n : ℕ} (hn : Fintype.card I ≤ n) :
    coeffSum (fun p ↦ ∏ i, w i (p.eval (v i))) n = 0 := by
  classical
  let b := Lagrange.basis Finset.univ v a
  let f (p : k[X]) := ∏ i, w i (p.eval (v i))
  have hin : Set.InjOn v ↑(Finset.univ : Finset I) := hv.injOn
  have hb : b.natDegree < n := by
    have : Nonempty I := ⟨a⟩
    have := Fintype.card_pos (α := I)
    rw [show b.natDegree = _ from Lagrange.natDegree_basis hin (Finset.mem_univ a),
      Finset.card_univ]
    omega
  have ht (t : k) : ∑ p ∈ monics k n, f (p + C t * b) = coeffSum f n := by
    have htb := (natDegree_C_mul_le t b).trans_lt hb
    refine Finset.sum_bij' (fun p _ ↦ p + C t * b) (fun p _ ↦ p - C t * b) ?_ ?_
      (fun _ _ ↦ add_sub_cancel_right _ _) (fun _ _ ↦ sub_add_cancel _ _) (fun _ _ ↦ rfl)
    · exact fun p hp ↦ mem_monics.mpr ((mem_monics.mp hp).add_right htb)
    · exact fun p hp ↦ mem_monics.mpr ((mem_monics.mp hp).sub htb)
  have hz (p : k[X]) : ∑ t, f (p + C t * b) = 0 := by
    have he (t : k) : f (p + C t * b) =
        w a (p.eval (v a) + t) * ∏ i ∈ Finset.univ.erase a, w i (p.eval (v i)) := by
      unfold f
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      congr 1
      · rw [eval_add, eval_mul, eval_C, Lagrange.eval_basis_self hin (Finset.mem_univ a),
          mul_one]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [eval_add, eval_mul, Lagrange.eval_basis_of_ne
        (Finset.mem_erase.mp hi).1.symm (Finset.mem_univ i), mul_zero, add_zero]
    simp_rw [he]
    have hsum : ∑ t, w a (p.eval (v a) + t) = 0 :=
      (Equiv.sum_comp (Equiv.addLeft (p.eval (v a))) (w a)).trans ha
    rw [← Finset.sum_mul, hsum, zero_mul]
  have h := Finset.sum_comm (s := Finset.univ) (t := monics k n)
    (f := fun t p ↦ f (p + C t * b))
  simp_rw [ht, hz, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

omit [CharZero E] [Fintype k] [Fintype I] in
private lemma map_sum_char (ψ : AddChar k E) (s : Finset I) (f : I → k) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha,
      AddChar.map_add_eq_mul, ih]

omit [CharZero E] in
include hv in
private lemma interpolation_transform (a : I) (ha : ∑ t, w a t = 0)
    (hmul : ∀ i x y, w i (x * y) = w i x * w i y) (ψ : AddChar k E) :
    ∃ c : I → k, (∀ i, c i ≠ 0) ∧
      (∏ i, ∑ t, w i t * ψ (c i * t)) =
        coeffSum (fun p ↦ ∏ i, w i (p.eval (v i))) (Fintype.card I - 1) *
          ∑ z, (∏ i, w i z) * (ψ z - 1) := by
  classical
  let n := Fintype.card I - 1
  have : Nonempty I := ⟨a⟩
  have hn : n + 1 = Fintype.card I := Nat.sub_add_cancel Fintype.card_pos
  let B (i : I) := Lagrange.basis Finset.univ v i
  let c (i : I) := (B i).coeff n
  let A (x : I → k) := ∑ i, c i * x i
  let f (x : I → k) := ∏ i, w i (x i)
  let D (z : k) := Finset.univ.filter (fun x : I → k ↦ A x = z)
  have hin : Set.InjOn v ↑(Finset.univ : Finset I) := hv.injOn
  have hc (i : I) : c i ≠ 0 := by
    have hd : (B i).natDegree = n := by
      unfold B n
      rw [Lagrange.natDegree_basis hin (Finset.mem_univ i), Finset.card_univ]
    unfold c
    rw [← hd]
    exact leadingCoeff_ne_zero.mpr (Lagrange.basis_ne_zero hin (Finset.mem_univ i))
  let P := Lagrange.interpolate Finset.univ v
  have hP (x : I → k) : (P x).coeff n = A x := by
    rw [show P x = _ from Lagrange.interpolate_apply _ _ x, finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_C_mul, mul_comm]
  have hdeg (x : I → k) : (P x).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    have h := Lagrange.degree_interpolate_lt x hin
    rw [Finset.card_univ, ← hn, degree_lt_iff_coeff_zero] at h
    exact fun j hj ↦ h j hj
  have heval (x : I → k) (i : I) : (P x).eval (v i) = x i :=
    Lagrange.eval_interpolate_at_node x hin (Finset.mem_univ i)
  have hs : ∑ x ∈ D 1, f x = coeffSum (fun p ↦ ∏ i, w i (p.eval (v i))) n := by
    refine Finset.sum_bij (fun x _ ↦ P x) ?_ ?_ ?_ ?_
    · intro x hx
      exact mem_monics.mpr ((isMonicOfDegree_iff _ _).mpr
        ⟨hdeg x, (hP x).trans (Finset.mem_filter.mp hx).2⟩)
    · intro x _ y _ h
      funext i
      rw [← heval x i, ← heval y i, h]
    · intro p hp
      have h := mem_monics.mp hp
      have hd : p.degree < (Finset.univ : Finset I).card := by
        rw [Finset.card_univ, ← natDegree_lt_iff_degree_lt h.ne_zero, h.natDegree_eq]
        omega
      have he : P (fun i ↦ p.eval (v i)) = p := (Lagrange.eq_interpolate hin hd).symm
      refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
      rw [← hP, he]
      exact ((isMonicOfDegree_iff _ _).mp h).2
    · intro x _
      exact Finset.prod_congr rfl fun i _ ↦ congrArg (w i) (heval x i).symm
  have hne (z : k) (hz : z ≠ 0) : ∑ x ∈ D z, f x =
      (∏ i, w i z) * ∑ x ∈ D 1, f x := by
    have hA (b : k) (x : I → k) : A (fun i ↦ b * x i) = b * A x := by
      unfold A
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij' (fun x _ i ↦ z * x i) (fun y _ i ↦ z⁻¹ * y i) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hA, (Finset.mem_filter.mp hx).2, mul_one]⟩
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hA, (Finset.mem_filter.mp hy).2, inv_mul_cancel₀ hz]⟩
    · exact fun x _ ↦ funext fun i ↦ inv_mul_cancel_left₀ hz _
    · exact fun y _ ↦ funext fun i ↦ mul_inv_cancel_left₀ hz _
    · intro x _
      simp only [f, hmul, Finset.prod_mul_distrib]
  have hzero : ∑ x, f x = 0 := by
    rw [show (∑ x, f x) = ∏ i, ∑ t, w i t from (Fintype.prod_sum w).symm]
    exact Finset.prod_eq_zero (Finset.mem_univ a) ha
  refine ⟨c, hc, ?_⟩
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib, ← map_sum_char]
  change ∑ x, f x * ψ (A x) = coeffSum _ n * _
  rw [← sub_zero (∑ x, f x * ψ (A x)), ← hzero, ← Finset.sum_sub_distrib,
    ← Finset.sum_fiberwise _ A, ← hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have he : (∑ x ∈ D z, (f x * ψ (A x) - f x)) = (∑ x ∈ D z, f x) * (ψ z - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2, mul_sub, mul_one]
  rw [he]
  by_cases h : z = 0
  · simp [h]
  rw [hne z h]
  ring

end Interpolation

section Mask

open Polynomial FiniteField

variable {k : Type u} [Field k] [Fintype k] [DecidableEq k] {l : ℕ} [Fact l.Prime]
  {S T : Finset k}

/-- At a puncture outside the mask the local character is trivial on units
and zero at zero. This omits its Euler factor. -/
private def localWeight (l : ℕ) [Fact l.Prime] (T : Finset k) (s x : k) : PadicAlgCl l :=
  if s ∈ T then quadraticChar k x else if x = 0 then 0 else 1

private lemma localWeight_mul (s x y : k) :
    localWeight l T s (x * y) = localWeight l T s x * localWeight l T s y := by
  by_cases h : s ∈ T
  · simp only [localWeight, h, ↓reduceIte, map_mul, Int.cast_mul]
  simp only [localWeight, h, ↓reduceIte, mul_eq_zero]
  split_ifs <;> simp_all

private def maskWeight (l : ℕ) [Fact l.Prime] (S T : Finset k) (p : k[X]) : PadicAlgCl l :=
  ∏ i : S, localWeight l T i ((-1) ^ p.natDegree * p.eval i.val)

private lemma maskWeight_mul (p q : k[X]) :
    maskWeight l S T (p * q) = maskWeight l S T p * maskWeight l S T q := by
  unfold maskWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← localWeight_mul, eval_mul]
  congr 1
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  rw [natDegree_mul hp hq, pow_add]
  ring

private lemma coeffSum_maskWeight (n : ℕ) :
    coeffSum (maskWeight l S T) n =
      (∏ i : S, localWeight l T i ((-1) ^ n)) *
        coeffSum (fun p ↦ ∏ i : S, localWeight l T i (p.eval i.val)) n := by
  unfold coeffSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [maskWeight, (mem_monics.mp hp).natDegree_eq, localWeight_mul,
    Finset.prod_mul_distrib]

end Mask

section Magnitude

open FiniteField

variable {k : Type u} [Field k] [Fintype k] [DecidableEq k] {l : ℕ} [Fact l.Prime]
  {S T : Finset k} (ι : PadicAlgCl l →+* ℂ) (hk : ringChar k ≠ 2)
  {ψ : AddChar k (PadicAlgCl l)} (hψ : ψ ≠ 1)

include hk hψ in
private lemma norm_localWeight (s c : k) (hc : c ≠ 0) :
    ‖ι (∑ x, localWeight l T s x * ψ (c * x))‖ ^ 2 =
      if s ∈ T then (Fintype.card k : ℝ) else 1 := by
  by_cases h : s ∈ T
  · simp only [localWeight, h, ↓reduceIte]
    rw [quadGaussSum_mul_left hk, map_mul, norm_mul, norm_quadGaussSum hk hψ ι, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    rcases quadraticChar_dichotomy hc with he | he <;> simp [he]
  have he (x : k) : localWeight l T s x * ψ (c * x) =
      ψ (c * x) - if x = 0 then 1 else 0 := by
    by_cases hx : x = 0 <;> simp [localWeight, h, hx]
  simp_rw [he, Finset.sum_sub_distrib]
  have hz : ∑ x, ψ (c * x) = 0 :=
    (Equiv.sum_comp (Equiv.mulLeft₀ c hc) ψ).trans (AddChar.sum_eq_zero_of_ne_one hψ)
  simp [h, hz]

private lemma prod_localWeight (hT : T ⊆ S) (z : k) (hz : z ≠ 0) :
    ∏ j : S, localWeight l T j.val z = (quadraticChar k z : PadicAlgCl l) ^ T.card := by
  rw [← Finset.prod_subtype S (p := (· ∈ S)) (by simp) (fun j ↦ localWeight l T j z)]
  simp only [localWeight, hz, ↓reduceIte, Finset.prod_ite_mem,
    Finset.inter_eq_right.mpr hT, Finset.prod_const]

include hk hψ in
private lemma norm_transform (hT : T ⊆ S) :
    ‖ι (∑ z, (∏ j : S, localWeight l T j.val z) * (ψ z - 1))‖ ^ 2 =
      (Fintype.card k : ℝ) ^ (if Even T.card then 2 else 1 : ℕ) := by
  rcases Nat.even_or_odd T.card with he | ho
  · have heq (z : k) : (∏ j : S, localWeight l T j.val z) * (ψ z - 1) = ψ z - 1 := by
      by_cases hz : z = 0
      · simp [hz]
      rw [prod_localWeight hT z hz]
      rcases quadraticChar_dichotomy hz with h | h <;> simp [h, he.neg_one_pow]
    simp_rw [heq, Finset.sum_sub_distrib, AddChar.sum_eq_zero_of_ne_one hψ]
    simp [he]
  · have heq (z : k) : (∏ j : S, localWeight l T j.val z) * (ψ z - 1) =
        (quadraticChar k z : PadicAlgCl l) * ψ z - quadraticChar k z := by
      by_cases hz : z = 0
      · simp [hz]
      rw [prod_localWeight hT z hz, ← mul_sub_one]
      rcases quadraticChar_dichotomy hz with h | h <;> simp [h, ho.neg_one_pow]
    simp_rw [heq, Finset.sum_sub_distrib, ← Int.cast_sum, quadraticChar_sum_zero hk,
      Int.cast_zero, sub_zero]
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), pow_one]
    change ‖ι (quadGaussSum ψ)‖ ^ 2 = _
    rw [norm_quadGaussSum hk hψ ι, Real.sq_sqrt (Nat.cast_nonneg _)]

include hk in
private lemma norm_leading_mask (hT : T ⊆ S) (hne : T.Nonempty) :
    ‖ι (coeffSum (maskWeight l S T) (S.card - 1))‖ ^ 2 *
        (Fintype.card k : ℝ) ^ (if Even T.card then 2 else 1 : ℕ) =
      (Fintype.card k : ℝ) ^ T.card := by
  obtain ⟨a, ha⟩ := hne
  let i : S := ⟨a, hT ha⟩
  let w (j : S) := localWeight l T j.val
  have hz : ∑ t, w i t = 0 := by
    simp only [w, i, localWeight, ha, ↓reduceIte, ← Int.cast_sum, quadraticChar_sum_zero hk,
      Int.cast_zero]
  have hv : Function.Injective (fun j : S ↦ j.val) := Subtype.val_injective
  have hchar : ringChar (PadicAlgCl l) ≠ ringChar k := by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime k (ringChar k)).ne_zero.symm
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed k (PadicAlgCl l) hchar
  obtain ⟨c, hc, he⟩ := interpolation_transform hv w i hz (fun j ↦ localWeight_mul j.val) ψ
  rw [Fintype.card_coe] at he
  have hs : ‖ι (∏ j : S, localWeight l T j.val ((-1 : k) ^ (S.card - 1)))‖ = 1 := by
    have h : (-1 : k) ^ (S.card - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    rw [prod_localWeight hT _ h]
    rcases quadraticChar_dichotomy h with h | h <;> simp [h]
  rw [coeffSum_maskWeight, map_mul, norm_mul, hs, one_mul, ← norm_transform ι hk hψ hT,
    ← mul_pow, ← norm_mul, ← map_mul, ← he, map_prod, norm_prod, ← Finset.prod_pow]
  have hw (j : S) : ‖ι (∑ x, w j x * ψ (c j * x))‖ ^ 2 =
      if j.val ∈ T then (Fintype.card k : ℝ) else 1 :=
    norm_localWeight ι hk hψ j.val _ (hc j)
  simp_rw [hw]
  rw [← Finset.prod_subtype S (p := (· ∈ S)) (by simp)
    (fun j ↦ if j ∈ T then (Fintype.card k : ℝ) else 1),
    Finset.prod_ite_mem, Finset.inter_eq_right.mpr hT, Finset.prod_const]

open Polynomial

private lemma exists_maskPolynomial (l : ℕ) [Fact l.Prime] (hk : ringChar k ≠ 2)
    (hT : T ⊆ S) (hne : T.Nonempty) :
    ∃ P : (PadicAlgCl l)[X], (∀ n, P.coeff n = coeffSum (maskWeight l S T) n) ∧
      P.coeff 0 = 1 ∧ P.natDegree = S.card - 1 := by
  obtain ⟨a, ha⟩ := hne
  let i : S := ⟨a, hT ha⟩
  let w (j : S) := localWeight l T j.val
  have hz : ∑ t, w i t = 0 := by
    simp only [w, i, localWeight, ha, ↓reduceIte, ← Int.cast_sum, quadraticChar_sum_zero hk,
      Int.cast_zero]
  have hv : Function.Injective (fun j : S ↦ j.val) := Subtype.val_injective
  let W := maskWeight l S T
  have hvan (n : ℕ) (hn : S.card ≤ n) : coeffSum W n = 0 := by
    rw [coeffSum_maskWeight, coeffSum_vanish hv w i hz (by simpa using hn), mul_zero]
  let P := ∑ j ∈ Finset.range S.card, monomial j (coeffSum W j)
  have hP (n : ℕ) : P.coeff n = coeffSum W n := by
    simp only [P, finsetSum_coeff, coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_range]
    split
    · rfl
    · exact (hvan n (by omega)).symm
  refine ⟨P, hP, ?_, ?_⟩
  · have hm : monics k 0 = {1} := by ext p; simp
    rw [hP, coeffSum, hm, Finset.sum_singleton]
    simp only [W, maskWeight, natDegree_one, pow_zero, eval_one, mul_one, localWeight,
      map_one, Int.cast_one, one_ne_zero, ↓reduceIte, ite_self, Finset.prod_const_one]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ (hP n).trans (hvan n (by omega))
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex l
  have hh := norm_leading_mask ι hk hT ⟨a, ha⟩
  rw [hP]
  intro h
  rw [h, map_zero, norm_zero, zero_pow (by decide), zero_mul] at hh
  exact (ne_of_gt (by positivity)) hh.symm

end Magnitude

section MaskTrace

open Polynomial FiniteField

variable {k : Type u} [Field k] [Fintype k] [DecidableEq k] {l : ℕ} [Fact l.Prime]
  [Fact (ringChar k ≠ l)] [Fact (ringChar k ≠ 2)] {S T : Finset k}

local notation "K" n => galoisExtension k n

attribute [local instance] extFinite

private lemma trace_maskWeight (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]
    (hT : T ⊆ S) {m : ℕ} (hm : m ≠ 0) :
    ∑ᶠ y, (maskKummerOnPunctured k l S T hT).traceFunction m y =
      ∑ x : K m, maskWeight l S T (orbitPoly k x) := by
  classical
  let e := puncturedAffineLinePointsEquiv k S (K m)
  rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype]
  let good (x : K m) := ∀ s ∈ S, x ≠ algebraMap k (K m) s
  let f (x : K m) := maskWeight l S T (orbitPoly k x)
  have he (x : K m) : f x =
      ∏ i ∈ S, localWeight l T i (Algebra.norm k (x - algebraMap k _ i)) := by
    unfold f maskWeight
    simp_rw [norm_orbit, (orbit_monic k x).natDegree_eq]
    rw [Finset.prod_subtype S (p := (· ∈ S)) (by simp)]
  have hz (x : K m) (hx : ¬good x) : f x = 0 := by
    unfold good at hx
    push Not at hx
    obtain ⟨s, hs, rfl⟩ := hx
    rw [he]
    exact Finset.prod_eq_zero hs (by simp [localWeight])
  have hsum : ∑ x : {x // good x}, f x = ∑ x, f x := by
    rw [← Finset.sum_subtype (Finset.univ.filter good) (by simp)]
    exact Finset.sum_filter_of_ne fun x _ h ↦ Classical.byContradiction fun hx ↦ h (hz x hx)
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [traceFunction_maskKummerOnPunctured_extension k l S T hT hm, e.apply_symm_apply, he]
  have hloc (s : k) (hs : s ∈ S) :
      localWeight l T s (Algebra.norm k (x.val - algebraMap k _ s)) =
        if s ∈ T then (quadraticChar (K m) (x.val - algebraMap k _ s) : PadicAlgCl l)
        else 1 := by
    have h := sub_ne_zero.mpr (x.property s hs)
    simp only [localWeight, quadratic_norm (Fact.out : ringChar k ≠ 2),
      Algebra.norm_eq_zero_iff, h, ↓reduceIte]
  rw [Finset.prod_congr rfl hloc, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hT]

end MaskTrace

section PolynomialTrace

open PowerSeries

variable {E : Type*} [Field E] [CharZero E]

private def powers (H : FrobeniusModule.{u} E) : E⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else LinearMap.trace E _ (H.frobeniusEnd ^ n)

private lemma localPolynomial_eq_mul (A B : FrobeniusModule.{u} E) (P : Polynomial E)
    (h₀ : P.coeff 0 = 1) (hP : X * derivative (R := E) (P : E⟦X⟧) =
      (powers B - powers A) * (P : E⟦X⟧)) :
    A.localPolynomial = P * B.localPolynomial := by
  have hA : X * derivative (R := E) (A.localPolynomial : E⟦X⟧) =
      -powers A * (A.localPolynomial : E⟦X⟧) :=
    LinearMap.X_mul_derivative_charpolyRev A.frobeniusEnd
  have hB : X * derivative (R := E) (B.localPolynomial : E⟦X⟧) =
      -powers B * (B.localPolynomial : E⟦X⟧) :=
    LinearMap.X_mul_derivative_charpolyRev B.frobeniusEnd
  have h : X * derivative (R := E) (↑(P * B.localPolynomial) : E⟦X⟧) =
      -powers A * (↑(P * B.localPolynomial) : E⟦X⟧) := by
    rw [Polynomial.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination (P : E⟦X⟧) * hB + (B.localPolynomial : E⟦X⟧) * hP
  have hc : constantCoeff (A.localPolynomial : E⟦X⟧) =
      constantCoeff (↑(P * B.localPolynomial) : E⟦X⟧) := by
    simp only [Polynomial.coe_mul, map_mul, Polynomial.constantCoeff_coe, h₀,
      FrobeniusModule.coeff_zero_localPolynomial, one_mul]
  ext n
  simpa only [Polynomial.coeff_coe] using
    coeff_eq_of_X_mul_derivative_eq hA h hc (by simp [powers]) (m := n) (fun _ _ ↦ rfl) n le_rfl

variable {k : Type u} [Field k] [Finite k] {l : ℕ} [Fact l.Prime] [Fact (ringChar k ≠ l)]
  {U : Scheme.{u}} [U.Over (Spec (.of k))] [IsSeparated (U ↘ Spec (.of k))]
  [LocallyOfFiniteType (U ↘ Spec (.of k))] [QuasiCompact (U ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (U ↘ Spec (.of k))]
  [IsAffine U] [GeometricallyConnected (U ↘ Spec (.of k))]
  {F : WeilSheaf k l U}

private lemma trace_curve (hF : F.IsLisse) {n : ℕ} (hn : n ≠ 0) :
    ∑ᶠ y, F.traceFunction n y =
      LinearMap.trace (PadicAlgCl l) _ ((F.compactlySupportedCohomology 2).frobeniusEnd ^ n) -
      LinearMap.trace (PadicAlgCl l) _ ((F.compactlySupportedCohomology 1).frobeniusEnd ^ n) := by
  have h := WeilComplex.sum_trace_compactlySupportedCohomology_eq_sum_traceFunction
    (WeilSheaf.toComplex.obj F) hn
  change (∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl l) _
    ((F.compactlySupportedCohomology i).frobeniusEnd ^ n)) = _ at h
  simp_rw [WeilComplex.traceFunction_toComplex] at h
  rw [← h, finsum_eq_sum_of_support_subset _ (s := {1, 2})]
  · simp [sub_eq_neg_add]
  intro i hi
  by_contra h
  have := F.subsingleton_compactlySupportedCohomology_of_notMem hF h
  exact hi (by simp only [LinearMap.trace_eq_zero_of_subsingleton, smul_zero])

omit [IsAffine U] [GeometricallyConnected (U ↘ Spec (.of k))] in
/-- A polynomial L-function cannot conceal a nonzero top group. Its eigenvalues
would also occur in degree one, contradicting the gap in weights. -/
theorem subsingleton_h2_of_localPolynomial_dvd {ι : PadicAlgCl l →+* ℂ}
    (hF : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι 0)
    (hd : (F.compactlySupportedCohomology 2).localPolynomial ∣
      (F.compactlySupportedCohomology 1).localPolynomial) :
    Subsingleton (F.compactlySupportedCohomology 2).carrier := by
  let B := F.compactlySupportedCohomology 2
  let A := F.compactlySupportedCohomology 1
  by_contra! h
  have hp : B.localPolynomial.degree ≠ 0 := by
    intro he
    have hz : B.localPolynomial.natDegree = 0 := by
      rw [Polynomial.natDegree, he]
      rfl
    rw [FrobeniusModule.natDegree_localPolynomial] at hz
    exact (Module.finrank_pos (R := PadicAlgCl l) (M := B.carrier)).ne' hz
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root B.localPolynomial hp
  have hB := LinearMap.hasEigenvalue_inv_of_eval_charpolyRev_eq_zero B.frobeniusEnd hx
  have hzero : A.localPolynomial.eval x = 0 := by
    obtain ⟨Q, he⟩ := hd
    unfold A
    rw [he, Polynomial.eval_mul, show B.localPolynomial.eval x = 0 from hx, zero_mul]
  have hA := LinearMap.hasEigenvalue_inv_of_eval_charpolyRev_eq_zero A.frobeniusEnd hzero
  have h₂ := isPureOfWeightOver_compactlySupportedCohomology_two ι F hF hw _ hB
  have h₁ := (isMixedOfWeightsAtMost_toComplex_of_isPunctuallyPureOfWeight hw
    ).hasWeightsAtMostOver_compactlySupportedCohomology 1 _ hA
  rw [h₂] at h₁
  apply (not_lt.mpr h₁)
  exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast Finite.one_lt_card) (by norm_num)

end PolynomialTrace

section MaskCohomology

open PowerSeries FiniteField

variable (k : Type u) [Field k] [Finite k] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]
  [Fact (ringChar k ≠ 2)] (S T : Finset k) (hT : T ⊆ S)

local notation "F" => maskKummerOnPunctured k l S T hT

attribute [local instance] extFinite

private lemma exists_factorization_norm (ι : PadicAlgCl l →+* ℂ) (hne : T.Nonempty) :
    ∃ P : Polynomial (PadicAlgCl l), P.natDegree = S.card - 1 ∧ P.coeff 0 = 1 ∧
      ‖ι P.leadingCoeff‖ ^ 2 * (Nat.card k : ℝ) ^ (if Even T.card then 2 else 1 : ℕ) =
        (Nat.card k : ℝ) ^ T.card ∧
      ((F).compactlySupportedCohomology 1).localPolynomial =
        P * ((F).compactlySupportedCohomology 2).localPolynomial := by
  classical
  let := Fintype.ofFinite k
  obtain ⟨P, hP, h₀, hd⟩ := exists_maskPolynomial l Fact.out hT hne
  refine ⟨P, hd, h₀, ?_, localPolynomial_eq_mul _ _ P h₀ ?_⟩
  · rw [Polynomial.leadingCoeff, hd, hP, Nat.card_eq_fintype_card]
    exact norm_leading_mask ι Fact.out hT hne
  rw [derivative_coeffSum _ maskWeight_mul P hP]
  congr 1
  ext n
  simp only [powers, map_sub, coeff_mk]
  split
  · simp
  next hn =>
    rw [← trace_maskWeight l hT hn]
    exact trace_curve (isLisse_maskKummerOnPunctured k l S T hT) hn

/-- The L-function of a nonempty quadratic mask is a polynomial of degree
`|S| - 1`. Before weight separation the trace formula gives this factorization. -/
theorem exists_mask_factorization (hne : T.Nonempty) :
    ∃ P : Polynomial (PadicAlgCl l), P.natDegree = S.card - 1 ∧ P.coeff 0 = 1 ∧
      ((F).compactlySupportedCohomology 1).localPolynomial =
        P * ((F).compactlySupportedCohomology 2).localPolynomial := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex l
  obtain ⟨P, hd, h₀, -, he⟩ := exists_factorization_norm k l S T hT ι hne
  exact ⟨P, hd, h₀, he⟩

/-- There are no top cohomology classes for a nonempty mask. -/
theorem subsingleton_h2_maskKummer (hne : T.Nonempty) :
    Subsingleton ((F).compactlySupportedCohomology 2).carrier := by
  obtain ⟨P, -, -, he⟩ := exists_mask_factorization k l S T hT hne
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex l
  apply subsingleton_h2_of_localPolynomial_dvd
    (isLisse_maskKummerOnPunctured k l S T hT)
    (isPunctuallyPureOfWeight_maskKummerOnPunctured k l S T hT ι)
  rw [he]
  exact dvd_mul_left _ _

/-- The determinant detects the parity correction at infinity. -/
theorem norm_leadingCoeff_h1_maskKummer (ι : PadicAlgCl l →+* ℂ) (hne : T.Nonempty) :
    ‖ι ((F).compactlySupportedCohomology 1).localPolynomial.leadingCoeff‖ ^ 2 *
      (Nat.card k : ℝ) ^ (if Even T.card then 2 else 1 : ℕ) = (Nat.card k : ℝ) ^ T.card := by
  obtain ⟨P, -, -, hh, he⟩ := exists_factorization_norm k l S T hT ι hne
  have := subsingleton_h2_maskKummer k l S T hT hne
  have hz : ((F).compactlySupportedCohomology 2).localPolynomial = 1 := by
    have hd : ((F).compactlySupportedCohomology 2).localPolynomial.natDegree = 0 := by
      rw [FrobeniusModule.natDegree_localPolynomial, Module.finrank_zero_of_subsingleton]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, FrobeniusModule.coeff_zero_localPolynomial,
      Polynomial.C_1]
  rw [he, hz, mul_one]
  exact hh

theorem subsingleton_geometricCoinvariants_maskKummer (hne : T.Nonempty) :
    Subsingleton ((F).geometricCoinvariants
      (isLisse_maskKummerOnPunctured k l S T hT)).carrier := by
  obtain ⟨e⟩ := (F).nonempty_equiv_compactlySupportedCohomology_two
    (isLisse_maskKummerOnPunctured k l S T hT)
  have := subsingleton_h2_maskKummer k l S T hT hne
  exact e.toLinearEquiv.symm.injective.subsingleton

/-- The dimension is independent of which nonempty subset of the punctures
occurs in the mask. Extra punctures each contribute one. -/
theorem finrank_h1_maskKummer (hne : T.Nonempty) :
    Module.finrank (PadicAlgCl l) ((F).compactlySupportedCohomology 1).carrier =
      S.card - 1 := by
  obtain ⟨P, hd, h₀, he⟩ := exists_mask_factorization k l S T hT hne
  have hp : P ≠ 0 := fun h ↦ by simp [h] at h₀
  have hb : ((F).compactlySupportedCohomology 2).localPolynomial ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mp (FrobeniusModule.leadingCoeff_localPolynomial_ne_zero _)
  have := subsingleton_h2_maskKummer k l S T hT hne
  rw [← FrobeniusModule.natDegree_localPolynomial, he, Polynomial.natDegree_mul hp hb,
    hd, FrobeniusModule.natDegree_localPolynomial, Module.finrank_zero_of_subsingleton, add_zero]

/-- Tame Euler–Poincaré for quadratic masks on the punctured line. -/
theorem eulerChar_maskKummer (hne : T.Nonempty) : eulerChar F = 1 - (S.card : ℤ) := by
  have := subsingleton_h2_maskKummer k l S T hT hne
  rw [eulerChar, compactlySupportedEulerChar_curve (isLisse_maskKummerOnPunctured k l S T hT),
    Module.finrank_zero_of_subsingleton, finrank_h1_maskKummer k l S T hT hne]
  have := (hne.mono hT).card_pos
  omega

end MaskCohomology

/-- An unconditional quadratic character sum bound for every nonempty mask,
including when all rational points have been removed. -/
theorem norm_sum_mask_le {k : Type u} [Field k] [Fintype k] [DecidableEq k]
    {S T : Finset k} (hk : ringChar k ≠ 2) (hT : T ⊆ S) (hne : T.Nonempty) :
    ‖∑ x ∈ Finset.univ.filter (· ∉ S), (mask T x : ℂ)‖ ≤
      ((S.card - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card k : ℝ) := by
  have : Fact (ringChar k ≠ 2) := ⟨hk⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have h := norm_sum_puncturedAffineLine_le_finrank_h1 (isLisse_maskKummerOnPunctured k 2 S T hT)
    (subsingleton_geometricCoinvariants_maskKummer k 2 S T hT hne)
    (isPunctuallyPureOfWeight_maskKummerOnPunctured k 2 S T hT ι)
  rw [finrank_h1_maskKummer k 2 S T hT hne, Nat.card_eq_fintype_card, zero_add,
    ← Real.sqrt_eq_rpow] at h
  refine le_trans (le_of_eq (congrArg norm (Finset.sum_congr rfl ?_))) h
  intro x hx
  rw [dite_eq_left (Finset.mem_filter.mp hx).2, map_traceFunction_maskKummerOnPunctured]

section Restriction

attribute [local instance 1100] CategoryTheory.instOverClass

variable {k : Type u} [Field k] [Finite k] {l : ℕ} [Fact l.Prime] [Fact (ringChar k ≠ l)]
  {X U : Scheme.{u}} [X.Over (Spec (.of k))] [U.Over (Spec (.of k))]

/-- On a smooth geometrically connected curve the geometric rank of a lisse
extension at any rational point can be read on any nonempty restriction. -/
theorem pointRank_eq_stalk [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (i : Spec (.of k) ⟶ X) [i.IsOver (Spec (.of k))]
    (j : U ⟶ X) [j.IsOver (Spec (.of k))]
    {G : WeilSheaf k l X} (hG : G.IsLisse) (x : U.finitePoints) :
    Module.finrank (PadicAlgCl l) ((upperStar i).obj G).globalSections.carrier =
      Module.finrank (PadicAlgCl l) (((upperStar j).obj G).stalk x).carrier := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have := GeometricallyIrreducible.of_smooth_of_geometricallyConnected (X ↘ Spec (.of k))
  have := (X ↘ Spec (.of k)).irreducibleSpace_geometricFiber
  have : IsIso (Spec (.of k) ↘ Spec (.of k)) := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso (Spec (.of k) ↘ Spec (.of k)).geometricFiberToAlgebraicClosure :=
    pullback_snd_iso_of_left_iso _ _
  let s := inv (Spec (.of k) ↘ Spec (.of k)).geometricFiberToAlgebraicClosure
  let t := (U ↘ Spec (.of k)).geometricFiberPointOfFinitePoint x
  refine (WeilCoefficients.linearEquivOfIso
    (asIso (((upperStar i).obj G).globalSectionsToStalkObj s))).finrank_eq.trans ?_
  refine (ProEtale.finrank_geometricStalkFunctor_upperStar
    (Scheme.Hom.geometricFiberMap i (comp_over i _)) G.obj.carrier s).trans ?_
  refine Eq.trans ?_ (ProEtale.finrank_geometricStalkFunctor_upperStar
    (Scheme.Hom.geometricFiberMap j (comp_over j _)) G.obj.carrier t).symm
  exact ProEtale.IsAdicLisseSheaf.finrank_geometricStalkFunctor_eq hG _ _

variable [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (U ↘ Spec (.of k))]
  [LocallyOfFiniteType (U ↘ Spec (.of k))] [QuasiCompact (U ↘ Spec (.of k))]

/-- On a connected smooth curve any stalk of a lisse sheaf gives the correction
for deleting a rational point. -/
theorem eulerChar_open_puncture_sub_stalk [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (.of k))]
    (i : Spec (.of k) ⟶ X) [i.IsOver (Spec (.of k))]
    (hij : Set.range i = (Set.range j)ᶜ) {G : WeilSheaf k l X} (hG : G.IsLisse)
    (x : X.finitePoints) :
    eulerChar ((upperStar j).obj G) =
      eulerChar G - Module.finrank (PadicAlgCl l) (G.stalk x).carrier := by
  obtain ⟨e⟩ := nonempty_equiv_stalk_of_iso ((upperStarIdIso X).app G) x
  rw [eulerChar_open_puncture_sub_sections j i hij, pointRank_eq_stalk i (𝟙 X) hG x,
    e.toLinearEquiv.finrank_eq]
  rfl

variable {R S T : Finset k}

omit [Finite k] in
/-- The inclusion associated to enlarging the finite set of punctures. -/
def punctureInclusion (h : R ⊆ S) : puncturedAffineLine k S ⟶ puncturedAffineLine k R :=
  (affineLine k).homOfLE (puncturedAffineLineOpen_antitone k S R h)

omit [Finite k] in
theorem punctureInclusion_comp (h : R ⊆ S) :
    punctureInclusion h ≫ puncturedAffineLineIncl k R = puncturedAffineLineIncl k S :=
  (affineLine k).homOfLE_ι _

instance (h : R ⊆ S) : (punctureInclusion h).IsOver (Spec (.of k)) := by
  constructor
  change _ ≫ puncturedAffineLineIncl k R ≫ affineLine k ↘ Spec (.of k) = _
  rw [← Category.assoc, punctureInclusion_comp, comp_over]

instance (h : R ⊆ S) : IsOpenImmersion (punctureInclusion h) := by
  have : IsOpenImmersion (punctureInclusion h ≫ puncturedAffineLineIncl k R) := by
    rw [punctureInclusion_comp]
    infer_instance
  exact IsOpenImmersion.of_comp _ (puncturedAffineLineIncl k R)

private lemma eulerChar_restrict_aux (h : R ⊆ S)
    {G : WeilSheaf k l (puncturedAffineLine k R)} (hG : G.IsLisse)
    (x : (puncturedAffineLine k S).finitePoints) :
    eulerChar ((upperStar (punctureInclusion h)).obj G) =
      eulerChar G - ((S.card : ℤ) - R.card) *
        Module.finrank (PadicAlgCl l)
          (((upperStar (punctureInclusion h)).obj G).stalk x).carrier := by
  classical
  let r := Module.finrank (PadicAlgCl l)
    (((upperStar (punctureInclusion h)).obj G).stalk x).carrier
  suffices he : ∀ (A : Finset k) (hA : R ⊆ A),
      eulerChar ((upperStar (punctureInclusion hA)).obj G) =
        eulerChar G - ((A.card : ℤ) - R.card) * r from he S h
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro hA
    by_cases hEq : R = A
    · subst A
      have hj : punctureInclusion hA = 𝟙 _ := by
        apply (cancel_mono (puncturedAffineLineIncl k R)).mp
        rw [punctureInclusion_comp, Category.id_comp]
      have : IsIso (punctureInclusion hA) := by rw [hj]; infer_instance
      rw [sub_self, zero_mul, sub_zero]
      exact compactlySupportedEulerChar_upperStar_of_isIso _ _
    obtain ⟨a, ha, har⟩ := (Finset.ssubset_iff_of_subset hA).mp
      (lt_of_le_of_ne hA hEq)
    have hB : R ⊆ A.erase a := fun b hb ↦
      Finset.mem_erase.mpr ⟨fun e ↦ har (e ▸ hb), hA hb⟩
    have hrec := ih (A.erase a) (Finset.erase_ssubset ha) hB
    generalize hD : A.erase a = D at hB hrec
    have ha' : a ∉ D := hD ▸ Finset.notMem_erase _ _
    have hi : A = insert a D := by rw [← hD, Finset.insert_erase ha]
    clear ih hD
    subst A
    obtain ⟨j, i, hj, -, _, _, _, _, hij⟩ := exists_puncturedAffineLine_insert k ha'
    have hc : j ≫ punctureInclusion hB = punctureInclusion hA := by
      apply (cancel_mono (puncturedAffineLineIncl k R)).mp
      rw [Category.assoc, punctureInclusion_comp, hj, punctureInclusion_comp]
    obtain ⟨ej⟩ := nonempty_iso_upperStar_obj_upperStar_obj j _ _ hc G
    obtain ⟨ei⟩ := nonempty_iso_upperStar_obj_upperStar_obj i (punctureInclusion hB)
      (i ≫ punctureInclusion hB) rfl G
    have hr : Module.finrank (PadicAlgCl l)
        ((upperStar i).obj ((upperStar (punctureInclusion hB)).obj G)).globalSections.carrier = r :=
      (globalSectionsEquivOfIso ei).toLinearEquiv.finrank_eq.trans
        (pointRank_eq_stalk _ (punctureInclusion h) hG x)
    rw [← eulerChar_of_iso ej, eulerChar_open_puncture_sub_sections j i hij, hrec, hr,
      Finset.card_insert_of_notMem ha', Nat.cast_add, Nat.cast_one]
    ring

/-- If a sheaf on `U_S` extends lisse across `T`, deleting the points of `T`
subtracts `|T|` times its rank. No rational point on `U_S` is required. -/
theorem eulerChar_of_lisse_extension [DecidableEq k] (hT : T ⊆ S)
    {G : WeilSheaf k l (puncturedAffineLine k (S \ T))} (hG : G.IsLisse)
    {F : WeilSheaf k l (puncturedAffineLine k S)}
    (e : F ≅ (upperStar (punctureInclusion (Finset.sdiff_subset (s := S) (t := T)))).obj G)
    (x : (puncturedAffineLine k S).finitePoints) :
    eulerChar F = eulerChar G -
      (T.card : ℤ) * Module.finrank (PadicAlgCl l) (F.stalk x).carrier := by
  obtain ⟨ex⟩ := nonempty_equiv_stalk_of_iso e x
  rw [eulerChar_of_iso e, eulerChar_restrict_aux _ hG x, ex.toLinearEquiv.finrank_eq,
    Finset.card_sdiff_of_subset hT, Nat.cast_sub (Finset.card_le_card hT), sub_sub_cancel]

end Restriction

section BaseChange

variable {k : Type u} [Field k] [Finite k] {l : ℕ} [Fact l.Prime] [Fact (ringChar k ≠ l)]
  {U X V Y : Scheme.{u}} [U.Over (Spec (.of k))] [X.Over (Spec (.of k))]
  [V.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (U ↘ Spec (.of k))]
  [LocallyOfFiniteType (U ↘ Spec (.of k))] [QuasiCompact (U ↘ Spec (.of k))]

/-- Proper base change for the ordinary finite pushforward of a Weil sheaf. -/
theorem nonempty_iso_finiteBaseChange (f : Y ⟶ X) (g : U ⟶ X) (π : V ⟶ U) (a : V ⟶ Y)
    [f.IsOver (Spec (.of k))] [g.IsOver (Spec (.of k))]
    [π.IsOver (Spec (.of k))] [a.IsOver (Spec (.of k))]
    [IsFinite f] [IsFinite π] (sq : IsPullback a π f g) (G : WeilSheaf k l Y) :
    Nonempty ((upperStar g).obj ((lowerStar f).obj G) ≅
      (lowerStar π).obj ((upperStar a).obj G)) := by
  obtain ⟨bc⟩ := WeilComplex.nonempty_iso_derivedLowerShriek_upperStar
    (k₀ := k) (l := l) f g π a sq
  let e := (WeilComplex.upperStarToComplexIso g ((lowerStar f).obj G)).symm ≪≫
    (WeilComplex.upperStar g).mapIso (finitePushforwardIso f G).symm ≪≫
    bc.app (toComplex.obj G) ≪≫
    (WeilComplex.derivedLowerShriek k l π).mapIso (WeilComplex.upperStarToComplexIso a G) ≪≫
    finitePushforwardIso π ((upperStar a).obj G)
  exact ⟨(WeilComplex.homologySheafSingleComplexIso 0 _).symm ≪≫
    (WeilComplex.homologySheaf 0).mapIso e ≪≫ WeilComplex.homologySheafSingleComplexIso 0 _⟩

variable [Fact (ringChar k ≠ 2)]

/-- For the squaring cover pulled back along any unit, the permutation sheaf
splits into the constant line and the quadratic Kummer line. -/
theorem nonempty_iso_quadraticCover_pushforward (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]
    (g : U ⟶ gmScheme k) [g.IsOver (Spec (.of k))]
    (π : V ⟶ U) [π.IsOver (Spec (.of k))] [IsFinite π]
    (a : V ⟶ gmScheme k) [a.IsOver (Spec (.of k))] (sq : IsPullback a π (gmSq k) g) :
    Nonempty ((lowerStar π).obj (adicConstant k l V) ≅
      adicConstant k l U ⊞ quadraticKummerPullback l g) := by
  obtain ⟨bc⟩ := nonempty_iso_finiteBaseChange _ _ _ _ sq (adicConstant k l (gmScheme k))
  have := preservesBinaryBiproducts_of_preservesBinaryProducts
    (upperStar (k₀ := k) (l := l) g)
  obtain ⟨e⟩ := nonempty_iso_squarePushforward k l
  exact ⟨(lowerStar π).mapIso (upperStarAdicConstantIso a).symm ≪≫ bc.symm ≪≫
    (upperStar g).mapIso e ≪≫ (upperStar g).mapBiprod _ _ ≪≫
    biprod.mapIso (upperStarAdicConstantIso g) (Iso.refl _)⟩

end BaseChange

section Cover

variable {k : Type u} [Field k] {S T : Finset k}

/-- The affine quadratic cover, formed by base change along the product of the
linear factors indexed by `T`. -/
def maskCover (hT : T ⊆ S) : Scheme.{u} := pullback (gmSq k) (maskToGm k S T hT)

/-- Projection to the punctured line. -/
def maskProjection (hT : T ⊆ S) : maskCover hT ⟶ puncturedAffineLine k S :=
  pullback.snd (gmSq k) (maskToGm k S T hT)

/-- The invertible square-root coordinate on the cover. -/
def maskRoot (hT : T ⊆ S) : maskCover hT ⟶ gmScheme k :=
  pullback.fst (gmSq k) (maskToGm k S T hT)

variable (hT : T ⊆ S)

theorem maskCover_isPullback :
    IsPullback (maskRoot hT) (maskProjection hT) (gmSq k) (maskToGm k S T hT) :=
  IsPullback.of_hasPullback _ _

instance : (maskCover hT).Over (Spec (.of k)) :=
  ⟨maskProjection hT ≫ puncturedAffineLine k S ↘ Spec (.of k)⟩

instance : (maskProjection hT).IsOver (Spec (.of k)) := ⟨rfl⟩

instance : (maskRoot hT).IsOver (Spec (.of k)) := by
  constructor
  rw [← comp_over (gmSq k) (Spec (.of k)), ← Category.assoc, (maskCover_isPullback hT).w,
    Category.assoc, comp_over, comp_over]

instance : IsFinite (maskProjection hT) :=
  MorphismProperty.of_isPullback (maskCover_isPullback hT) (isFinite_gmSq k)

instance : IsSeparated (maskCover hT ↘ Spec (.of k)) :=
  inferInstanceAs (IsSeparated (maskProjection hT ≫ puncturedAffineLine k S ↘ Spec (.of k)))

instance : LocallyOfFiniteType (maskCover hT ↘ Spec (.of k)) :=
  inferInstanceAs (LocallyOfFiniteType
    (maskProjection hT ≫ puncturedAffineLine k S ↘ Spec (.of k)))

instance : QuasiCompact (maskCover hT ↘ Spec (.of k)) :=
  inferInstanceAs (QuasiCompact (maskProjection hT ≫ puncturedAffineLine k S ↘ Spec (.of k)))

variable [Fact (ringChar k ≠ 2)]

instance : Etale (maskProjection hT) :=
  MorphismProperty.of_isPullback (maskCover_isPullback hT) (etale_gmSq k)

instance : SmoothOfRelativeDimension 1 (maskCover hT ↘ Spec (.of k)) := by
  exact smoothOfRelativeDimension_comp 0 1 (maskProjection hT)
    (puncturedAffineLine k S ↘ Spec (.of k))

private lemma card_unit_squareRoots {K : Type u} [Field K] [IsAlgClosed K]
    (hK : ringChar K ≠ 2) (z : Kˣ) :
    Nat.card {u : Kˣ // u ^ 2 = z} = 2 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq z.val (show 0 < 2 by decide)
  have hr' : r ≠ 0 := by
    intro h
    exact z.ne_zero (by rw [← hr, h, zero_pow (by decide)])
  let u := Units.mk0 r hr'
  have hu : u ^ 2 = z := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hr)
  let a : {u : Kˣ // u ^ 2 = z} := ⟨u, hu⟩
  let b : {u : Kˣ // u ^ 2 = z} := ⟨-u, (neg_sq u).trans hu⟩
  refine Nat.card_eq_two_iff.mpr ⟨a, b, ?_, Set.eq_univ_of_forall fun x ↦ ?_⟩
  · intro h
    have he : r = -r := congrArg (fun v ↦ v.val.val) h
    apply mul_ne_zero (Ring.two_ne_zero hK) hr'
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp he
  · have he : x.val.val ^ 2 = r ^ 2 := by
      rw [← Units.val_pow_eq_pow_val, x.property, hr]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hx | hx
    · exact Or.inl (Subtype.ext (Units.ext hx))
    · exact Or.inr (Subtype.ext (Units.ext hx))

/-- Fibre coordinates in the multiplicative group. -/
def maskFiberUnits {K : Type u} [Field K] [Algebra k K]
    (x : (puncturedAffineLine k S ↘ Spec (.of k)).fieldPoints K) :
    (maskProjection hT).GeometricFiber x.val ≃
      {u : Kˣ // u ^ 2 = gmPointsEquiv k K ((maskToGm k S T hT).mapFieldPoints K x)} := by
  let g := maskToGm k S T hT
  let z := g.mapFieldPoints K x
  let sq := maskCover_isPullback hT
  let t (y : (maskProjection hT).GeometricFiber x.val) :
      (gmScheme k ↘ Spec (.of k)).fieldPoints K :=
    ⟨y.val ≫ maskRoot hT, by
      rw [Category.assoc, comp_over, ← comp_over (maskProjection hT) (Spec (.of k)),
        ← Category.assoc, y.property, x.property]⟩
  let e : (maskProjection hT).GeometricFiber x.val ≃
      {y // (gmSq k).mapFieldPoints K y = z} :=
    { toFun y := ⟨t y, Subtype.ext (show (y.val ≫ maskRoot hT) ≫ gmSq k = x.val ≫ g by
        rw [Category.assoc, sq.w, ← Category.assoc, y.property])⟩
      invFun y :=
        ⟨sq.lift y.val.val x.val (congrArg Subtype.val y.property), sq.lift_snd _ _ _⟩
      left_inv y := Subtype.ext (sq.hom_ext (sq.lift_fst _ _ _)
        ((sq.lift_snd _ _ _).trans y.property.symm))
      right_inv y := Subtype.ext (Subtype.ext (sq.lift_fst _ _ _)) }
  let e' : {y // (gmSq k).mapFieldPoints K y = z} ≃
      {u : Kˣ // u ^ 2 = gmPointsEquiv k K z} :=
    (gmPointsEquiv k K).subtypeEquiv fun y ↦ by
      rw [← gmPointsEquiv_sq, EmbeddingLike.apply_eq_iff_eq]
  exact e.trans e'

/-- The scheme fibre over a field-valued point is given by the mask equation. -/
def maskProjectionFiberEquiv {K : Type u} [Field K] [Algebra k K]
    (x : (puncturedAffineLine k S ↘ Spec (.of k)).fieldPoints K) :
    (maskProjection hT).GeometricFiber x.val ≃
      {u : Kˣ // u.val ^ 2 = Polynomial.aeval
        (puncturedAffineLinePointsEquiv k S K x).val (maskPoly T)} := by
  refine (maskFiberUnits hT x).trans ((Equiv.refl Kˣ).subtypeEquiv fun u ↦ ?_)
  have he : (gmPointsEquiv k K ((maskToGm k S T hT).mapFieldPoints K x)).val =
      Polynomial.aeval (puncturedAffineLinePointsEquiv k S K x).val (maskPoly T) :=
    gmOfUnitPoly_value _ _ (isUnit_polySection _ _ (le_polyOpen_mask k S T hT)) x
  rw [← he]
  change u ^ 2 = _ ↔ u.val ^ 2 = _
  rw [← Units.val_pow_eq_pow_val]
  exact ⟨congrArg Units.val, Units.ext⟩

/-- Each geometric fibre consists of precisely two points. -/
theorem card_maskProjection_geometricFiber {K : Type u} [Field K] [Algebra k K]
    [IsAlgClosed K] (x : (puncturedAffineLine k S ↘ Spec (.of k)).fieldPoints K) :
    Nat.card ((maskProjection hT).GeometricFiber x.val) = 2 := by
  rw [Nat.card_congr (maskFiberUnits hT x), card_unit_squareRoots]
  rw [← Algebra.ringChar_eq k K]
  exact Fact.out

variable [Finite k] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]

theorem nonempty_iso_maskCover_pushforward :
    Nonempty ((lowerStar (maskProjection hT)).obj (adicConstant k l (maskCover hT)) ≅
      adicConstant k l (puncturedAffineLine k S) ⊞ maskKummerOnPunctured k l S T hT) :=
  nonempty_iso_quadraticCover_pushforward l _ _ _ (maskCover_isPullback hT)

/-- Euler characteristic multiplicativity for every nonempty split quadratic mask. -/
theorem eulerChar_maskCover (hne : T.Nonempty) :
    eulerChar (adicConstant k l (maskCover hT)) = 2 * (1 - (S.card : ℤ)) := by
  obtain ⟨e⟩ := nonempty_iso_maskCover_pushforward hT l
  rw [← eulerChar_finiteEtalePushforward (maskProjection hT), eulerChar_of_iso e,
    eulerChar_biproduct, eulerChar_maskKummer k l S T hT hne, two_mul]
  exact congrArg (· + (1 - (S.card : ℤ)))
    (compactlySupportedEulerChar_adicConstant_puncturedAffineLine k l S)

end Cover

section Infinity

open Polynomial

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (T : Finset k)

/-- The second affine chart of the monic double cover has equation
`z² = maskInfinityPoly T (u)`, with `u = 1/x` and `z = y u^⌈|T|/2⌉`. -/
def maskInfinityPoly : k[X] :=
  X ^ (T.card % 2) * ∏ t ∈ T, (1 - C t * X)

/-- The coordinate change identifies the two equations on their overlap. -/
theorem maskInfinity_equation_iff {x : K} (hx : x ≠ 0) (y : K) :
    (x⁻¹ ^ ((T.card + 1) / 2) * y) ^ 2 = aeval x⁻¹ (maskInfinityPoly T) ↔
      y ^ 2 = aeval x (maskPoly T) := by
  have h (t : k) : 1 - algebraMap k K t * x⁻¹ = x⁻¹ * (x - algebraMap k K t) := by
    rw [mul_sub, inv_mul_cancel₀ hx, mul_comm (algebraMap k K t)]
  simp only [maskInfinityPoly, maskPoly, map_mul, map_pow, aeval_X, map_prod, map_sub,
    map_one, aeval_C, h, Finset.prod_mul_distrib, Finset.prod_const]
  rw [← mul_assoc, ← pow_add, mul_pow, ← pow_mul,
    show (T.card + 1) / 2 * 2 = T.card % 2 + T.card by omega]
  exact mul_right_inj' (pow_ne_zero _ (inv_ne_zero hx))

private lemma eval_infinity_zero :
    aeval (0 : K) (maskInfinityPoly T) = if Even T.card then 1 else 0 := by
  by_cases h : T.card % 2 = 0 <;> simp [maskInfinityPoly, Nat.even_iff, h]

/-- In odd characteristic the points over infinity are nonsingular. At least
one partial derivative of `z² - maskInfinityPoly T (u)` is nonzero there. -/
theorem maskInfinity_nonsingular (hk : ringChar k ≠ 2) {z : K}
    (hz : z ^ 2 = aeval (0 : K) (maskInfinityPoly T)) :
    2 * z ≠ 0 ∨ aeval (0 : K) (derivative (maskInfinityPoly T)) ≠ 0 := by
  by_cases he : Even T.card
  · left
    rw [eval_infinity_zero, ite_eq_left he] at hz
    have hK : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq k K]; exact hk
    exact mul_ne_zero (Ring.two_ne_zero hK) (by rintro rfl; simp at hz)
  · right
    have ho := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
    simp [maskInfinityPoly, ho, derivative_mul]

/-- The monic chart has two points over infinity in even degree and one in
odd degree, already over the ground field. -/
theorem card_maskInfinity (K : Type u) [Field K] [Algebra k K] (hk : ringChar k ≠ 2) :
    Nat.card {z : K // z ^ 2 = aeval (0 : K) (maskInfinityPoly T)} =
      if Even T.card then 2 else 1 := by
  rw [eval_infinity_zero]
  split
  · let a : {z : K // z ^ 2 = 1} := ⟨1, one_pow _⟩
    let b : {z : K // z ^ 2 = 1} := ⟨-1, by simp⟩
    refine Nat.card_eq_two_iff.mpr ⟨a, b, ?_, Set.eq_univ_of_forall fun z ↦ ?_⟩
    · have hK : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq k K]; exact hk
      intro e
      have h : (1 : K) = -1 := congrArg Subtype.val e
      exact Ring.two_ne_zero hK (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp h)
    · rcases sq_eq_one_iff.mp z.property with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  · let z : {z : K // z ^ 2 = 0} := ⟨0, by simp⟩
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y ↦ Subtype.ext ?_⟩, ⟨z⟩⟩
    exact (sq_eq_zero_iff.mp x.property).trans (sq_eq_zero_iff.mp y.property).symm

/-- Each root of the mask is simple, also after extending the ground field. -/
theorem maskPoly_simple_root {t : k} (ht : t ∈ T) :
    aeval (algebraMap k K t) (maskPoly T) = 0 ∧
      aeval (algebraMap k K t) (derivative (maskPoly T)) ≠ 0 := by
  classical
  rw [maskPoly, ← Finset.mul_prod_erase T _ ht, derivative_mul]
  simp only [derivative_X, derivative_C, sub_zero, one_mul, map_add, map_mul,
    map_sub, aeval_X, aeval_C, sub_self, zero_mul, add_zero, true_and, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun s hs ↦ ?_
  exact sub_ne_zero.mpr (fun e ↦ (Finset.mem_erase.mp hs).1
    ((algebraMap k K).injective e.symm))

end Infinity

section Counts

attribute [local instance 1100] CategoryTheory.instOverClass

variable {k : Type u} [Field k] [Finite k] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]
  {U C Z : Scheme.{u}} [U.Over (Spec (.of k))] [C.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
  [LocallyOfFiniteType (U ↘ Spec (.of k))]
  [QuasiCompact (U ↘ Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
  [IsFinite (Z ↘ Spec (.of k))]

omit [Fact (ringChar k ≠ l)] in
private lemma count_openClosed (j : U ⟶ C) [IsOpenImmersion j] [j.IsOver (Spec (.of k))]
    (i : Z ⟶ C) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hij : Set.range i = (Set.range j)ᶜ) (m : ℕ) :
    ((C ↘ Spec (.of k)).pointCount m : PadicAlgCl l) =
      (U ↘ Spec (.of k)).pointCount m + ((Z ↘ Spec (.of k)).pointCount m : PadicAlgCl l) := by
  let K := FiniteField.galoisExtension k m
  have : Finite K := Module.finite_of_finite k
  have := (C ↘ Spec (.of k)).finite_fieldPoints K
  have := (U ↘ Spec (.of k)).finite_fieldPoints K
  have := (Z ↘ Spec (.of k)).finite_fieldPoints K
  have h (A : Type u) [Finite A] : (∑ᶠ _ : A, (1 : PadicAlgCl l)) = Nat.card A := by
    let := Fintype.ofFinite A
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
      Nat.card_eq_fintype_card]
  have he := Scheme.Hom.finsum_fieldPoints_eq_add_of_openClosed (k₀ := k) (K := K) j i hij
    (fun _ ↦ (1 : PadicAlgCl l))
  simp only [h] at he
  exact he

variable {S T : Finset k}

omit [Fact (ringChar k ≠ l)] in
private lemma count_punctured {m : ℕ} (hm : 1 ≤ m) :
    ((puncturedAffineLine k S ↘ Spec (.of k)).pointCount m : PadicAlgCl l) =
      (Nat.card k : PadicAlgCl l) ^ m - S.card := by
  classical
  let K := FiniteField.galoisExtension k m
  have : Finite K := Module.finite_of_finite k
  let := Fintype.ofFinite K
  let B := S.image (algebraMap k K)
  have hB : B.card = S.card := Finset.card_image_of_injective _ (algebraMap k K).injective
  have e : {x : K // ∀ s ∈ S, x ≠ algebraMap k K s} ≃ {x : K // x ∉ B} :=
    (Equiv.refl K).subtypeEquiv fun x ↦ by simp [B, ne_eq, eq_comm]
  have hq : Fintype.card K = Nat.card k ^ m := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k),
      FiniteField.finrank_galoisExtension k m (Nat.one_le_iff_ne_zero.mp hm)]
  rw [Scheme.Hom.pointCount, Nat.card_congr ((puncturedAffineLinePointsEquiv k S K).trans e),
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· ∈ B), Fintype.card_coe,
    Nat.cast_sub (Finset.card_le_univ _), hB, hq, Nat.cast_pow]

variable [Fact (ringChar k ≠ 2)]

private lemma count_cover (hT : T ⊆ S) (hne : T.Nonempty) {m : ℕ} (hm : 1 ≤ m) :
    ((maskCover hT ↘ Spec (.of k)).pointCount m : PadicAlgCl l) =
      (Nat.card k : PadicAlgCl l) ^ m - S.card -
        LinearMap.trace (PadicAlgCl l) _
        (((maskKummerOnPunctured k l S T hT).compactlySupportedCohomology 1).frobeniusEnd ^ m) := by
  classical
  let K := FiniteField.galoisExtension k m
  let U := puncturedAffineLine k S
  let V := maskCover hT
  let p := maskProjection hT
  let G := (lowerStar p).obj (adicConstant k l V)
  have : Finite K := Module.finite_of_finite k
  have := (U ↘ Spec (.of k)).finite_fieldPoints K
  let := Fintype.ofFinite ((U ↘ Spec (.of k)).fieldPoints K)
  have h : ((V ↘ Spec (.of k)).pointCount m : PadicAlgCl l) = ∑ᶠ y, G.traceFunction m y := by
    rw [pointCount_eq_finsum_trace_compactlySupportedCohomology k l V hm]
    have ht := WeilComplex.sum_trace_compactlySupportedCohomology_eq_sum_traceFunction
      (toComplex.obj G) (Nat.one_le_iff_ne_zero.mp hm)
    simp_rw [WeilComplex.traceFunction_toComplex] at ht
    rw [← ht]
    refine finsum_congr fun n ↦ ?_
    obtain ⟨e⟩ := nonempty_equiv_finitePushforward p (adicConstant k l V) n
    exact congrArg (fun z : PadicAlgCl l ↦ (n.negOnePow : ℤ) • z)
      (e.trace_frobeniusEnd_pow m)
  obtain ⟨e⟩ := nonempty_iso_maskCover_pushforward hT l
  have ht := sum_traceFunction_eq_neg_trace_h1 (isLisse_maskKummerOnPunctured k l S T hT)
    (subsingleton_geometricCoinvariants_maskKummer k l S T hT hne) (Nat.one_le_iff_ne_zero.mp hm)
  rw [h, sub_eq_add_neg _ (LinearMap.trace _ _ _), ← ht, ← count_punctured l hm,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have he (y : (U ↘ Spec (.of k)).fieldPoints K) : G.traceFunction m y =
      1 + (maskKummerOnPunctured k l S T hT).traceFunction m y := by
    refine (traceFunction_eq_of_iso e m y).trans ?_
    rw [traceFunction_biprod, traceFunction_adicConstant]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_one,
    Scheme.Hom.pointCount, Nat.card_eq_fintype_card]

end Counts

section Products

open PowerSeries

universe v

variable {E : Type} [Field E] [CharZero E]

omit [CharZero E] in
private lemma derivative_pair (A : FrobeniusModule.{u} E) (B : FrobeniusModule.{v} E) :
    X * derivative (R := E) (↑(A.localPolynomial * B.localPolynomial) : E⟦X⟧) =
      -(powers A + powers B) * (↑(A.localPolynomial * B.localPolynomial) : E⟦X⟧) := by
  have hA : X * derivative (R := E) (A.localPolynomial : E⟦X⟧) =
      -powers A * (A.localPolynomial : E⟦X⟧) :=
    LinearMap.X_mul_derivative_charpolyRev A.frobeniusEnd
  have hB : X * derivative (R := E) (B.localPolynomial : E⟦X⟧) =
      -powers B * (B.localPolynomial : E⟦X⟧) :=
    LinearMap.X_mul_derivative_charpolyRev B.frobeniusEnd
  rw [Polynomial.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination (B.localPolynomial : E⟦X⟧) * hA + (A.localPolynomial : E⟦X⟧) * hB

private lemma pair_eq (A B C : FrobeniusModule.{u} E) (D : FrobeniusModule.{0} E)
    (h : ∀ n : ℕ, n ≠ 0 → LinearMap.trace E _ (A.frobeniusEnd ^ n) +
      LinearMap.trace E _ (B.frobeniusEnd ^ n) = LinearMap.trace E _ (C.frobeniusEnd ^ n) +
        LinearMap.trace E _ (D.frobeniusEnd ^ n)) :
    A.localPolynomial * B.localPolynomial = C.localPolynomial * D.localPolynomial := by
  have he : powers A + powers B = powers C + powers D := by
    ext n
    simp only [powers, map_add, coeff_mk]
    split
    · rfl
    · exact h _ ‹_›
  have ha := derivative_pair A B
  rw [he] at ha
  have hc : constantCoeff (↑(A.localPolynomial * B.localPolynomial) : E⟦X⟧) =
      constantCoeff (↑(C.localPolynomial * D.localPolynomial) : E⟦X⟧) := by
    simp only [Polynomial.coe_mul, map_mul, Polynomial.constantCoeff_coe,
      FrobeniusModule.coeff_zero_localPolynomial]
  ext n
  simpa only [Polynomial.coeff_coe] using
    coeff_eq_of_X_mul_derivative_eq ha (derivative_pair C D) hc (by simp [powers])
      (m := n) (fun _ _ ↦ rfl) n le_rfl

private def trivialFrob (E : Type) [Field E] (d : ℕ) : FrobeniusModule.{0} E where
  carrier := Fin d → E
  frobenius := LinearEquiv.refl _ _

omit [CharZero E] in
private lemma trace_trivialFrob (d n : ℕ) :
    LinearMap.trace E _ ((trivialFrob E d).frobeniusEnd ^ n) = d := by
  rw [show (trivialFrob E d).frobeniusEnd = 1 from rfl, one_pow, LinearMap.trace_one]
  exact congrArg Nat.cast ((Module.finrank_pi E).trans (Fintype.card_fin d))

omit [CharZero E] in
private lemma norm_trivialFrob (ι : E →+* ℂ) (d : ℕ) :
    ‖ι (trivialFrob E d).localPolynomial.leadingCoeff‖ = 1 := by
  rw [FrobeniusModule.leadingCoeff_localPolynomial,
    show (trivialFrob E d).frobeniusEnd = 1 from rfl, map_one, mul_one, map_pow, map_neg,
    map_one, norm_pow, norm_neg, norm_one, one_pow]

omit [CharZero E] in
private lemma norm_pure [IsAlgClosed E] {ι : E →+* ℂ} {q : ℕ} {w : ℝ}
    {H : FrobeniusModule.{u} E} (hp : H.IsPureOfWeight ι q w) :
    ‖ι H.localPolynomial.leadingCoeff‖ = ((q : ℝ) ^ (w / 2)) ^ Module.finrank E H.carrier := by
  rw [FrobeniusModule.leadingCoeff_localPolynomial, map_mul, map_pow, map_neg, map_one,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  have h (s : Multiset E) (hs : ∀ a ∈ s, ‖ι a‖ = (q : ℝ) ^ (w / 2)) :
      ‖ι s.prod‖ = ((q : ℝ) ^ (w / 2)) ^ s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.prod_cons, map_mul, norm_mul, hs a (by simp),
        ih (fun b hb ↦ hs b (by simp [hb])), Multiset.card_cons, pow_succ']
  rw [h, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  exact fun a ha ↦ hp a ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2
    (Polynomial.isRoot_of_mem_roots ha))

end Products

section Compactification

variable {k : Type u} [Field k] [Finite k] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]
  [Fact (ringChar k ≠ 2)] {S T : Finset k} {hT : T ⊆ S}
  {C Z : Scheme.{u}} [C.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))] [IsFinite (Z ↘ Spec (.of k))]
  [Etale (Z ↘ Spec (.of k))]
  (j : maskCover hT ⟶ C) [IsOpenImmersion j] [j.IsOver (Spec (.of k))]
  (i : Z ⟶ C) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
  (hij : Set.range i = (Set.range j)ᶜ)

include hij in
private lemma mask_compactification_factors (hne : T.Nonempty) :
    ((adicConstant k l C).cohomology 1).localPolynomial *
      ((adicConstant k l Z).cohomology 0).localPolynomial =
    ((maskKummerOnPunctured k l S T hT).compactlySupportedCohomology 1).localPolynomial *
      (trivialFrob (PadicAlgCl l) (S.card + 1)).localPolynomial := by
  apply pair_eq
  intro m hm
  have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have h := count_openClosed (k := k) l j i hij m
  rw [Scheme.pointCount_eq_one_sub_trace_add_of_curve hm', count_cover l hT hne hm',
    pointCount_eq_sum_trace_cohomology k l Z 0 hm'] at h
  simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, pow_zero, one_mul] at h
  rw [trace_trivialFrob, Nat.cast_add, Nat.cast_one]
  linear_combination -h

include hij l in
/-- For a smooth proper geometrically connected compactification with finite étale
boundary, the genus and the number of geometric boundary points are determined by
the mask. The proof separates the two pure factors by their determinant norms. -/
theorem genus_and_boundary_maskCover (hne : T.Nonempty) :
    (C ↘ Spec (.of k)).genus = (T.card - 1) / 2 ∧
    Nat.card (Z ↘ Spec (.of k)).geometricFiber =
      T.card + (if Even T.card then 2 else 1 : ℕ) + 2 * (S.card - T.card) := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex l
  have he := mask_compactification_factors l j i hij hne
  have hc := isPureOfWeightOver_cohomology_adicConstant k l C 1 ι 1
  have hz := isPureOfWeightOver_cohomology_adicConstant k l Z 0 ι 0
  rw [Int.cast_one] at hc
  rw [Int.cast_zero] at hz
  have h := congrArg (fun p : Polynomial (PadicAlgCl l) ↦ ‖ι p.leadingCoeff‖) he
  simp only [Polynomial.leadingCoeff_mul, map_mul, norm_mul, norm_pure hc, norm_pure hz,
    norm_trivialFrob, zero_div, Real.rpow_zero, one_pow, mul_one, finrank_h1_constant_properCurve,
    ← Real.sqrt_eq_rpow, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have m := norm_leadingCoeff_h1_maskKummer k l S T hT ι hne
  rw [← h, ← pow_mul, ← pow_add] at m
  have hdeg := (pow_right_strictMono₀ (show (1 : ℝ) < Nat.card k by
    exact_mod_cast Finite.one_lt_card)).injective m
  have heuler := eulerChar_constant_puncturedCurve k l C j i hij
  rw [eulerChar_maskCover hT l hne] at heuler
  have := Finset.card_le_card hT
  split at hdeg
  · rw [ite_eq_left ‹_›]
    omega
  · rw [ite_eq_right ‹_›]
    omega

end Compactification

section Connected

variable {k : Type u} [Field k] [Finite k] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]

private lemma connected_of_finrank_sections (Z : Scheme.{u})
    (h : Module.finrank (PadicAlgCl l) ((WeilCoefficients.toModuleCat l).obj
      ((Sheaf.Γ (Scheme.ProEt.topology Z) (WeilCoefficients.{u} l)).obj
        (ProEtale.adicConstantSheaf l Z))) = 1) : ConnectedSpace Z := by
  classical
  let e : (WeilCoefficients.toModuleCat l).obj
      (ModuleCat.of _ (ULift.{u + 1} (PadicAlgCl.locallyFiniteFunctions l Z))) ≃ₗ[PadicAlgCl l]
      PadicAlgCl.locallyFiniteFunctions l Z :=
    { toFun x := x.down
      invFun x := ULift.up x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  have hd := ((WeilCoefficients.linearEquivOfIso ((Sheaf.ΓNatIsoSheafSections _ _
    (Scheme.ProEt.isTerminalMkId Z)).app (ProEtale.adicConstantSheaf l Z))).trans e).finrank_eq
  rw [hd] at h
  have hn : Nonempty Z := by
    by_contra! he
    have : Subsingleton (PadicAlgCl.locallyFiniteFunctions l Z) :=
      ⟨fun f g ↦ Subtype.ext (ContinuousMap.ext fun z ↦ isEmptyElim z)⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    exact zero_ne_one h
  suffices PreconnectedSpace Z from ⟨hn⟩
  apply preconnectedSpace_iff_clopen.mpr
  intro s hs
  by_cases he : s = ∅
  · exact Or.inl he
  obtain ⟨a, ha⟩ := Set.ne_empty_iff_nonempty.mp he
  let f : PadicAlgCl.locallyFiniteFunctions l Z :=
    ⟨⟨s.indicator (fun _ ↦ 1), hs.continuous_indicator continuous_const⟩,
      PadicAlgCl.mem_locallyFiniteFunctions_of_finiteDimensional
        (FiniteDimensional.span_of_finite _ (by
          apply Set.Finite.subset ((Set.finite_singleton (1 : PadicAlgCl l)).insert 0)
          rintro _ ⟨x, rfl⟩
          change s.indicator (fun _ ↦ (1 : PadicAlgCl l)) x ∈ _
          by_cases hx : x ∈ s <;> simp [hx]))⟩
  let g : PadicAlgCl.locallyFiniteFunctions l Z :=
    ⟨⟨fun _ ↦ 1, continuous_const⟩,
      PadicAlgCl.mem_locallyFiniteFunctions_of_finiteDimensional
        (FiniteDimensional.span_of_finite _ Set.finite_range_const)⟩
  have hf : f ≠ 0 := fun hh ↦ by
    have hx := congrArg (fun y : PadicAlgCl.locallyFiniteFunctions l Z ↦ y.val a) hh
    change s.indicator (fun _ ↦ (1 : PadicAlgCl l)) a = 0 at hx
    simp [ha] at hx
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h hf g
  refine Or.inr (Set.eq_univ_of_forall fun x ↦ ?_)
  by_contra hx
  have hh := congrArg (fun y : PadicAlgCl.locallyFiniteFunctions l Z ↦ y.val x) hc
  change c * s.indicator (fun _ ↦ (1 : PadicAlgCl l)) x = 1 at hh
  simp [hx] at hh

private lemma finrank_sections_biprod {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    (F G : WeilSheaf k l X) :
    Module.finrank (PadicAlgCl l) (F ⊞ G).globalSections.carrier =
      Module.finrank (PadicAlgCl l) F.globalSections.carrier +
      Module.finrank (PadicAlgCl l) G.globalSections.carrier := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (globalSectionsFunctor k l X)
  let e : (F ⊞ G).globalSections.carrier ≃ₗ[PadicAlgCl l]
      F.globalSections.carrier × G.globalSections.carrier :=
    WeilCoefficients.linearEquivOfIso ((globalSectionsFunctor k l X).mapBiprod F G ≪≫
      ModuleCat.biprodIsoProd _ _)
  exact e.finrank_eq.trans Module.finrank_prod

private lemma etale_finite_reduced {k : Type u} [Field k] [Finite k] {Z : Scheme.{u}}
    (f : Z ⟶ Spec (.of k)) [IsFinite f] [IsReduced Z] : Etale f := by
  have : IsAffine Z := isAffine_of_isAffineHom f
  let φ : CommRingCat.of k ⟶ Γ(Z, ⊤) := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop
  let : Algebra k Γ(Z, ⊤) := φ.hom.toAlgebra
  have : Module.Finite k Γ(Z, ⊤) :=
    RingHom.Finite.comp f.finite_appTop (RingHom.Finite.of_surjective _
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  have hf : Z.isoSpec.inv ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Γ(Z, ⊤))) := by
    rw [← Category.comp_id f, ← toSpecΓ_SpecMap_ΓSpecIso_inv, Scheme.toSpecΓ_naturality_assoc,
      Scheme.isoSpec_inv_toSpecΓ_assoc, ← Spec.map_comp]
    rfl
  have h : Etale (Z.isoSpec.inv ≫ f) := by
    rw [hf, HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isReduced_of_perfectField k Γ(Z, ⊤))
  simpa only [Iso.hom_inv_id_assoc] using
    (inferInstance : Etale (Z.isoSpec.hom ≫ Z.isoSpec.inv ≫ f))

open TopologicalSpace in
private lemma finite_boundary {k : Type u} [Field k] [Finite k] {U C : Scheme.{u}}
    [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (j : U ⟶ C) [IsOpenImmersion j] (hf : (Set.range j)ᶜ.Finite) :
    ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of k))) (i : Z ⟶ C),
      IsClosedImmersion i ∧ i.IsOver (Spec (.of k)) ∧ IsFinite (Z ↘ Spec (.of k)) ∧
        Etale (Z ↘ Spec (.of k)) ∧ Set.range i = (Set.range j)ᶜ := by
  let I := Scheme.IdealSheafData.vanishingIdeal
    (⟨(Set.range j)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩ : Closeds C)
  have hI : Set.range I.subschemeι = (Set.range j)ᶜ := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    simp [I]
  let : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ C ↘ _⟩
  have : I.subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : Finite I.subscheme := by
    rw [← hI] at hf
    have := hf.to_subtype
    exact Finite.of_equiv _ (Equiv.ofInjective _ I.subschemeι.isClosedEmbedding.injective).symm
  have : IsProper (I.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (I.subschemeι ≫ C ↘ Spec (.of k)))
  have : LocallyQuasiFinite (I.subscheme ↘ Spec (.of k)) :=
    .of_finite_preimage_singleton _ fun _ ↦ Set.toFinite _
  have : IsFinite (I.subscheme ↘ Spec (.of k)) := .of_locallyQuasiFinite _
  exact ⟨I.subscheme, inferInstance, I.subschemeι, inferInstance, inferInstance, inferInstance,
    etale_finite_reduced _, hI⟩

variable [Fact (ringChar k ≠ 2)] {S T : Finset k} (hT : T ⊆ S)

include l in
/-- The nonempty masks define geometrically connected covers. -/
theorem geometricallyConnected_maskCover (hne : T.Nonempty) :
    GeometricallyConnected (maskCover hT ↘ Spec (.of k)) := by
  let U := puncturedAffineLine k S
  let F := maskKummerOnPunctured k l S T hT
  have hc := subsingleton_geometricCoinvariants_maskKummer k l S T hT hne
  have h₀ : Module.finrank (PadicAlgCl l) F.globalSections.carrier = 0 := by
    obtain ⟨e⟩ := nonempty_iso_dual_maskKummerOnPunctured k l S T hT
    rw [← (globalSectionsEquivOfIso e).toLinearEquiv.finrank_eq, ← Subspace.dual_finrank_eq]
    exact (Module.finrank_zero_iff (R := PadicAlgCl l)).mpr hc
  obtain ⟨e⟩ := nonempty_iso_maskCover_pushforward hT l
  have h := ((globalSectionsLowerStarEquiv (maskProjection hT)
    (adicConstant k l (maskCover hT))).symm.trans (globalSectionsEquivOfIso e)).toLinearEquiv
    |>.finrank_eq
  have := connectedSpace_geometricFiber (k₀ := k) (Y := U)
  have h₁ : Module.finrank (PadicAlgCl l) (adicConstant k l U).globalSections.carrier = 1 :=
    ProEtale.finrank_globalSections_adicConstantSheaf (U ↘ Spec (.of k)).geometricFiber
  rw [finrank_sections_biprod l, h₀, h₁, add_zero] at h
  apply (geometricallyConnected_iff_connectedSpace_of_isAlgClosed (k := k)
    (Ω := AlgebraicClosure k) _).mpr
  exact connected_of_finrank_sections l (maskCover hT ↘ Spec (.of k)).geometricFiber h

include l in
/-- A smooth proper model of the mask cover, with the genus and total number
of geometric points removed stated explicitly. -/
theorem exists_maskCover_compactification (hne : T.Nonempty) :
    ∃ (C Z : Scheme.{u}) (_ : C.Over (Spec (.of k))) (_ : Z.Over (Spec (.of k)))
      (j : maskCover hT ⟶ C) (i : Z ⟶ C),
      IsProper (C ↘ Spec (.of k)) ∧ SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) ∧
      GeometricallyConnected (C ↘ Spec (.of k)) ∧
      IsOpenImmersion j ∧ j.IsOver (Spec (.of k)) ∧
      IsClosedImmersion i ∧ i.IsOver (Spec (.of k)) ∧ Set.range i = (Set.range j)ᶜ ∧
      IsFinite (Z ↘ Spec (.of k)) ∧ Etale (Z ↘ Spec (.of k)) ∧
      (C ↘ Spec (.of k)).genus = (T.card - 1) / 2 ∧
      Nat.card (Z ↘ Spec (.of k)).geometricFiber =
        T.card + (if Even T.card then 2 else 1 : ℕ) + 2 * (S.card - T.card) := by
  let f := maskCover hT ↘ Spec (.of k)
  have : GeometricallyConnected f := geometricallyConnected_maskCover l hT hne
  have := SmoothOfRelativeDimension.smooth 1 f
  have := GeometricallyIrreducible.of_smooth_of_geometricallyConnected f
  have := GeometricallyIrreducible.irreducibleSpace_of_subsingleton f
  have : IsCurve f := by
    have hd := (smoothOfRelativeDimension_iff_topologicalKrullDim_eq f 1).mp inferInstance
    exact ⟨by simpa using hd.le⟩
  obtain ⟨c, _, hs, hg, hf, -⟩ := exists_smooth_properCompactification f
  let : c.Z.Over (Spec (.of k)) := ⟨c.g⟩
  have : c.i.IsOver (Spec (.of k)) := ⟨c.comm.symm⟩
  have : IsProper (c.Z ↘ Spec (.of k)) := c.isProper
  have : IsOpenImmersion c.i := c.isOpenImmersion
  have : SmoothOfRelativeDimension 1 (c.Z ↘ Spec (.of k)) := hs
  have : GeometricallyConnected (c.Z ↘ Spec (.of k)) := hg
  obtain ⟨Z, _, i, hi, ho, hfin, het, hij⟩ := finite_boundary (k := k) c.i hf
  exact ⟨c.Z, Z, inferInstance, inferInstance, c.i, i, c.isProper, hs, hg,
    c.isOpenImmersion, inferInstance, hi, ho, hij, hfin, het,
    genus_and_boundary_maskCover l c.i i hij hne⟩

end Connected

section Filtrations

attribute [local instance 1100] CategoryTheory.instOverClass

variable {k : Type u} [Field k] [Finite k] {l : ℕ} [Fact l.Prime] [Fact (ringChar k ≠ l)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]

theorem eulerChar_constantTwist (G : WeilSheaf k l X) (b : (PadicAlgCl l)ˣ) :
    eulerChar (G.constantTwist b) = eulerChar G := by
  refine finsum_congr fun i ↦ ?_
  obtain ⟨e⟩ := nonempty_equiv_compactlySupportedCohomology_constantTwist G b i
  rw [e.toLinearEquiv.finrank_eq]
  rfl

private lemma exact_cokernel {A : Type*} [Category* A] [Abelian A] {M N Q : A}
    (i : M ⟶ N) [Mono i] (p : N ⟶ Q) [Epi p] (w : i ≫ p = 0)
    (hp : IsColimit (CokernelCofork.ofπ p w)) : (ShortComplex.mk i p w).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ hp)
    inferInstance inferInstance

private lemma eulerChar_mono {G H : WeilSheaf k l X} (i : G ⟶ H) [Mono i] :
    eulerChar H = eulerChar G + eulerChar (cokernel i) := by
  let p := cokernel.π i
  have h : i ≫ p = 0 := cokernel.condition i
  have hc : IsColimit (CokernelCofork.ofπ p h) := cokernelIsCokernel i
  exact eulerChar_shortExact (S := ShortComplex.mk i p h) (exact_cokernel i p h hc)

omit [IsSeparated (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))] in
private lemma rank_mono (x : X.finitePoints) {G H : WeilSheaf k l X} (i : G ⟶ H) [Mono i] :
    Module.finrank (PadicAlgCl l) (H.stalk x).carrier =
      Module.finrank (PadicAlgCl l) (G.stalk x).carrier +
      Module.finrank (PadicAlgCl l) ((cokernel i).stalk x).carrier := by
  have h := stalkRank_add (fun _ : Fin 1 ↦
    (X ↘ Spec (.of k)).geometricFiberPointOfFinitePoint x) i
  simp only [stalkRank, Fin.sum_univ_one] at h
  exact h

/-- To prove an Euler formula linear in the rank it suffices to check the
successive quotients of any finite filtration. -/
theorem eulerChar_of_filtration (x : X.finitePoints) {c : ℤ}
    {P : ObjectProperty (WeilSheaf k l X)}
    (hP : ∀ G, P G → eulerChar G = c * Module.finrank (PadicAlgCl l) (G.stalk x).carrier)
    {G : WeilSheaf k l X} (h : P.filtrationClosure G) :
    eulerChar G = c * Module.finrank (PadicAlgCl l) (G.stalk x).carrier := by
  induction h with
  | @of_isZero G hG =>
    let e := hG.iso (isZero_cokernel_of_epi (𝟙 G))
    obtain ⟨ex⟩ := nonempty_equiv_stalk_of_iso e x
    have h₁ := eulerChar_mono (𝟙 G)
    have h₂ := rank_mono x (𝟙 G)
    rw [eulerChar_of_iso e, ex.toLinearEquiv.finrank_eq,
      show Module.finrank (PadicAlgCl l) ((cokernel (𝟙 G)).stalk x).carrier = 0 by omega,
      Nat.cast_zero, mul_zero]
    omega
  | of_mono i _ hi ih =>
    rw [eulerChar_mono i, rank_mono x i, Nat.cast_add, mul_add]
    exact congrArg₂ (· + ·) ih (hP _ hi)

variable {S : Finset k} [Fact (ringChar k ≠ 2)]

/-- Rank-one factors coming from constants and split quadratic masks, allowing
arbitrary constant Frobenius twists. -/
def quadraticFactor (k : Type u) [Field k] [Finite k] (l : ℕ) [Fact l.Prime]
    [Fact (ringChar k ≠ l)] [Fact (ringChar k ≠ 2)] (S : Finset k) :
    ObjectProperty (WeilSheaf k l (puncturedAffineLine k S)) :=
  fun G ↦ ∃ b : (PadicAlgCl l)ˣ,
    Nonempty (G ≅ (adicConstant k l (puncturedAffineLine k S)).constantTwist b) ∨
    ∃ T : Finset k, ∃ hT : T ⊆ S, T.Nonempty ∧
      Nonempty (G ≅ (maskKummerOnPunctured k l S T hT).constantTwist b)

/-- Tame Euler–Poincaré for arbitrary iterated extensions of twisted quadratic
masks and twisted constants, without any semisimplicity hypothesis. -/
theorem eulerChar_of_quadraticFiltration (x : (puncturedAffineLine k S).finitePoints)
    {G : WeilSheaf k l (puncturedAffineLine k S)}
    (h : (quadraticFactor k l S).filtrationClosure G) :
    eulerChar G = (1 - (S.card : ℤ)) * Module.finrank (PadicAlgCl l) (G.stalk x).carrier := by
  refine eulerChar_of_filtration x ?_ h
  rintro H ⟨b, hb⟩
  have aux (F : WeilSheaf k l (puncturedAffineLine k S)) (e : H ≅ F.constantTwist b)
      (hr : Module.finrank (PadicAlgCl l) (F.stalk x).carrier = 1)
      (he : eulerChar F = 1 - (S.card : ℤ)) :
      eulerChar H = (1 - (S.card : ℤ)) * Module.finrank (PadicAlgCl l) (H.stalk x).carrier := by
    obtain ⟨a⟩ := nonempty_equiv_stalk_of_iso e x
    obtain ⟨d⟩ := nonempty_equiv_stalk_constantTwist F b x
    have hh : Module.finrank (PadicAlgCl l) (H.stalk x).carrier = 1 :=
      a.toLinearEquiv.finrank_eq.trans (d.toLinearEquiv.finrank_eq.trans hr)
    rw [eulerChar_of_iso e, eulerChar_constantTwist, he, hh, Nat.cast_one, mul_one]
  rcases hb with hb | ⟨T, hT, hne, ⟨e⟩⟩
  · obtain ⟨e⟩ := hb
    exact aux _ e (finrank_stalkAt_adicConstant k l _ _ _)
      (compactlySupportedEulerChar_adicConstant_puncturedAffineLine k l S)
  · exact aux _ e (finrank_stalk_maskKummerOnPunctured k l S T hT x)
      (eulerChar_maskKummer k l S T hT hne)

end Filtrations

section Multiplicativity

attribute [local instance 1100] CategoryTheory.instOverClass

variable {k : Type u} [Field k] [Finite k] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]
  {S : Finset k} {V : Scheme.{u}} [V.Over (Spec (.of k))]
  [IsSeparated (V ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
  [QuasiCompact (V ↘ Spec (.of k))]

omit [IsSeparated (V ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
  [QuasiCompact (V ↘ Spec (.of k))] in
/-- The stalk rank of the permutation sheaf at a rational point is the
geometric cardinality of the fibre. We allow an arbitrary cartesian square. -/
theorem finrank_stalk_finitePushforward {X W : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [W.Over (Spec (.of k))] [IsFinite (W ↘ Spec (.of k))]
    (π : V ⟶ X) [π.IsOver (Spec (.of k))] [IsFinite π]
    (x : Spec (.of k) ⟶ X) [x.IsOver (Spec (.of k))]
    (a : W ⟶ V) [a.IsOver (Spec (.of k))]
    (sq : IsPullback a (W ↘ Spec (.of k)) π x) :
    Module.finrank (PadicAlgCl l) (((lowerStar π).obj (adicConstant k l V)).stalk
      ⟨x (IsLocalRing.closedPoint k),
        x.map_mem_finitePoints closedPoint_mem_finitePoints⟩).carrier =
      Nat.card (W ↘ Spec (.of k)).geometricFiber := by
  obtain ⟨e⟩ := nonempty_iso_finiteBaseChange π x _ a sq (adicConstant k l V)
  rw [← finrank_sections_at_point x]
  apply Nat.cast_injective (R := ℤ)
  rw [← compactlySupportedEulerChar_spec]
  change eulerChar _ = _
  rw [eulerChar_of_iso e, eulerChar_finiteEtalePushforward,
    eulerChar_of_iso (upperStarAdicConstantIso a), eulerChar_constant_finite]

/-- Multiplicativity for covers whose permutation sheaf admits a filtration
by quadratic factors. The degree is measured on any rational fibre. -/
theorem eulerChar_cover_of_quadraticFiltration [Fact (ringChar k ≠ 2)] {W : Scheme.{u}}
    [W.Over (Spec (.of k))] [IsFinite (W ↘ Spec (.of k))]
    (π : V ⟶ puncturedAffineLine k S) [π.IsOver (Spec (.of k))] [IsFinite π]
    (x : Spec (.of k) ⟶ puncturedAffineLine k S) [x.IsOver (Spec (.of k))]
    (a : W ⟶ V) [a.IsOver (Spec (.of k))]
    (sq : IsPullback a (W ↘ Spec (.of k)) π x)
    (h : (quadraticFactor k l S).filtrationClosure ((lowerStar π).obj (adicConstant k l V))) :
    eulerChar (adicConstant k l V) = (Nat.card (W ↘ Spec (.of k)).geometricFiber : ℤ) *
      eulerChar (adicConstant k l (puncturedAffineLine k S)) := by
  let z : (puncturedAffineLine k S).finitePoints :=
    ⟨x (IsLocalRing.closedPoint k), x.map_mem_finitePoints closedPoint_mem_finitePoints⟩
  rw [← eulerChar_finiteEtalePushforward π, eulerChar_of_quadraticFiltration z h,
    ← finrank_stalk_finitePushforward l π x a sq, mul_comm]
  exact congrArg (_ * ·) (compactlySupportedEulerChar_adicConstant_puncturedAffineLine k l S).symm

/-- The exact difference between multiplicativity and the compact tame
Riemann–Hurwitz formula. The boundary map takes values in the finite punctures
and infinity. Only the fibre degree sums are used here. -/
theorem eulerChar_cover_sub_degree_mul {C Z : Scheme.{u}}
    [C.Over (Spec (.of k))] [Z.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [GeometricallyConnected (C ↘ Spec (.of k))] [IsFinite (Z ↘ Spec (.of k))]
    (j : V ⟶ C) [IsOpenImmersion j] [j.IsOver (Spec (.of k))]
    (i : Z ⟶ C) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hij : Set.range i = (Set.range j)ᶜ)
    (b : (Z ↘ Spec (.of k)).geometricFiber → Option S)
    (e : (Z ↘ Spec (.of k)).geometricFiber → ℕ) (d : ℕ)
    (hd : ∀ s, (∑ᶠ v : {v // b v = s}, (e v.val : ℤ)) = d) :
    eulerChar (adicConstant k l V) - (d : ℤ) *
      eulerChar (adicConstant k l (puncturedAffineLine k S)) =
    2 - 2 * ((C ↘ Spec (.of k)).genus : ℤ) - 2 * d + ∑ᶠ v, ((e v : ℤ) - 1) := by
  classical
  let p := Z ↘ Spec (.of k)
  have : IsFinite p.geometricFiberToAlgebraicClosure :=
    inferInstanceAs (IsFinite (pullback.snd p (Scheme.specAlgebraicClosure k).hom))
  obtain ⟨_, _⟩ := finite_and_discreteTopology_of_isFinite p.geometricFiberToAlgebraicClosure
  let := Fintype.ofFinite p.geometricFiber
  have he : (∑ v, (e v : ℤ)) = ((S.card : ℤ) + 1) * d := by
    rw [← Fintype.sum_fiberwise b (fun v ↦ (e v : ℤ))]
    have h (s : Option S) : ∑ v : {v // b v = s}, (e v.val : ℤ) = d := by
      rw [← finsum_eq_sum_of_fintype, hd]
    simp [h]
  rw [eulerChar_constant_puncturedCurve k l C j i hij,
    show eulerChar (adicConstant k l (puncturedAffineLine k S)) = 1 - (S.card : ℤ) from
      compactlySupportedEulerChar_adicConstant_puncturedAffineLine k l S,
    finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, he, Finset.sum_const, Finset.card_univ,
    nsmul_one, Nat.card_eq_fintype_card]
  ring

end Multiplicativity

end Paley.Arithmetic.TameEulerChar
