/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import WeilConjectures.AlgebraicGeometry.FundamentalGroup.Gluing
public import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.ChartPolynomial
public import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Line
public import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import WeilConjectures.Mathlib.AlgebraicGeometry.Gluing
public import WeilConjectures.Mathlib.AlgebraicGeometry.PullbackCarrier
public import WeilConjectures.WeilSheaf.GrothendieckLefschetz
public import WeilConjectures.WeilSheaf.ProperBaseChange
public import WeilConjectures.ZetaFunction.RelativePurity
public import WeilConjectures.ZetaFunction.TraceFormulaExamples
public import Paley.Arithmetic.TameCurveBound

/-!
# The Legendre family and its first higher direct image

The double cover of the projective line has two isomorphic affine charts.
The involution on their intersection sends `(x,y)` to `(a/x, a*y/x²)`.
The origin of the second chart supplies the point at infinity.
This presentation gives a finite map to the projective line and commutes with base change.
The last section constructs the closed immersion into the plane from the standard charts
`Z = 1` and `Y = 1`, and identifies the two chart rings by their universal properties.

Proper base change identifies the Frobenius trace of the first higher direct image with
the trace on the first cohomology of the fiber.
The curve trace formula and the count on the affine chart give the negative character sum.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Paley.Arithmetic.LegendreSheaf

open TameCurveBound

section Base

variable (k₀ : Type u) [Field k₀]

/-- The two finite branch parameters excluded from the base. -/
def punctures : Finset k₀ := Finset.cons 0 {1} (by simp)

theorem punctures_eq [DecidableEq k₀] : punctures k₀ = {0, 1} := by
  ext a
  simp [punctures]

/-- The parameter line with zero and one deleted. -/
abbrev legendreBase := puncturedAffineLine k₀ (punctures k₀)

/-- The parameter on the Legendre base. -/
def parameter : Γ(legendreBase k₀, ⊤) :=
  (puncturedAffineLineIncl k₀ (punctures k₀)).appTop
    (AffineSpace.coord (Spec (.of k₀)) PUnit.unit)

theorem isUnit_parameter_mul :
    IsUnit (parameter k₀ * (parameter k₀ - 1)) := by
  let S := punctures k₀
  have hu : IsUnit ((puncturedAffineLineIncl k₀ S).appTop.hom (puncturePolynomial k₀ S)) :=
    (affineLine k₀).isUnit_ι_appTop_basicOpen _
  have h : puncturePolynomial k₀ S = AffineSpace.coord (Spec (.of k₀)) PUnit.unit *
      (AffineSpace.coord (Spec (.of k₀)) PUnit.unit - 1) := by
    simp [S, puncturePolynomial, punctures, Finset.prod_cons]
  rw [h] at hu
  rw [map_mul, map_sub, map_one] at hu
  exact hu

theorem isUnit_parameter : IsUnit (parameter k₀) :=
  isUnit_of_mul_isUnit_left (isUnit_parameter_mul k₀)

theorem isUnit_parameter_sub_one : IsUnit (parameter k₀ - 1) :=
  isUnit_of_mul_isUnit_right (isUnit_parameter_mul k₀)

theorem isUnit_two [Fact (ringChar k₀ ≠ 2)] : IsUnit (2 : Γ(legendreBase k₀, ⊤)) := by
  have h : (2 : k₀) ≠ 0 := by
    intro he
    have : CharP k₀ 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero he
    exact Fact.out (p := ringChar k₀ ≠ 2) (ringChar.eq k₀ 2)
  have hu := (isUnit_iff_ne_zero.mpr h).map (Scheme.ΓSpecIso (.of k₀)).inv.hom
  simpa only [map_ofNat] using hu.map (legendreBase k₀ ↘ Spec (.of k₀)).appTop.hom

variable [Finite k₀]

/-- The degree-one point used by the Weil trace function. -/
def legendreBasePoint (a : k₀) (h₀ : a ≠ 0) (h₁ : a ≠ 1) :=
  puncturedAffineLinePoint k₀ (punctures k₀) a (by simp [punctures, h₀, h₁])

end Base

namespace Chart

variable {R : Type u} [CommRing R] (a : R)

open Polynomial

/-- The Weierstrass model of the finite chart. -/
def model : WeierstrassCurve.Affine R := ⟨0, -(1 + a), 0, a, 0⟩

abbrev A := (model a).CoordinateRing

def x : A a := algebraMap R[X] (A a) X

def y : A a := AdjoinRoot.root (model a).polynomial

lemma equation : y a ^ 2 = x a * (x a - 1) * (x a - algebraMap R (A a) a) := by
  have h := AdjoinRoot.mk_self (f := (model a).polynomial)
  change AdjoinRoot.mk (model a).polynomial
    (X ^ 2 + C (C (0 : R) * X + C 0) * X -
      C (X ^ 3 + C (-(1 + a)) * X ^ 2 + C a * X + C 0)) = 0 at h
  simp only [map_sub, map_add, map_mul, map_zero, map_pow, map_neg, map_one] at h
  change y a ^ 2 + (0 * x a + 0) * y a -
    (x a ^ 3 + -(1 + algebraMap R (A a) a) * x a ^ 2 +
      algebraMap R (A a) a * x a + 0) = 0 at h
  linear_combination h

variable {S : Type u} [CommRing S]

/-- Send the coordinates to any solution of the cubic. -/
def lift (f : R →+* S) (s t : S) (h : t ^ 2 = s * (s - 1) * (s - f a)) :
    A a →+* S :=
  AdjoinRoot.lift (eval₂RingHom f s) t (by
    rw [WeierstrassCurve.Affine.polynomial]
    simp [model, eval₂_pow, eval₂_mul, h]
    ring)

@[simp] lemma lift_x (f : R →+* S) (s t : S) (h) : lift a f s t h (x a) = s := by
  change lift a f s t h (AdjoinRoot.of _ X) = _
  simp [lift]

@[simp] lemma lift_y (f : R →+* S) (s t : S) (h) : lift a f s t h (y a) = t := by
  simp [lift, y]

@[simp] lemma lift_base (f : R →+* S) (s t : S) (h) (r : R) :
    lift a f s t h (algebraMap R (A a) r) = f r := by
  change lift a f s t h (AdjoinRoot.of _ (C r)) = _
  simp [lift]

lemma hom_ext {f g : A a →+* S}
    (hb : ∀ r, f (algebraMap R (A a) r) = g (algebraMap R (A a) r))
    (hx : f (x a) = g (x a)) (hy : f (y a) = g (y a)) : f = g := by
  apply AdjoinRoot.ringHom_ext
  · exact Polynomial.ringHom_ext hb hx
  · exact hy

section Jacobian

open MvPolynomial Algebra

def relation : Fin 1 → MvPolynomial (Fin 2) R :=
  fun _ ↦ MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) *
    (MvPolynomial.X 0 - MvPolynomial.C a)

abbrev B := MvPolynomial (Fin 2) R ⧸ Ideal.span (Set.range (relation a))

abbrev mk := Ideal.Quotient.mk (Ideal.span (Set.range (relation a)))

def toA : B a →+* A a :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (algebraMap R (A a)) ![x a, y a]) (by
    change Ideal.span _ ≤ RingHom.ker
      (MvPolynomial.eval₂Hom (algebraMap R (A a)) ![x a, y a])
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [relation, equation])

def fromA : A a →+* B a :=
  lift a (algebraMap R (B a)) (mk a (MvPolynomial.X 0)) (mk a (MvPolynomial.X 1))
    (by
      have h : mk a (relation a 0) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self _))
      rw [relation, map_sub, map_pow, map_mul, map_mul, map_sub, map_sub, map_one,
        sub_eq_zero] at h
      exact h)

lemma toA_mk (p) : toA a (mk a p) =
    MvPolynomial.eval₂Hom (algebraMap R (A a)) ![x a, y a] p := rfl

lemma toA_base (r : R) : toA a (algebraMap R (B a) r) = algebraMap R (A a) r := by
  change toA a (mk a (MvPolynomial.C r)) = _
  simp [toA_mk]

lemma toA_bijective : Function.Bijective (toA a) := by
  have h : (fromA a).comp (toA a) = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change fromA a (toA a (algebraMap R (B a) r)) = algebraMap R (B a) r
      rw [toA_base, fromA, lift_base]
    · intro i
      change fromA a (toA a (mk a (MvPolynomial.X i))) = mk a (MvPolynomial.X i)
      fin_cases i <;> simp [toA_mk, fromA]
  have g : (toA a).comp (fromA a) = RingHom.id _ := by
    apply hom_ext
    · intro r
      simp only [RingHom.comp_apply, fromA, lift_base, toA_base, RingHom.id_apply]
    · simp [fromA, toA_mk]
    · simp [fromA, toA_mk]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fromA a, fun r ↦ DFunLike.congr_fun h r, fun r ↦ DFunLike.congr_fun g r⟩

def partialAt (i : Fin 2) := mk a (MvPolynomial.pderiv i (relation a 0))

lemma local_standard (i : Fin 2) :
    RingHom.IsStandardSmoothOfRelativeDimension 1
      ((algebraMap (B a) (Localization.Away (partialAt a i))).comp (algebraMap R (B a))) := by
  let P := PreSubmersivePresentation.naive (v := relation a) (fun _ ↦ i)
    (Function.injective_of_subsingleton _)
  have hp : P.jacobian = partialAt a i := by
    rw [P.jacobian_eq_jacobiMatrix_det, Matrix.det_fin_one]
    simp only [P, PreSubmersivePresentation.jacobiMatrix_naive]
    rfl
  let g := partialAt a i
  let Q := PreSubmersivePresentation.localizationAway (Localization.Away g) g
  let T : SubmersivePresentation R (Localization.Away g) (Unit ⊕ Fin 2) (Unit ⊕ Fin 1) :=
    { Q.comp P with
      jacobian_isUnit := by
        rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, hp,
          PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
        exact (IsLocalization.Away.algebraMap_isUnit g).mul
          (IsLocalization.Away.algebraMap_isUnit g) }
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact T.isStandardSmoothOfRelativeDimension (by simp [Presentation.dimension])

lemma deriv_x :
    toA a (partialAt a 0) =
      -((x a - 1) * (x a - algebraMap R (A a) a) +
        x a * (x a - algebraMap R (A a) a) + x a * (x a - 1)) := by
  simp [partialAt, relation, toA_mk, MvPolynomial.pderiv_X]
  ring

lemma deriv_y : toA a (partialAt a 1) = 2 * y a := by
  simp [partialAt, relation, toA_mk, MvPolynomial.pderiv_X]

lemma jacobian_nonzero {K : Type u} [CommRing K] [IsDomain K] (f : A a →+* K)
    (h₂ : IsUnit (2 : R)) (h₀ : IsUnit a) (h₁ : IsUnit (a - 1))
    (hx : f (toA a (partialAt a 0)) = 0) (hy : f (toA a (partialAt a 1)) = 0) :
    False := by
  let b := f (algebraMap R (A a) a)
  have hb : b ≠ 0 := (h₀.map (f.comp (algebraMap R (A a)))).ne_zero
  have hb' : b - 1 ≠ 0 := by
    simpa [b] using (h₁.map (f.comp (algebraMap R (A a)))).ne_zero
  have ht : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using (h₂.map (f.comp (algebraMap R (A a)))).ne_zero
  rw [deriv_y, map_mul, map_ofNat] at hy
  have he := congrArg f (equation a)
  simp only [map_pow, map_mul, map_sub, map_one, (mul_eq_zero.mp hy).resolve_left ht,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, eq_comm (a := (0 : K)),
    mul_eq_zero, sub_eq_zero] at he
  rw [deriv_x] at hx
  simp only [map_neg, map_add, map_mul, map_sub, map_one, neg_eq_zero] at hx
  unfold b at hb hb'
  rcases he with (h | h) | h
  · simp [h, hb] at hx
  · simp [h, sub_eq_zero, Ne.symm (sub_ne_zero.mp hb')] at hx
  · simp [h, hb, hb'] at hx

lemma jacobian_span (h₂ : IsUnit (2 : R)) (h₀ : IsUnit a) (h₁ : IsUnit (a - 1)) :
    Ideal.span (Set.range (partialAt a)) = ⊤ := by
  by_contra hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hn
  have : IsDomain (B a ⧸ m) := inferInstance
  let e := RingEquiv.ofBijective (toA a) (toA_bijective a)
  let f := (Ideal.Quotient.mk m).comp e.symm.toRingHom
  have h (i : Fin 2) : f (toA a (partialAt a i)) = 0 := by
    change Ideal.Quotient.mk m (e.symm (e (partialAt a i))) = 0
    rw [e.symm_apply_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span (Set.mem_range_self i))
  exact jacobian_nonzero (K := B a ⧸ m) a f h₂ h₀ h₁ (h 0) (h 1)

end Jacobian

/-- Structure map of one chart. -/
def proj : Spec (.of (A a)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (A a)))

theorem smooth_proj (h₂ : IsUnit (2 : R)) (h₀ : IsUnit a) (h₁ : IsUnit (a - 1)) :
    SmoothOfRelativeDimension 1 (proj a) := by
  rw [proj, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  let e := RingEquiv.ofBijective (toA a) (toA_bijective a)
  have h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (B a)) :=
    ⟨_, jacobian_span a h₂ h₀ h₁, by rintro _ ⟨i, rfl⟩; exact local_standard a i⟩
  have eq : algebraMap R (A a) = e.toRingHom.comp (algebraMap R (B a)) :=
    RingHom.ext fun r ↦ (toA_base a r).symm
  rw [CommRingCat.hom_ofHom, eq]
  exact (RingHom.locally_respectsIso
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso).1 _ e h

section Overlap

abbrev D := Localization.Away (x a)

abbrev loc := algebraMap (A a) (D a)

abbrev base := (loc a).comp (algebraMap R (A a))

def uX : (D a)ˣ := (IsLocalization.Away.algebraMap_isUnit (S := D a) (x a)).unit

lemma transform {b s t v : S} (he : t ^ 2 = s * (s - 1) * (s - b))
    (hi : s * v = 1) :
    (b * t * v ^ 2) ^ 2 = b * v * (b * v - 1) * (b * v - b) := by
  have h₁ : b * v - 1 = -(s - b) * v := by linear_combination hi
  have h₂ : b * v - b = -b * (s - 1) * v := by linear_combination b * hi
  rw [h₁, h₂, mul_pow, mul_pow, he]
  linear_combination b ^ 2 * v ^ 3 * (s - 1) * (s - b) * hi

def invert : A a →+* D a :=
  lift a (base a) (base a a * ↑(uX a)⁻¹) (base a a * loc a (y a) * (↑(uX a)⁻¹ : D a) ^ 2)
    (transform (by
      simpa only [map_pow, map_mul, map_sub, map_one] using! congrArg (loc a) (equation a))
      (uX a).val_inv)

lemma invert_base (r : R) : invert a (algebraMap R (A a) r) = base a r := by
  rw [invert, lift_base]

lemma invert_x : invert a (x a) * loc a (x a) = base a a := by
  rw [invert, lift_x, mul_assoc]
  exact (congrArg (base a a * ·) (uX a).inv_val).trans (mul_one _)

lemma invert_y : invert a (y a) * loc a (x a) = loc a (y a) * invert a (x a) := by
  rw [invert, lift_y, lift_x]
  change _ * (uX a : D a) = _
  rw [sq, mul_assoc, mul_assoc, mul_assoc _ _ (↑(uX a) : D a), Units.inv_mul, mul_one]
  ring

variable (ha : IsUnit a)

include ha in
lemma invert_unit : IsUnit (invert a (x a)) := by
  apply isUnit_of_mul_isUnit_left (y := loc a (x a))
  rw [invert_x]
  exact ha.map _

def switchMap (ha : IsUnit a) : D a →+* D a :=
  IsLocalization.Away.lift (x a) (invert_unit a ha)

lemma switch_loc (r : A a) : switchMap a ha (loc a r) = invert a r :=
  IsLocalization.Away.lift_eq _ _ _

lemma switch_sq : (switchMap a ha).comp (switchMap a ha) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (x a))
  apply hom_ext
  · intro r
    change switchMap a ha (switchMap a ha (loc a (algebraMap R (A a) r))) = base a r
    rw [switch_loc, invert_base]
    exact (switch_loc a ha (algebraMap R (A a) _)).trans (invert_base a _)
  · change switchMap a ha (switchMap a ha (loc a (x a))) = loc a (x a)
    rw [switch_loc]
    apply (invert_unit a ha).mul_left_inj.mp
    have h := congrArg (switchMap a ha) (invert_x a)
    rw [map_mul, switch_loc] at h
    rw [h, mul_comm, invert_x]
    exact (switch_loc a ha (algebraMap R (A a) _)).trans (invert_base a _)
  · change switchMap a ha (switchMap a ha (loc a (y a))) = loc a (y a)
    rw [switch_loc]
    apply (invert_unit a ha).mul_left_inj.mp
    have h := congrArg (switchMap a ha) (invert_y a)
    rw [map_mul, map_mul, switch_loc, switch_loc] at h
    have hx := congrArg (switchMap a ha) (invert_x a)
    rw [map_mul, switch_loc] at hx
    have he : switchMap a ha (invert a (x a)) = loc a (x a) := by
      apply (invert_unit a ha).mul_left_inj.mp
      rw [hx, mul_comm, invert_x]
      exact (switch_loc a ha (algebraMap R (A a) _)).trans (invert_base a _)
    rw [h, he, invert_y]

/-- The first inclusion of the overlap. -/
def left : Spec (.of (D a)) ⟶ Spec (.of (A a)) := Spec.map (CommRingCat.ofHom (loc a))

instance : IsOpenImmersion (left a) := by unfold left loc; infer_instance

def switch (ha : IsUnit a) : Spec (.of (D a)) ≅ Spec (.of (D a)) :=
  let e : D a ≃+* D a :=
    { switchMap a ha with
      invFun := switchMap a ha
      left_inv := fun r ↦ DFunLike.congr_fun (switch_sq a ha) r
      right_inv := fun r ↦ DFunLike.congr_fun (switch_sq a ha) r }
  Scheme.Spec.mapIso e.toCommRingCatIso.op

/-- The inclusion in the second copy of the same affine chart. -/
def right (ha : IsUnit a) := (switch a ha).hom ≫ left a

instance : IsOpenImmersion (right a ha) := by unfold right; infer_instance

lemma right_eq : right a ha = Spec.map (CommRingCat.ofHom (invert a)) := by
  change Spec.map (CommRingCat.ofHom (switchMap a ha)) ≫ Spec.map (CommRingCat.ofHom (loc a)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext (switch_loc a ha))

lemma glue : left a ≫ proj a = right a ha ≫ proj a := by
  rw [right_eq, left, proj, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f))
    (RingHom.ext fun r ↦ (invert_base a r).symm)

/-- The projective completion obtained from the two Weierstrass charts. -/
abbrev curve (ha : IsUnit a) := pushout (left a) (right a ha)

def projection (ha : IsUnit a) : curve a ha ⟶ Spec (.of R) :=
  pushout.desc _ _ (glue a ha)

theorem smooth_projection (h₂ : IsUnit (2 : R)) (h₁ : IsUnit (a - 1)) :
    SmoothOfRelativeDimension 1 (projection a ha) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  exact IsZariskiLocalAtSource.pushout_desc (left a) (right a ha)
      (P := @SmoothOfRelativeDimension 1) (glue a ha) (smooth_proj a h₂ ha h₁)
      (smooth_proj a h₂ ha h₁)

end Overlap

section Proper

open ProjectiveLine

abbrev line (R : Type u) [CommRing R] := 𝔸(PUnit.{u + 1}; Spec (.of R))

def sec {T : Type u} [CommRing T] (t : T) : Γ(Spec (.of T), ⊤) :=
  (Scheme.ΓSpecIso (.of T)).inv t

lemma sec_map (f : R →+* S) (t : R) :
    (Spec.map (CommRingCat.ofHom f)).appTop (sec t) = sec (f t) := by
  rw [sec, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- The affine projection to a unit multiple of the abscissa. -/
def abscissa (v : Rˣ) : Spec (.of (A a)) ⟶ line R :=
  AffineSpace.homOfVector (proj a) (fun _ ↦ sec (algebraMap R (A a) v * x a))

instance finite_abscissa (v : Rˣ) : IsFinite (abscissa a v) := by
  let := v.invertible
  let e := (MvPolynomial.uniqueAlgEquiv R PUnit.{u + 1}).trans
    (Polynomial.algEquivCMulXAddC (v : R) 0)
  let f := (algebraMap R[X] (A a)).comp e.toRingHom
  have hf : f.Finite := by
    have : Module.Finite R[X] (A a) :=
      Module.Finite.of_basis (WeierstrassCurve.Affine.CoordinateRing.basis (model a))
    exact (RingHom.finite_algebraMap.mpr this).comp (RingHom.Finite.of_surjective _ e.surjective)
  have he : abscissa a v = Spec.map (CommRingCat.ofHom f) ≫
      (AffineSpace.SpecIso PUnit.{u + 1} (.of R)).inv := by
    refine AffineSpace.hom_ext ?_ fun i ↦ ?_
    · rw [abscissa, AffineSpace.homOfVector_over, Category.assoc, AffineSpace.SpecIso_inv_over,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, proj]
      have h : f.comp MvPolynomial.C = algebraMap R (A a) := by
        ext r
        exact congrArg (algebraMap R[X] (A a)) (e.commutes r)
      rw [h]
    · rw [abscissa, AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, AffineSpace.SpecIso_inv_appTop_coord]
      change _ = (Spec.map (CommRingCat.ofHom f)).appTop (sec (MvPolynomial.X i))
      rw [sec_map]
      congr 1
      simp [e, f, Polynomial.algEquivCMulXAddC_apply, x]
      rfl
  have : IsFinite (Spec.map (CommRingCat.ofHom f)) := (IsFinite.SpecMap_iff _).mpr hf
  rw [he]
  infer_instance

lemma preimage_zero (v : Rˣ) :
    abscissa a v ⁻¹ᵁ (line R).basicOpen (AffineSpace.coord _ PUnit.unit) =
      (left a).opensRange := by
  rw [Scheme.preimage_basicOpen_top, abscissa, AffineSpace.homOfVector_appTop_coord,
    sec, map_mul, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ (IsUnit.map _
      (v.isUnit.map (algebraMap R (A a)))), top_inf_eq, basicOpen_eq_of_affine]
  exact (Scheme.Hom.opensRange_localizationAway (R := .of (A a)) (x a)).symm

variable (ha : IsUnit a)

lemma abscissa_glue :
    left a ≫ abscissa a 1 ≫ affineChart (Spec (.of R)) =
    right a ha ≫ abscissa a (ha.unit)⁻¹ ≫ infinityChart (Spec (.of R)) := by
  rw [abscissa, abscissa, AffineSpace.comp_homOfVector_assoc,
    AffineSpace.comp_homOfVector_assoc, ← glue]
  let u := Units.map (Scheme.ΓSpecIso (.of (D a))).inv.hom.toMonoidHom (uX a)
  have h : (left a).appTop (sec (algebraMap R (A a) (↑(1 : Rˣ)) * x a)) = ↑u := by
    rw [left, sec_map, Units.val_one, map_one, one_mul]
    rfl
  have k : (right a ha).appTop (sec (algebraMap R (A a) (↑ha.unit⁻¹) * x a)) =
      (↑u⁻¹ : Γ(Spec (.of (D a)), ⊤)) := by
    rw [right_eq, sec_map, map_mul, invert_base, invert, lift_x, ← mul_assoc,
      ← map_mul, show (↑ha.unit⁻¹ : R) * a = 1 from ha.unit.inv_val, map_one, one_mul]
    rfl
  simp only [Function.comp_def, h, k]
  exact homOfVector_comp_affineChart_eq _ u

/-- The degree-two map to the projective line. -/
def cover (ha : IsUnit a) : curve a ha ⟶ ProjectiveLine (Spec (.of R)) :=
  pushout.desc _ _ (abscissa_glue a ha)

lemma cover_over : cover a ha ≫ ProjectiveLine (Spec (.of R)) ↘ Spec (.of R) =
    projection a ha := by
  unfold cover projection
  apply pushout.hom_ext
  · rw [pushout.inl_desc_assoc, pushout.inl_desc, Category.assoc, affineChart_over,
      abscissa, AffineSpace.homOfVector_over]
  · rw [pushout.inr_desc_assoc, pushout.inr_desc, Category.assoc, infinityChart_over,
      abscissa, AffineSpace.homOfVector_over]

lemma preimage_left :
    cover a ha ⁻¹ᵁ (affineChart (Spec (.of R))).opensRange =
      (pushout.inl (left a) (right a ha)).opensRange := by
  apply le_antisymm
  · intro z hz
    have hc := Set.eq_univ_iff_forall.mp
      (range_pushout_inl_union_range_pushout_inr (left a) (right a ha)) z
    rcases hc with h | ⟨b, rfl⟩
    · exact h
    · change b ∈ (pushout.inr _ _ ≫ cover a ha) ⁻¹ᵁ _ at hz
      rw [cover, pushout.inr_desc, Scheme.Hom.comp_preimage,
        infinityChart_preimage_opensRange_affineChart, preimage_zero] at hz
      change b ∈ pushout.inr (left a) (right a ha) ⁻¹ᵁ
        (pushout.inl (left a) (right a ha)).opensRange
      rw [preimage_opensRange_pushout_inl]
      change b ∈ ((switch a ha).hom ≫ left a).opensRange
      rw [Scheme.Hom.opensRange_comp_of_isIso]
      exact hz
  · rintro _ ⟨b, rfl⟩
    refine ⟨abscissa a 1 b, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, cover, pushout.inl_desc]

lemma preimage_right :
    cover a ha ⁻¹ᵁ (infinityChart (Spec (.of R))).opensRange =
      (pushout.inr (left a) (right a ha)).opensRange := by
  apply le_antisymm
  · intro z hz
    have hc := Set.eq_univ_iff_forall.mp
      (range_pushout_inl_union_range_pushout_inr (left a) (right a ha)) z
    rcases hc with ⟨b, rfl⟩ | h
    · change b ∈ (pushout.inl _ _ ≫ cover a ha) ⁻¹ᵁ _ at hz
      rw [cover, pushout.inl_desc, Scheme.Hom.comp_preimage,
        affineChart_preimage_opensRange_infinityChart, preimage_zero] at hz
      change b ∈ pushout.inl (left a) (right a ha) ⁻¹ᵁ
        (pushout.inr (left a) (right a ha)).opensRange
      rw [preimage_opensRange_pushout_inr]
      exact hz
    · exact h
  · rintro _ ⟨b, rfl⟩
    refine ⟨abscissa a ha.unit⁻¹ b, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, cover, pushout.inr_desc]

set_option backward.isDefEq.respectTransparency false in
instance finite_cover : IsFinite (cover a ha) := by
  let S := Spec (.of R)
  let i : Bool → (line R ⟶ ProjectiveLine S) :=
    fun b ↦ if b then affineChart S else infinityChart S
  let U : (ProjectiveLine S).OpenCover :=
    Scheme.Cover.mkOfCovers Bool (fun _ ↦ line R) i (fun z ↦ by
      have hz : z ∈ (affineChart S).opensRange ⊔ (infinityChart S).opensRange := by
        rw [opensRange_affineChart_sup_opensRange_infinityChart]
        trivial
      rcases hz with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩)
      (by intro b; cases b <;> simp only [i, Bool.false_eq_true, ↓reduceIte] <;> infer_instance)
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) U fun b ↦ ?_
  cases b
  · have h := (IsOpenImmersion.isPullback (abscissa a ha.unit⁻¹)
      (pushout.inr (left a) (right a ha)) (infinityChart S) (cover a ha)
      (pushout.inr_desc _ _ _) (preimage_right a ha)).flip
    change IsFinite (pullback.snd (cover a ha) (infinityChart S))
    rw [← h.isoPullback_inv_snd]
    infer_instance
  · have h := (IsOpenImmersion.isPullback (abscissa a 1)
      (pushout.inl (left a) (right a ha)) (affineChart S) (cover a ha)
      (pushout.inl_desc _ _ _) (preimage_left a ha)).flip
    change IsFinite (pullback.snd (cover a ha) (affineChart S))
    rw [← h.isoPullback_inv_snd]
    infer_instance

instance proper_projection : IsProper (projection a ha) := by
  rw [← cover_over]
  infer_instance

end Proper

section BaseChange

variable (f : R →+* S) (b : S) (hb : f a = b)

def mapA (hb : f a = b) : A a →+* A b :=
  lift a ((algebraMap S (A b)).comp f) (x b) (y b)
    (by rw [RingHom.comp_apply, hb]; exact equation b)

lemma mapA_base (r : R) :
    mapA a f b hb (algebraMap R (A a) r) = algebraMap S (A b) (f r) :=
  lift_base _ _ _ _ _ _

@[simp] lemma mapA_x : mapA a f b hb (x a) = x b := lift_x _ _ _ _ _
@[simp] lemma mapA_y : mapA a f b hb (y a) = y b := lift_y _ _ _ _ _

/-- The Weierstrass presentation commutes with arbitrary extension of scalars. -/
lemma chart_pullback :
    IsPullback (Spec.map (CommRingCat.ofHom (mapA a f b hb))) (proj b) (proj a)
      (Spec.map (CommRingCat.ofHom f)) := by
  apply isPullback_SpecMap_of_isPushout
  have hw : CommRingCat.ofHom (algebraMap R (A a)) ≫ CommRingCat.ofHom (mapA a f b hb) =
      CommRingCat.ofHom f ≫ CommRingCat.ofHom (algebraMap S (A b)) :=
    CommRingCat.hom_ext (RingHom.ext (mapA_base a f b hb))
  let C := PushoutCocone (CommRingCat.ofHom (algebraMap R (A a))) (CommRingCat.ofHom f)
  have hbase (c : C) (r : R) : c.inl.hom (algebraMap R (A a) r) = c.inr.hom (f r) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom c.condition) r
  let desc (c : C) : CommRingCat.of (A b) ⟶ c.pt :=
    CommRingCat.ofHom (lift b c.inr.hom (c.inl.hom (x a)) (c.inl.hom (y a)) (by
      rw [← map_pow, equation, map_mul, map_mul, map_sub, map_sub, map_one, hbase, hb]))
  have hl (c : C) : CommRingCat.ofHom (mapA a f b hb) ≫ desc c = c.inl := by
    apply CommRingCat.hom_ext
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    apply hom_ext
    · intro r
      simp only [RingHom.comp_apply, mapA_base, hbase, desc, CommRingCat.hom_ofHom, lift_base]
    · simp only [RingHom.comp_apply, mapA_x, desc, CommRingCat.hom_ofHom, lift_x]
    · simp only [RingHom.comp_apply, mapA_y, desc, CommRingCat.hom_ofHom, lift_y]
  have hr (c : C) : CommRingCat.ofHom (algebraMap S (A b)) ≫ desc c = c.inr :=
    by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      simp only [CommRingCat.hom_comp, desc, CommRingCat.hom_ofHom, RingHom.comp_apply, lift_base]
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw desc hl hr ?_⟩⟩
  intro c m hm hn
  have he := congrArg CommRingCat.Hom.hom (hm.trans (hl c).symm)
  have he' := congrArg CommRingCat.Hom.hom (hn.trans (hr c).symm)
  apply CommRingCat.hom_ext
  apply hom_ext
  · exact fun r ↦ DFunLike.congr_fun he' r
  · simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, mapA_x]
      using DFunLike.congr_fun he (x a)
  · simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, mapA_y]
      using DFunLike.congr_fun he (y a)

def mapD (hb : f a = b) : D a →+* D b :=
  IsLocalization.Away.lift (x a) (g := (loc b).comp (mapA a f b hb))
    (by rw [RingHom.comp_apply, mapA_x]; exact IsLocalization.Away.algebraMap_isUnit _)

lemma mapD_loc (t : A a) : mapD a f b hb (loc a t) = loc b (mapA a f b hb t) :=
  IsLocalization.Away.lift_eq _ _ _

lemma mapD_base (r : R) : mapD a f b hb (base a r) = base b (f r) := by
  rw [base, RingHom.comp_apply, mapD_loc, mapA_base]
  rfl

lemma mapD_invert : (mapD a f b hb).comp (invert a) =
    (invert b).comp (mapA a f b hb) := by
  have hx : mapD a f b hb (invert a (x a)) = invert b (x b) := by
    apply (uX b).isUnit.mul_left_inj.mp
    have h := congrArg (mapD a f b hb) (invert_x a)
    rw [map_mul, mapD_loc, mapA_x, mapD_base, hb] at h
    exact h.trans (invert_x b).symm
  apply hom_ext
  · intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, invert_base, mapD_base, mapA_base, invert_base]
  · rw [RingHom.comp_apply, RingHom.comp_apply, mapA_x, hx]
  · rw [RingHom.comp_apply, RingHom.comp_apply, mapA_y]
    apply (uX b).isUnit.mul_left_inj.mp
    have h := congrArg (mapD a f b hb) (invert_y a)
    rw [map_mul, map_mul, mapD_loc, mapD_loc, mapA_x, mapA_y, hx] at h
    exact h.trans (invert_y b).symm

variable (ha : IsUnit a) (hu : IsUnit b)

lemma left_map :
    Spec.map (CommRingCat.ofHom (mapD a f b hb)) ≫ left a =
    left b ≫ Spec.map (CommRingCat.ofHom (mapA a f b hb)) := by
  rw [left, left, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) (RingHom.ext (mapD_loc a f b hb))

lemma right_map :
    Spec.map (CommRingCat.ofHom (mapD a f b hb)) ≫ right a ha =
    right b hu ≫ Spec.map (CommRingCat.ofHom (mapA a f b hb)) := by
  rw [right_eq, right_eq, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, mapD_invert]

lemma preimage_overlap :
    Spec.map (CommRingCat.ofHom (mapA a f b hb)) ⁻¹ᵁ (left a).opensRange =
      (left b).opensRange := by
  rw [show (left a).opensRange = (Spec (.of (A a))).basicOpen (sec (x a)) from
        (Scheme.Hom.opensRange_localizationAway (R := .of (A a)) _).trans
          (basicOpen_eq_of_affine _).symm,
      Scheme.preimage_basicOpen_top, sec_map, mapA_x, sec, basicOpen_eq_of_affine]
  exact (Scheme.Hom.opensRange_localizationAway (R := .of (A b)) _).symm

def mapCurve (hb : f a = b) (ha : IsUnit a) (hu : IsUnit b) : curve b hu ⟶ curve a ha :=
  pushout.map _ _ _ _ _ _ _ (left_map a f b hb) (right_map a f b hb ha hu)

/-- Both affine charts, including their gluing, commute with base change. -/
theorem curve_pullback :
    IsPullback (mapCurve a f b hb ha hu) (projection b hu) (projection a ha)
      (Spec.map (CommRingCat.ofHom f)) := by
  let α := Spec.map (CommRingCat.ofHom (mapA a f b hb))
  let γ := Spec.map (CommRingCat.ofHom (mapD a f b hb))
  have hl : IsPullback γ (left b) (left a) α :=
    IsOpenImmersion.isPullback _ _ _ _ (left_map a f b hb).symm (preimage_overlap a f b hb)
  have hr : IsPullback γ (right b hu) (right a ha) α := by
    apply IsOpenImmersion.isPullback _ _ _ _ (right_map a f b hb ha hu).symm
    unfold right
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso]
    exact preimage_overlap a f b hb
  have h₁ := isPullback_pushout_map_inl_of_isPullback _ _ _ _ α α γ hl.w hr.w hr
  have h₂ := isPullback_pushout_map_inr_of_isPullback _ _ _ _ α α γ hl.w hr.w hl
  have H := chart_pullback a f b hb
  refine isPullback_of_opensRange_sup_eq_top ?_ _ _
    (opensRange_pushout_inl_sup_opensRange_pushout_inr _ _) h₁ h₂ ?_ ?_
  · apply pushout.hom_ext
    · change pushout.inl _ _ ≫ pushout.desc _ _ _ ≫ _ = _
      rw [pushout.inl_desc_assoc, Category.assoc, projection, projection, pushout.inl_desc,
        pushout.inl_desc_assoc]
      exact H.w
    · change pushout.inr _ _ ≫ pushout.desc _ _ _ ≫ _ = _
      rw [pushout.inr_desc_assoc, Category.assoc, projection, projection, pushout.inr_desc,
        pushout.inr_desc_assoc]
      exact H.w
  · rw [projection, projection, pushout.inl_desc, pushout.inl_desc]
    exact H
  · rw [projection, projection, pushout.inr_desc, pushout.inr_desc]
    exact H

end BaseChange

section Connected

variable {K : Type u} [Field K] (b : K) (hu : IsUnit b)

theorem connected_curve : ConnectedSpace (curve b hu) := by
  let ψ := lift b (RingHom.id K) 1 0 (by simp)
  have hx : IsUnit (ψ (x b)) := by simp [ψ]
  let z := Spec.map (CommRingCat.ofHom
    (IsLocalization.Away.lift (S := D b) (x b) hx)) (default : Spec (.of K))
  rw [connectedSpace_iff_univ,
    ← range_pushout_inl_union_range_pushout_inr (left b) (right b hu)]
  refine IsConnected.union ?_ (isConnected_range (Scheme.Hom.continuous _))
    (isConnected_range (Scheme.Hom.continuous _))
  exact ⟨_, ⟨left b z, rfl⟩, ⟨right b hu z,
    ((pushout_inl_eq_inr_iff _ _ _ _).mpr ⟨z, rfl, rfl⟩).symm⟩⟩

instance geom_connected (ha : IsUnit a) : GeometricallyConnected (projection a ha) := by
  constructor
  rw [geometrically_iff_of_commRing]
  intro L _ _ Z fst snd h
  have h' := curve_pullback a (algebraMap R L) _ rfl ha (ha.map _)
  have := connected_curve (algebraMap R L a) (ha.map _)
  let e := h'.isoPullback ≪≫ h.isoPullback.symm
  exact e.hom.homeomorph.surjective.connectedSpace e.hom.continuous

end Connected

end Chart

section Family

variable (k₀ : Type u) [Field k₀]

/-- The Legendre family, with finite chart `y² = x(x - 1)(x - λ)`. -/
def legendreFamily : Scheme.{u} :=
  Chart.curve (parameter k₀) (isUnit_parameter k₀)

/-- Forget the point of the cubic, retaining its parameter. -/
def legendreProj : legendreFamily k₀ ⟶ legendreBase k₀ :=
  Chart.projection (parameter k₀) (isUnit_parameter k₀) ≫ (legendreBase k₀).isoSpec.inv

instance : (legendreFamily k₀).Over (Spec (.of k₀)) :=
  ⟨legendreProj k₀ ≫ legendreBase k₀ ↘ Spec (.of k₀)⟩

instance : (legendreProj k₀).IsOver (Spec (.of k₀)) := ⟨rfl⟩

instance isProper_legendreProj : IsProper (legendreProj k₀) := by
  exact MorphismProperty.comp_mem (@IsProper)
    (Chart.projection (parameter k₀) (isUnit_parameter k₀))
    (legendreBase k₀).isoSpec.inv inferInstance inferInstance

instance smoothOfRelativeDimension_legendreProj [Fact (ringChar k₀ ≠ 2)] :
    SmoothOfRelativeDimension 1 (legendreProj k₀) := by
  have := Chart.smooth_projection (parameter k₀) (isUnit_parameter k₀)
    (isUnit_two k₀) (isUnit_parameter_sub_one k₀)
  exact smoothOfRelativeDimension_comp (n := 1) (m := 0)
    (Chart.projection (parameter k₀) (isUnit_parameter k₀)) (legendreBase k₀).isoSpec.inv

variable [Finite k₀] (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

/-- The Legendre Weil sheaf `R¹π_* ℚ̄_ℓ`. -/
def legendreSheaf : WeilSheaf k₀ l (legendreBase k₀) :=
  (WeilSheaf.higherLowerStar (legendreProj k₀) 1).obj
    (WeilSheaf.adicConstant k₀ l (legendreFamily k₀))

variable [Fact (ringChar k₀ ≠ 2)]

theorem isLisse_legendreSheaf : (legendreSheaf k₀ l).IsLisse :=
  WeilSheaf.isLisse_higherLowerStar_of_smooth_of_isProper (legendreProj k₀)
    (hs := SmoothOfRelativeDimension.smooth 1 _) (WeilSheaf.isLisse_adicConstant k₀ l _) 1

theorem isPunctuallyPureOfWeight_legendreSheaf (ι : PadicAlgCl l →+* ℂ) :
    (legendreSheaf k₀ l).IsPunctuallyPureOfWeight ι 1 := by
  have h := WeilSheaf.smooth_proper_relative_purity (ι := ι) (legendreProj k₀) 1
    (WeilSheaf.isLisse_adicConstant k₀ l (legendreFamily k₀))
    WeilSheaf.isPunctuallyPureOfWeight_adicConstant 1
  simpa only [Nat.cast_one, zero_add, legendreSheaf] using h.2.2

end Family

section Fiber

variable {k₀ : Type u} [Field k₀] (a : k₀) (h₀ : a ≠ 0) (h₁ : a ≠ 1)

/-- The rational section of the base with parameter `a`. -/
def baseSection (h₀ : a ≠ 0) (h₁ : a ≠ 1) : Spec (.of k₀) ⟶ legendreBase k₀ :=
  ((puncturedAffineLinePointsEquiv k₀ (punctures k₀) k₀).symm
    ⟨a, by simp [punctures, h₀, h₁]⟩).val

instance : (baseSection a h₀ h₁).IsOver (Spec (.of k₀)) := by
  constructor
  have h := ((puncturedAffineLinePointsEquiv k₀ (punctures k₀) k₀).symm
    ⟨a, by simp [punctures, h₀, h₁]⟩).property
  exact h.trans (Spec.map_id _)

lemma section_parameter :
    (Scheme.ΓSpecIso (.of k₀)).hom.hom
      ((baseSection a h₀ h₁).appTop (parameter k₀)) = a := by
  exact congrArg Subtype.val ((puncturedAffineLinePointsEquiv k₀ (punctures k₀) k₀).apply_symm_apply
    ⟨a, by simp [punctures, h₀, h₁]⟩)

/-- Evaluation of the base ring at a rational parameter. -/
def evalBase (h₀ : a ≠ 0) (h₁ : a ≠ 1) : Γ(legendreBase k₀, ⊤) →+* k₀ :=
  (Scheme.ΓSpecIso (.of k₀)).hom.hom.comp (baseSection a h₀ h₁).appTop.hom

lemma spec_evalBase :
    Spec.map (CommRingCat.ofHom (evalBase a h₀ h₁)) ≫ (legendreBase k₀).isoSpec.inv =
      baseSection a h₀ h₁ := by
  rw [Iso.comp_inv_eq, Scheme.isoSpec_hom, Scheme.toSpecΓ_naturality,
    ← Scheme.isoSpec_hom, Scheme.isoSpec_Spec_hom, ← Spec.map_comp]
  rfl

/-- The specialized smooth projective model, with its own two affine charts. -/
def legendreFiber (h₀ : a ≠ 0) : Scheme.{u} := Chart.curve a (isUnit_iff_ne_zero.mpr h₀)

instance : (legendreFiber a h₀).Over (Spec (.of k₀)) :=
  ⟨Chart.projection a (isUnit_iff_ne_zero.mpr h₀)⟩

instance : IsProper (legendreFiber a h₀ ↘ Spec (.of k₀)) :=
  Chart.proper_projection a _

instance : GeometricallyConnected (legendreFiber a h₀ ↘ Spec (.of k₀)) :=
  Chart.geom_connected a _

def fiberIncl (h₀ : a ≠ 0) (h₁ : a ≠ 1) : legendreFiber a h₀ ⟶ legendreFamily k₀ :=
  Chart.mapCurve (parameter k₀) (evalBase a h₀ h₁) a (section_parameter a h₀ h₁)
    (isUnit_parameter k₀) (isUnit_iff_ne_zero.mpr h₀)

/-- The actual cartesian square for the fiber over the rational parameter. -/
theorem isPullback_legendreFiber :
    IsPullback (fiberIncl a h₀ h₁) (legendreFiber a h₀ ↘ Spec (.of k₀))
      (legendreProj k₀) (baseSection a h₀ h₁) := by
  have h := Chart.curve_pullback (parameter k₀) (evalBase a h₀ h₁) a
    (section_parameter a h₀ h₁) (isUnit_parameter k₀) (isUnit_iff_ne_zero.mpr h₀)
  refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (legendreBase k₀).isoSpec.symm
    ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (spec_evalBase a h₀ h₁).trans (Category.id_comp _).symm

instance : (fiberIncl a h₀ h₁).IsOver (Spec (.of k₀)) := by
  constructor
  change fiberIncl a h₀ h₁ ≫ legendreProj k₀ ≫ legendreBase k₀ ↘ Spec (.of k₀) = _
  rw [← Category.assoc, (isPullback_legendreFiber a h₀ h₁).w, Category.assoc, comp_over]
  exact Category.comp_id _

include h₁ in
theorem smooth_legendreFiber [Fact (ringChar k₀ ≠ 2)] :
    SmoothOfRelativeDimension 1 (legendreFiber a h₀ ↘ Spec (.of k₀)) :=
  MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
    (isPullback_legendreFiber a h₀ h₁) (smoothOfRelativeDimension_legendreProj k₀)

end Fiber

namespace Chart

section Points

variable {k : Type u} [Field k] (a : k) (K : Type u) [Field K] [Algebra k K]

/-- Affine solutions, organized by their abscissas. -/
abbrev Solutions := Σ t : K, {s : K // s ^ 2 = t * (t - 1) * (t - algebraMap k K a)}

def point (p : Solutions a K) : Spec (.of K) ⟶ Spec (.of (A a)) :=
  Spec.map (CommRingCat.ofHom (lift a (algebraMap k K) p.1 p.2.val p.2.property))

lemma point_over (p : Solutions a K) :
    point a K p ≫ proj a = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
  rw [point, proj, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, lift_base]

lemma point_injective : Function.Injective (point a K) := by
  rintro ⟨s, t, ht⟩ ⟨s', t', ht'⟩ h
  have e := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have hx := DFunLike.congr_fun e (x a)
  have hy := DFunLike.congr_fun e (y a)
  simp only [CommRingCat.hom_ofHom, lift_x, lift_y] at hx hy
  subst s'
  subst t'
  rfl

lemma point_surjective (g : Spec (.of K) ⟶ Spec (.of (A a)))
    (h : g ≫ proj a = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    ∃ p, point a K p = g := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective g
  rw [proj, ← Spec.map_comp] at h
  have he := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have hb (r : k) : f.hom (algebraMap k (A a) r) = algebraMap k K r :=
    DFunLike.congr_fun he r
  have hp : f.hom (y a) ^ 2 =
      f.hom (x a) * (f.hom (x a) - 1) * (f.hom (x a) - algebraMap k K a) := by
    rw [← map_pow, equation, map_mul, map_mul, map_sub, map_sub, map_one, hb]
  refine ⟨⟨f.hom (x a), f.hom (y a), hp⟩, ?_⟩
  unfold point
  congr 1
  apply CommRingCat.hom_ext
  rw [CommRingCat.hom_ofHom]
  apply hom_ext
  · intro r
    rw [lift_base, hb]
  · rw [lift_x]
  · rw [lift_y]

def origin : Solutions a K := ⟨0, 0, by simp⟩

lemma point_in_overlap (p : Solutions a K) :
    point a K p default ∈ (left a).opensRange ↔ p.1 ≠ 0 := by
  rw [show (left a).opensRange = PrimeSpectrum.basicOpen (x a) from
    Scheme.Hom.opensRange_localizationAway (R := .of (A a)) _]
  refine (PrimeSpectrum.mem_basicOpen (x a) (point a K p default)).trans ?_
  change lift a (algebraMap k K) p.1 p.2.val p.2.property (x a) ∉
    PrimeSpectrum.asIdeal (R := K) (default : Spec (.of K)) ↔ _
  let z : PrimeSpectrum K := (default : Spec (.of K))
  have hz : z.asIdeal = ⊥ := Ideal.eq_bot_of_prime z.asIdeal
  change _ ∉ z.asIdeal ↔ _
  rw [lift_x, hz, Ideal.mem_bot]

variable (ha : IsUnit a)

abbrev first := pushout.inl (left a) (right a ha)
abbrev second := pushout.inr (left a) (right a ha)

lemma second_in_first (p : Solutions a K) :
    (point a K p ≫ second a ha) default ∈ (first a ha).opensRange ↔ p.1 ≠ 0 := by
  change point a K p default ∈ pushout.inr (left a) (right a ha) ⁻¹ᵁ
    (pushout.inl (left a) (right a ha)).opensRange ↔ _
  rw [preimage_opensRange_pushout_inl]
  change point a K p default ∈ ((switch a ha).hom ≫ left a).opensRange ↔ _
  rw [Scheme.Hom.opensRange_comp_of_isIso, point_in_overlap]

lemma infinity_outside :
    (point a K (origin a K) ≫ second a ha) default ∉ (first a ha).opensRange :=
  fun h ↦ (second_in_first a K ha _).mp h rfl

def projectPoint : Option (Solutions a K) → (projection a ha).fieldPoints K
  | none => ⟨point a K (origin a K) ≫ second a ha, by
      rw [Category.assoc, second, projection, pushout.inr_desc, point_over]⟩
  | some p => ⟨point a K p ≫ first a ha, by
      rw [Category.assoc, first, projection, pushout.inl_desc, point_over]⟩

lemma projectPoint_injective : Function.Injective (projectPoint a K ha) := by
  have h (p : Solutions a K) : projectPoint a K ha none ≠ projectPoint a K ha (some p) := by
    intro he
    apply infinity_outside a K ha
    change (projectPoint a K ha none).val default ∈ _
    rw [he]
    exact ⟨point a K p default, rfl⟩
  rintro (_ | p) (_ | q) he
  · rfl
  · exact (h q he).elim
  · exact (h p he.symm).elim
  · exact congrArg some (point_injective a K ((cancel_mono (first a ha)).mp
      (congrArg Subtype.val he)))

lemma projectPoint_surjective : Function.Surjective (projectPoint a K ha) := by
  rintro ⟨g, hg⟩
  by_cases h : g default ∈ (first a ha).opensRange
  · have hr : Set.range g ⊆ Set.range (first a ha) := by
      rintro _ ⟨p, rfl⟩
      rwa [Unique.eq_default p]
    let f := IsOpenImmersion.lift _ _ hr
    have hf : f ≫ first a ha = g := IsOpenImmersion.lift_fac _ _ hr
    have he : first a ha ≫ projection a ha = proj a := pushout.inl_desc _ _ _
    obtain ⟨p, hp⟩ := point_surjective a K f (by rw [← he, ← Category.assoc, hf, hg])
    refine ⟨some p, Subtype.ext ?_⟩
    exact (congrArg (· ≫ first a ha) hp).trans hf
  · have hr : Set.range g ⊆ Set.range (second a ha) := by
      rintro _ ⟨p, rfl⟩
      rw [Unique.eq_default p]
      exact (Set.eq_univ_iff_forall.mp
        (range_pushout_inl_union_range_pushout_inr (left a) (right a ha)) _).resolve_left h
    let f := IsOpenImmersion.lift _ _ hr
    have hf : f ≫ second a ha = g := IsOpenImmersion.lift_fac _ _ hr
    have he : second a ha ≫ projection a ha = proj a := pushout.inr_desc _ _ _
    obtain ⟨⟨s, t, ht⟩, hp⟩ := point_surjective a K f (by rw [← he, ← Category.assoc, hf, hg])
    rw [← hp] at hf
    rw [← hf, second_in_first, not_ne_iff] at h
    change s = 0 at h
    subst s
    simp only [zero_mul, sq_eq_zero_iff] at ht
    subst t
    exact ⟨none, Subtype.ext hf⟩

/-- The projective points are the affine solutions and exactly one point at infinity. -/
def pointsEquiv : Option (Solutions a K) ≃ (projection a ha).fieldPoints K :=
  Equiv.ofBijective _ ⟨projectPoint_injective a K ha, projectPoint_surjective a K ha⟩

theorem card_points [Fintype K] [DecidableEq K] (h₂ : ringChar K ≠ 2) :
    (Nat.card ((projection a ha).fieldPoints K) : ℤ) =
      Fintype.card K + 1 + ∑ t : K, quadraticChar K (t * (t - 1) * (t - algebraMap k K a)) := by
  rw [← Nat.card_congr (pointsEquiv a K ha), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_sigma, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  have h (v : K) : (Fintype.card {s : K // s ^ 2 = v} : ℤ) = quadraticChar K v + 1 := by
    simpa only [Set.toFinset_card] using! quadraticChar_card_sqrts h₂ v
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

end Points

end Chart

section Count

variable {k₀ : Type u} [Field k₀] (a : k₀) (h₀ : a ≠ 0)

/-- The field-valued points of the fiber in affine coordinates, with infinity adjoined. -/
def legendreFiberPointsEquiv (K : Type u) [Field K] [Algebra k₀ K] :
    Option (Chart.Solutions a K) ≃ (legendreFiber a h₀ ↘ Spec (.of k₀)).fieldPoints K :=
  Chart.pointsEquiv a K (isUnit_iff_ne_zero.mpr h₀)

theorem card_legendreFiberPoints [Fintype k₀] [DecidableEq k₀] [Fact (ringChar k₀ ≠ 2)] :
    (Nat.card ((legendreFiber a h₀ ↘ Spec (.of k₀)).fieldPoints k₀) : ℤ) =
      Fintype.card k₀ + 1 + ∑ t : k₀, quadraticChar k₀ (t * (t - 1) * (t - a)) :=
  Chart.card_points a k₀ (isUnit_iff_ne_zero.mpr h₀) Fact.out

end Count

section Trace

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime]
  [Fact (ringChar k₀ ≠ l)] (a : k₀) (h₀ : a ≠ 0) (h₁ : a ≠ 1)

/-- The unique extension-valued point of the ground field. -/
def specPoint (k₀ : Type u) [Field k₀] [Finite k₀] (m : ℕ) :
    (Spec (.of k₀) ↘ Spec (.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ m) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap k₀ _)), Category.comp_id _⟩

/-- A rational parameter viewed over the extension of degree `m`. -/
def extensionPoint (h₀ : a ≠ 0) (h₁ : a ≠ 1) (m : ℕ) :=
  (baseSection a h₀ h₁).mapFieldPoints _ (specPoint k₀ m)

theorem extensionPoint_one : extensionPoint a h₀ h₁ 1 = legendreBasePoint k₀ a h₀ h₁ := by
  let K := FiniteField.galoisExtension k₀ 1
  apply (puncturedAffineLinePointsEquiv k₀ (punctures k₀) K).injective
  apply Subtype.ext
  let i := puncturedAffineLineIncl k₀ (punctures k₀)
  change AffineSpace.fieldPointsEquiv k₀ K
      (i.mapFieldPoints K (extensionPoint a h₀ h₁ 1)) =
    AffineSpace.fieldPointsEquiv k₀ K (i.mapFieldPoints K (legendreBasePoint k₀ a h₀ h₁))
  rw [legendreBasePoint, fieldPointsEquiv_puncturedAffineLinePoint,
    AffineSpace.fieldPointsEquiv_apply, Scheme.Hom.mapFieldPoints_coe,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  change (Scheme.ΓSpecIso (.of K)).hom.hom
    ((Spec.map (CommRingCat.ofHom (algebraMap k₀ K)) ≫ baseSection a h₀ h₁).appTop
      (parameter k₀)) = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
  exact congrArg (algebraMap k₀ K) (section_parameter a h₀ h₁)

section Comparison

variable {X Y C : Scheme.{u}} [X.Over (Spec (.of k₀))] [Y.Over (Spec (.of k₀))]
  [C.Over (Spec (.of k₀))] [IsProper (C ↘ Spec (.of k₀))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k₀))] [QuasiCompact (Y ↘ Spec (.of k₀))]
  (π : X ⟶ Y) [π.IsOver (Spec (.of k₀))] [IsProper π]
  (j : C ⟶ X) [j.IsOver (Spec (.of k₀))]
  (s : Spec (.of k₀) ⟶ Y) [s.IsOver (Spec (.of k₀))]

/-- Proper base change of the first direct image of a constant Weil sheaf. -/
theorem constant_baseChange (h : IsPullback j (C ↘ Spec (.of k₀)) π s) :
    Nonempty ((WeilSheaf.upperStar s).obj
        ((WeilSheaf.higherLowerStar π 1).obj (WeilSheaf.adicConstant k₀ l X)) ≅
      (WeilSheaf.higherLowerStar (C ↘ Spec (.of k₀)) 1).obj
        (WeilSheaf.adicConstant k₀ l C)) := by
  obtain ⟨e⟩ := WeilSheaf.nonempty_upperStar_higherLowerStar_iso_of_isProper
    (inferInstanceAs (IsProper π)) h (WeilSheaf.adicConstant k₀ l X) 1
  exact ⟨e ≪≫ (WeilSheaf.higherLowerStar (C ↘ Spec (.of k₀)) 1).mapIso
    (WeilSheaf.upperStarAdicConstantIso j)⟩

/-- The trace on a rational fiber is the trace on its geometric first cohomology. -/
theorem trace_baseChange (h : IsPullback j (C ↘ Spec (.of k₀)) π s)
    {m : ℕ} (hm : 1 ≤ m) :
    ((WeilSheaf.higherLowerStar π 1).obj (WeilSheaf.adicConstant k₀ l X)).traceFunction m
      (s.mapFieldPoints _ (specPoint k₀ m)) =
    LinearMap.trace (PadicAlgCl l) _
      (((WeilSheaf.adicConstant k₀ l C).cohomology 1).frobeniusEnd ^ m) := by
  obtain ⟨e⟩ := constant_baseChange (l := l) π j s h
  obtain ⟨E⟩ := WeilSheaf.nonempty_equiv_cohomology_globalSections_higherLowerStar
    (C ↘ Spec (.of k₀)) (WeilSheaf.adicConstant k₀ l C) 1
  rw [← WeilSheaf.traceFunction_upperStar, WeilSheaf.traceFunction_congr e,
    WeilSheaf.traceFunction_spec_eq_trace_globalSections _ _ hm]
  exact E.trace_frobeniusEnd_pow m

end Comparison

theorem traceFunction_eq_trace_cohomology {m : ℕ} (hm : 1 ≤ m) :
    (legendreSheaf k₀ l).traceFunction m (extensionPoint a h₀ h₁ m) =
      LinearMap.trace (PadicAlgCl l) _
        (((WeilSheaf.adicConstant k₀ l (legendreFiber a h₀)).cohomology 1).frobeniusEnd ^ m) := by
  exact trace_baseChange (l := l) (legendreProj k₀) (fiberIncl a h₀ h₁) (baseSection a h₀ h₁)
    (isPullback_legendreFiber a h₀ h₁) hm

variable [Fact (ringChar k₀ ≠ 2)]

/-- Grothendieck–Lefschetz with the two endpoint traces evaluated. -/
theorem traceFunction_eq_card_sub_pointCount {m : ℕ} (hm : 1 ≤ m) :
    (legendreSheaf k₀ l).traceFunction m (extensionPoint a h₀ h₁ m) =
      (Nat.card k₀ : PadicAlgCl l) ^ m + 1 -
        (legendreFiber a h₀ ↘ Spec (.of k₀)).pointCount m := by
  have := smooth_legendreFiber a h₀ h₁
  rw [traceFunction_eq_trace_cohomology a h₀ h₁ hm,
    Scheme.pointCount_eq_one_sub_trace_add_of_curve (C := legendreFiber a h₀) hm]
  ring

end Trace

section Formula

variable {k₀ : Type u} [Field k₀] [Fact (ringChar k₀ ≠ 2)] {l : ℕ} [Fact l.Prime]
  [Fact (ringChar k₀ ≠ l)] (a : k₀) (h₀ : a ≠ 0) (h₁ : a ≠ 1)

private lemma cast_count {K : Type u} [Field K] [Fintype K] [DecidableEq K] (b : K)
    (N : ℕ) (h : (N : ℤ) = Fintype.card K + 1 +
      ∑ t : K, quadraticChar K (t * (t - 1) * (t - b))) :
    (Nat.card K : PadicAlgCl l) + 1 - N =
      -∑ t : K, (quadraticChar K (t * (t - 1) * (t - b)) : PadicAlgCl l) := by
  have he := congrArg (Int.cast : ℤ → PadicAlgCl l) h
  push_cast at he
  rw [Nat.card_eq_fintype_card, he]
  ring

/-- The trace at a rational parameter over every positive degree extension. -/
theorem traceFunction_legendreSheaf_extension [Finite k₀] {m : ℕ} (hm : 1 ≤ m)
    [Fintype (FiniteField.galoisExtension k₀ m)]
    [DecidableEq (FiniteField.galoisExtension k₀ m)] :
    (legendreSheaf k₀ l).traceFunction m (extensionPoint a h₀ h₁ m) =
      -∑ t : FiniteField.galoisExtension k₀ m,
        (quadraticChar _ (t * (t - 1) * (t - algebraMap k₀ _ a)) : PadicAlgCl l) := by
  let K := FiniteField.galoisExtension k₀ m
  have h₂ : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq k₀ K]; exact Fact.out
  rw [traceFunction_eq_card_sub_pointCount a h₀ h₁ hm, ← Nat.cast_pow,
    ← FiniteField.nat_card_galoisExtension k₀ m (by omega)]
  exact cast_count (algebraMap k₀ K a) _ (Chart.card_points a K (isUnit_iff_ne_zero.mpr h₀) h₂)

variable [Fintype k₀] [DecidableEq k₀]

/-- The Legendre trace is the negative of the cubic character sum. -/
theorem traceFunction_legendreSheaf :
    (legendreSheaf k₀ l).traceFunction 1 (legendreBasePoint k₀ a h₀ h₁) =
      -∑ t : k₀, (quadraticChar k₀ (t * (t - 1) * (t - a)) : PadicAlgCl l) := by
  let e : k₀ ≃ₐ[k₀] FiniteField.galoisExtension k₀ 1 :=
    AlgEquiv.ofBijective (Algebra.ofId _ _)
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
        (FiniteField.finrank_galoisExtension k₀ 1 one_ne_zero))
  rw [← extensionPoint_one, traceFunction_eq_card_sub_pointCount a h₀ h₁ le_rfl, pow_one,
    Scheme.Hom.pointCount,
    ← Nat.card_congr ((legendreFiber a h₀ ↘ Spec (.of k₀)).fieldPointsCongr e)]
  exact cast_count a _ (card_legendreFiberPoints a h₀)

/-- Under any complex embedding, the same integer sum gives the trace. -/
theorem map_traceFunction_legendreSheaf (ι : PadicAlgCl l →+* ℂ) :
    ι ((legendreSheaf k₀ l).traceFunction 1 (legendreBasePoint k₀ a h₀ h₁)) =
      -∑ t : k₀, (quadraticChar k₀ (t * (t - 1) * (t - a)) : ℂ) := by
  rw [traceFunction_legendreSheaf, map_neg, map_sum]
  simp only [map_intCast]

end Formula

namespace Chart.Plane

/-!
## The plane cubic

On the second chart put `s = a/x`, `t = a*y/x²` and `B = (s-1)(s-a)`.
Where `B` is a unit we have the standard chart `Y = 1`, with
`u = X/Y = t/B` and `v = Z/Y = su/a`.
Its equation is `v = u(u-v)(u-av)`. The inverse is `s = a(u-v)(u-av)`, `t = uB`.
-/

variable {R : Type u} [CommRing R] (a : R) (ha : IsUnit a)

def factor : A a := (x a - 1) * (x a - algebraMap R (A a) a)

abbrev T := Localization.Away (factor a)

abbrev j := algebraMap (A a) (T a)

def s := j a (x a)
def t := j a (y a)
def b := j a (factor a)
def d := algebraMap R (T a) a
def di (ha : IsUnit a) := algebraMap R (T a) (↑ha.unit⁻¹)

lemma d_mul_di : d a * di a ha = 1 := by
  rw [d, di, ← map_mul, show a * ↑ha.unit⁻¹ = 1 from ha.unit.val_inv, map_one]

lemma b_eq : b a = (s a - 1) * (s a - d a) := by
  change j a ((x a - 1) * (x a - algebraMap R (A a) a)) = _
  rw [map_mul, map_sub, map_sub, map_one]
  rfl

lemma unit_b : IsUnit (b a) := IsLocalization.Away.algebraMap_isUnit (factor a)

lemma t_sq : t a ^ 2 = s a * b a := by
  rw [t, ← map_pow, equation, mul_assoc, map_mul]
  rfl

def uCoord := t a * ↑(unit_b a).unit⁻¹

def vCoord (ha : IsUnit a) := uCoord a * s a * di a ha

lemma u_mul_b : uCoord a * b a = t a := by
  rw [uCoord, mul_assoc, show (↑(unit_b a).unit⁻¹ : T a) * b a = 1 from
    (unit_b a).unit.inv_val, mul_one]

lemma s_eq : s a = uCoord a ^ 2 * b a := by
  apply (unit_b a).mul_left_inj.mp
  rw [← t_sq, ← u_mul_b, mul_pow]
  ring

lemma d_mul_v : d a * vCoord a ha = uCoord a * s a := by
  rw [vCoord, mul_left_comm, d_mul_di, mul_one]

lemma s_eq_coords :
    s a = d a * (uCoord a - vCoord a ha) * (uCoord a - d a * vCoord a ha) := by
  calc
    s a = uCoord a ^ 2 * ((s a - 1) * (s a - d a)) := (s_eq a).trans (by rw [b_eq])
    _ = _ := by
      rw [d_mul_v, mul_sub (d a), d_mul_v]
      ring

theorem equation_Y :
    vCoord a ha = uCoord a * (uCoord a - vCoord a ha) * (uCoord a - d a * vCoord a ha) := by
  apply (ha.map (algebraMap R (T a))).mul_right_inj.mp
  change d a * _ = d a * _
  nth_rw 1 [d_mul_v]
  rw [s_eq_coords a ha]
  ring

/-- The affine chart at infinity represents exactly the solutions of the dehomogenized
cubic, including over rings with nilpotents. -/
theorem existsUnique_lift_Y {S : Type u} [CommRing S] (f : R →+* S) (p q : S)
    (hq : q = p * (p - q) * (p - f a * q)) :
    ∃! g : T a →+* S, (∀ r, g (algebraMap R (T a) r) = f r) ∧
      g (uCoord a) = p ∧ g (vCoord a ha) = q := by
  let w := f a * (p - q) * (p - f a * q)
  let B := (w - 1) * (w - f a)
  have hw : f a * q = p * w := by
    unfold w
    linear_combination f a * hq
  have he : w = p ^ 2 * B := by
    calc
      w = (f a * p - f a * q) * (p - f a * q) := by rw [← mul_sub]
      _ = _ := by rw [hw]; unfold B; ring
  have hB : IsUnit B := by
    apply isUnit_of_mul_isUnit_left (y := 1 - p ^ 2 * (w - 1 - f a))
    have e : B * (1 - p ^ 2 * (w - 1 - f a)) = f a := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_comm B, ← he]
      unfold B
      ring
    rw [e]
    exact ha.map _
  have ht : (p * B) ^ 2 = w * (w - 1) * (w - f a) := by
    rw [mul_assoc w, mul_pow, sq B, ← mul_assoc, ← he]
  let F := lift a f w (p * B) ht
  have hF : F (factor a) = B := by
    simp only [F, factor, map_mul, map_sub, lift_x, map_one, lift_base, B]
  let g := IsLocalization.Away.lift (S := T a) (factor a) (hF.symm ▸ hB : IsUnit (F (factor a)))
  have hj (z) : g (j a z) = F z := IsLocalization.Away.lift_eq _ _ _
  have hb (r) : g (algebraMap R (T a) r) = f r :=
    (hj (algebraMap R (A a) r)).trans (lift_base _ _ _ _ _ _)
  have hu : g (uCoord a) = p := by
    apply hB.mul_left_inj.mp
    rw [← hF, ← hj, ← map_mul, show j a (factor a) = b a from rfl, u_mul_b,
      t, hj, b, hj, hF]
    exact lift_y _ _ _ _ _
  have hv : g (vCoord a ha) = q := by
    apply (ha.map f).mul_right_inj.mp
    rw [← hb a, ← map_mul, show algebraMap R (T a) a = d a from rfl,
      d_mul_v, map_mul, hu, s, hj]
    change p * F (x a) = g (algebraMap R (T a) a) * q
    rw [hb, hw, show F (x a) = w from lift_x _ _ _ _ _]
  refine ⟨g, ⟨hb, hu, hv⟩, ?_⟩
  rintro G ⟨hG, hU, hV⟩
  have hs : G (s a) = g (s a) := by
    rw [s_eq_coords a ha]
    simp only [map_mul, map_sub, d, hG, hb, hU, hu, hV, hv]
  apply IsLocalization.ringHom_ext (Submonoid.powers (factor a))
  apply hom_ext
  · intro r
    exact (hG r).trans (hb r).symm
  · exact hs
  · change G (t a) = g (t a)
    rw [← u_mul_b, b_eq]
    simp only [map_mul, map_sub, map_one, hU, hu, hs, d, hG, hb]

lemma generated_Z (L : Subalgebra R (A a)) (hx : x a ∈ L) (hy : y a ∈ L) :
    L = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, hp⟩ := (toA_bijective a).surjective z
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
  rw [← hp]
  change toA a (mk a q) ∈ L
  rw [toA_mk]
  clear hp
  induction q using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.eval₂Hom_C]; exact L.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval₂Hom_X']
    apply L.mul_mem hp
    fin_cases i
    · exact hx
    · exact hy

lemma generated_Y (L : Subalgebra R (T a)) (hu : uCoord a ∈ L) (hv : vCoord a ha ∈ L) :
    L = ⊤ := by
  have hd : d a ∈ L := L.algebraMap_mem _
  have hs : s a ∈ L := by
    rw [s_eq_coords a ha]
    exact L.mul_mem (L.mul_mem hd (L.sub_mem hu hv)) (L.sub_mem hu (L.mul_mem hd hv))
  have hb : b a ∈ L := by
    rw [b_eq]
    exact L.mul_mem (L.sub_mem hs L.one_mem) (L.sub_mem hs hd)
  have ht : t a ∈ L := (u_mul_b a) ▸ L.mul_mem hu hb
  have hj (z : A a) : j a z ∈ L := by
    change z ∈ L.comap (IsScalarTower.toAlgHom R (A a) (T a))
    rw [generated_Z a (L.comap (IsScalarTower.toAlgHom R (A a) (T a))) hs ht]
    trivial
  let r := (1 - uCoord a ^ 2 * (s a - 1 - d a)) * di a ha
  have hr : r ∈ L :=
    L.mul_mem (L.sub_mem L.one_mem (L.mul_mem (L.pow_mem hu 2)
      (L.sub_mem (L.sub_mem hs L.one_mem) hd))) (L.algebraMap_mem _)
  have he : b a * r = 1 := by
    have e : b a * (1 - uCoord a ^ 2 * (s a - 1 - d a)) = d a := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_comm (b a), ← s_eq, b_eq]
      ring
    rw [show b a * r = _ from (mul_assoc _ _ _).symm, e, d_mul_di]
  rw [eq_top_iff]
  intro z _
  obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj (factor a) z
  have h : z = j a w * r ^ n := by
    change z * b a ^ n = j a w at hw
    rw [← hw, mul_assoc, ← mul_pow, he, one_pow, mul_one]
  exact h.symm ▸ L.mul_mem (hj w) (L.pow_mem hr _)

abbrev index := ULift.{u} (Fin 3)

abbrev plane (R : Type u) [CommRing R] := ℙ(index.{u}; Spec (.of R))

open ProjectiveSpace

abbrev coords {S : Type u} [CommRing S] (p q r : S) : index.{u} → Γ(Spec (.of S), ⊤) :=
  fun i ↦ sec (![p, q, r] i.down)

lemma normalized {S : Type u} [CommRing S] (w : index.{u} → S) (i : index.{u})
    (hi : w i = 1) :
    Ideal.span (Set.range (fun k ↦ sec (w k))) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    (by
      change IsUnit (sec (w i))
      rw [hi]
      exact isUnit_one.map (Scheme.ΓSpecIso (.of S)).inv.hom)

lemma immersion_normalized {S : Type u} [CommRing S] [Algebra R S] (w : index.{u} → S)
    (i : index.{u}) (hi : w i = 1)
    (hw : Algebra.adjoin R (Set.range (fun k : {k // k ≠ i} ↦ w k.val)) = ⊤) :
    IsImmersion (homOfSections (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (fun k ↦ sec (w k)) (normalized w i hi)) := by
  let B := Spec (.of R)
  let g := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let v := fun k : {k // k ≠ i} ↦ w k.val
  let F := AffineSpace.homOfVector g (fun k ↦ sec (v k))
  have hf : IsClosedImmersion F := AffineSpace.isClosedImmersion_homOfVector_SpecMap v hw
  have he : F ≫ homOfSections (𝔸({k // k ≠ i}; B) ↘ B)
      (coordOne B i) (span_range_coordOne B i) =
      homOfSections g (fun k ↦ sec (w k)) (normalized w i hi) := by
    rw [comp_homOfSections]
    refine homOfSections_congr (AffineSpace.homOfVector_over _ _) ?_
    funext k
    by_cases hk : k = i
    · subst k
      rw [coordOne_self, map_one, hi]
      exact (map_one (Scheme.ΓSpecIso (.of S)).inv.hom).symm
    · rw [coordOne_of_ne B i ⟨k, hk⟩]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
  rw [← he, homOfSections_coord_eq]
  infer_instance

def zMap : Spec (.of (A a)) ⟶ plane R :=
  homOfSections (proj a) (coords (x a) (y a) 1)
    (normalized (fun i ↦ ![x a, y a, 1] i.down) ⟨2⟩ rfl)

def yProj : Spec (.of (T a)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (T a)))

def yMap (ha : IsUnit a) : Spec (.of (T a)) ⟶ plane R :=
  homOfSections (yProj a) (coords (uCoord a) 1 (vCoord a ha))
    (normalized (fun i ↦ ![uCoord a, 1, vCoord a ha] i.down) ⟨1⟩ rfl)

instance : IsImmersion (zMap a) := by
  refine immersion_normalized (R := R) (fun i ↦ ![x a, y a, 1] i.down) ⟨2⟩ rfl ?_
  apply generated_Z
  · exact Algebra.subset_adjoin ⟨⟨⟨0⟩, by decide⟩, rfl⟩
  · exact Algebra.subset_adjoin ⟨⟨⟨1⟩, by decide⟩, rfl⟩

instance : IsImmersion (yMap a ha) := by
  refine immersion_normalized (R := R) (fun i ↦ ![uCoord a, 1, vCoord a ha] i.down) ⟨1⟩ rfl ?_
  apply generated_Y a ha
  · exact Algebra.subset_adjoin ⟨⟨⟨0⟩, by decide⟩, rfl⟩
  · exact Algebra.subset_adjoin ⟨⟨⟨2⟩, by decide⟩, rfl⟩

abbrev iZ := pushout.inl (left a) (right a ha)
abbrev iS := pushout.inr (left a) (right a ha)

def yIncl : Spec (.of (T a)) ⟶ Spec (.of (A a)) :=
  Spec.map (CommRingCat.ofHom (j a))

instance : IsOpenImmersion (yIncl a) := by unfold yIncl j; infer_instance

abbrev iY := yIncl a ≫ iS a ha

abbrev fstD := pullback.fst (right a ha) (yIncl a)
abbrev iy := pullback.snd (right a ha) (yIncl a)
abbrev iz := fstD a ha ≫ left a

lemma overlap : IsPullback (iz a ha) (iy a ha) (iZ a ha) (iY a ha) :=
  (IsPullback.of_hasPullback (right a ha) (yIncl a)).paste_horiz
    (IsOpenImmersion.isPullback_pushout (left a) (right a ha))

lemma yIncl_over : yIncl a ≫ proj a = yProj a := by
  rw [yIncl, proj, ← Spec.map_comp]
  rfl

lemma overlap_over : iz a ha ≫ proj a = iy a ha ≫ yProj a := by
  have h := congrArg (· ≫ projection a ha) (overlap a ha).w
  simp only [Category.assoc, iY, iZ, iS, projection, pushout.inl_desc,
    pushout.inr_desc, yIncl_over] at h
  exact h

lemma compatible {L : Type u} [CommRing L] (F : D a →+* L) (G : T a →+* L)
    (h : ∀ r, F (invert a r) = G (j a r)) :
    G (vCoord a ha) * F (loc a (x a)) = G (uCoord a) ∧
    G (vCoord a ha) * F (loc a (y a)) = 1 := by
  have hd : IsUnit (G (d a)) := (ha.map (algebraMap R (T a))).map G
  have he : F (base a a) = G (d a) :=
    (congrArg F (invert_base a a).symm).trans (h _)
  have hx : G (s a) * F (loc a (x a)) = G (d a) := by
    rw [s, ← h, ← map_mul, invert_x, he]
  have hy : G (t a) * F (loc a (x a)) = F (loc a (y a)) * G (s a) := by
    rw [s, t, ← h, ← h, ← map_mul, ← map_mul, invert_y]
  have ht : G (uCoord a) * G (t a) = G (s a) := by
    rw [← map_mul, ← u_mul_b, ← mul_assoc, ← sq, ← s_eq]
  constructor
  · apply hd.mul_right_inj.mp
    rw [← mul_assoc, ← map_mul, d_mul_v, map_mul, mul_assoc, hx, mul_comm]
  · apply hd.mul_right_inj.mp
    rw [← mul_assoc, ← map_mul, d_mul_v, map_mul, mul_assoc,
      mul_comm (G (s a)), ← hy, ← mul_assoc, ht, hx, mul_one]

def sections {L : Type u} [CommRing L] {X : Scheme.{u}} (g : X ⟶ Spec (.of L)) :
    L →+* Γ(X, ⊤) := g.appTop.hom.comp (Scheme.ΓSpecIso (.of L)).inv.hom

lemma sections_comp {L M : Type u} [CommRing L] [CommRing M] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of M)) (f : L →+* M) (z : L) :
    sections (g ≫ Spec.map (CommRingCat.ofHom f)) z = sections g (f z) := by
  change (g ≫ Spec.map (CommRingCat.ofHom f)).appTop (sec z) = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sec_map]
  rfl

lemma glue_plane : iz a ha ≫ zMap a = iy a ha ≫ yMap a ha := by
  let F := sections (fstD a ha)
  let G := sections (iy a ha)
  have h (r) : F (invert a r) = G (j a r) := by
    rw [show F (invert a r) = _ from (sections_comp (fstD a ha) (invert a) r).symm,
      ← right_eq a ha, fstD, pullback.condition]
    exact sections_comp (iy a ha) (j a) r
  obtain ⟨hx, hy⟩ := compatible a ha F G h
  have hv : IsUnit (G (vCoord a ha)) := isUnit_iff_exists_inv.mpr ⟨_, hy⟩
  rw [zMap, yMap, comp_homOfSections, comp_homOfSections]
  refine (homOfSections_eq_of_unit_mul _ hv.unit _ (s' := fun i ↦
    (iy a ha).appTop.hom (coords (uCoord a) 1 (vCoord a ha) i))
    (span_range_appTop_eq_top (iy a ha) (normalized (fun i ↦ ![uCoord a, 1, vCoord a ha] i.down)
      ⟨1⟩ rfl)) ?_).trans (homOfSections_congr (overlap_over a ha) rfl)
  rintro ⟨i⟩
  fin_cases i
  · change G (uCoord a) = G (vCoord a ha) * sections (iz a ha) (x a)
    rw [iz, left, sections_comp]
    exact hx.symm
  · change G 1 = G (vCoord a ha) * sections (iz a ha) (y a)
    rw [map_one, iz, left, sections_comp]
    exact hy.symm
  · change G (vCoord a ha) = G (vCoord a ha) * sections (iz a ha) 1
    rw [map_one, mul_one]

abbrev basic {S : Type u} [CommRing S] (r : S) : (Spec (.of S)).Opens :=
  PrimeSpectrum.basicOpen r

lemma left_range : (left a).opensRange = basic (x a) :=
  Scheme.Hom.opensRange_localizationAway (R := .of (A a)) (x a)

lemma right_range : (right a ha).opensRange = basic (x a) := by
  change ((switch a ha).hom ≫ left a).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, left_range]

lemma yIncl_range : (yIncl a).opensRange = basic (factor a) :=
  Scheme.Hom.opensRange_localizationAway (R := .of (A a)) (factor a)

lemma coverCharts (z : curve a ha) :
    z ∈ Set.range (iZ a ha) ∨ z ∈ Set.range (iY a ha) := by
  have hc := Set.eq_univ_iff_forall.mp
    (range_pushout_inl_union_range_pushout_inr (left a) (right a ha)) z
  rcases hc with h | ⟨p, rfl⟩
  · exact Or.inl h
  by_cases h : p ∈ basic (x a)
  · left
    change p ∈ iS a ha ⁻¹ᵁ (iZ a ha).opensRange
    rw [preimage_opensRange_pushout_inl, right_range]
    exact h
  right
  have hp : p ∈ (yIncl a).opensRange := by
    rw [yIncl_range]
    let q : PrimeSpectrum (A a) := p
    change ¬ x a ∉ q.asIdeal at h
    change factor a ∉ q.asIdeal
    intro hf
    have he : algebraMap R (A a) a =
        factor a - (x a - 1 - algebraMap R (A a) a) * x a := by
      rw [factor]
      ring
    have hu := ha.map (algebraMap R (A a))
    rw [he] at hu
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      (q.asIdeal.sub_mem hf (q.asIdeal.mul_mem_left _ (not_not.mp h))) hu)
  obtain ⟨w, rfl⟩ := hp
  exact ⟨w, rfl⟩

theorem atlas : IsPushout (iz a ha) (iy a ha) (iZ a ha) (iY a ha) := by
  have := Scheme.FiniteEtale.isIso_pushout_desc _ _ _ _ (overlap a ha) (coverCharts a ha)
  refine IsPushout.of_iso_pushout ⟨(overlap a ha).w⟩
    (asIso (pushout.desc _ _ (overlap a ha).w)).symm ?_ ?_
  · rw [Iso.symm_hom, Iso.comp_inv_eq, asIso_hom, pushout.inl_desc]
  · rw [Iso.symm_hom, Iso.comp_inv_eq, asIso_hom, pushout.inr_desc]

/-- The map to the projective plane specified by the two normalized triples. -/
def embed : curve a ha ⟶ plane R := (atlas a ha).desc _ _ (glue_plane a ha)

lemma embed_Z : iZ a ha ≫ embed a ha = zMap a := (atlas a ha).inl_desc _ _ _
lemma embed_Y : iY a ha ≫ embed a ha = yMap a ha := (atlas a ha).inr_desc _ _ _

lemma embed_over : embed a ha ≫ plane R ↘ Spec (.of R) = projection a ha := by
  apply (atlas a ha).hom_ext
  · rw [← Category.assoc, embed_Z, zMap, homOfSections_over]
    exact (pushout.inl_desc _ _ _).symm
  · rw [← Category.assoc, embed_Y, yMap, homOfSections_over, iY, Category.assoc,
      iS, projection, pushout.inr_desc, yIncl_over]

section Basic

variable {S U : Type u} [CommRing S] [CommRing U]

lemma pre_basic (f : S →+* U) (r : S) :
    Spec.map (CommRingCat.ofHom f) ⁻¹ᵁ basic r = basic (f r) := rfl

lemma basic_unit {r : S} (h : IsUnit r) : basic r = ⊤ := by
  change PrimeSpectrum.basicOpen r = ⊤
  apply top_unique
  intro p _
  exact fun hp ↦ p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp h)

lemma basic_sq (r : S) : basic (r ^ 2) = basic r :=
  PrimeSpectrum.basicOpen_pow _ _ (by decide)

lemma basic_mul (r v : S) : basic (r * v) = basic r ⊓ basic v :=
  PrimeSpectrum.basicOpen_mul _ _

end Basic

lemma basic_v : basic (vCoord a ha) = basic (s a) := by
  have h : basic (s a) = basic (uCoord a) := by
    conv_lhs => rw [s_eq]
    rw [basic_mul, basic_sq, basic_unit (unit_b a), inf_top_eq]
  have hd : IsUnit (di a ha) := (ha.unit⁻¹.isUnit).map (algebraMap R (T a))
  rw [vCoord, basic_mul, basic_mul, h, basic_unit hd, inf_idem, inf_top_eq]

lemma basic_y : basic (y a) ≤ basic (x a) := by
  rw [← basic_sq, equation, mul_assoc, basic_mul]
  exact inf_le_left

lemma left_y : left a ⁻¹ᵁ basic (y a) = right a ha ⁻¹ᵁ basic (factor a) := by
  rw [left, right_eq, pre_basic, pre_basic]
  have hx : IsUnit (loc a (x a)) := (uX a).isUnit
  have h := congrArg basic (invert_y a)
  rw [basic_mul, basic_mul, basic_unit hx, basic_unit (invert_unit a ha),
    inf_top_eq, inf_top_eq] at h
  have he : y a ^ 2 = x a * factor a := by rw [equation, mul_assoc, factor]
  rw [← h, ← basic_sq, ← map_pow, he, map_mul, basic_mul,
    basic_unit (invert_unit a ha), top_inf_eq]

lemma pre_ZY : iY a ha ⁻¹ᵁ (iZ a ha).opensRange = basic (vCoord a ha) := by
  rw [iY, Scheme.Hom.comp_preimage, preimage_opensRange_pushout_inl, right_range, basic_v]
  rfl

lemma pre_YZ : iZ a ha ⁻¹ᵁ (iY a ha).opensRange = basic (y a) := by
  have h : left a ⁻¹ᵁ (iZ a ha ⁻¹ᵁ (iY a ha).opensRange) = left a ⁻¹ᵁ basic (y a) := by
    rw [← Scheme.Hom.comp_preimage, pushout.condition, Scheme.Hom.comp_preimage,
      Scheme.Hom.opensRange_comp, Scheme.Hom.preimage_image_eq, yIncl_range, left_y a ha]
  have h₁ : iZ a ha ⁻¹ᵁ (iY a ha).opensRange ≤ (left a).opensRange := by
    rw [← preimage_opensRange_pushout_inr (left a) (right a ha)]
    rintro p ⟨w, hw⟩
    exact ⟨yIncl a w, hw⟩
  have h₂ : basic (y a) ≤ (left a).opensRange := by rw [left_range]; exact basic_y a
  apply le_antisymm
  · intro p hp
    obtain ⟨w, rfl⟩ := h₁ hp
    change w ∈ left a ⁻¹ᵁ basic (y a)
    rw [← h]
    exact hp
  · intro p hp
    obtain ⟨w, rfl⟩ := h₂ hp
    change w ∈ left a ⁻¹ᵁ (iZ a ha ⁻¹ᵁ (iY a ha).opensRange)
    rw [h]
    exact hp

lemma opens_ext {U V : (curve a ha).Opens}
    (hz : iZ a ha ⁻¹ᵁ U = iZ a ha ⁻¹ᵁ V) (hy : iY a ha ⁻¹ᵁ U = iY a ha ⁻¹ᵁ V) :
    U = V := by
  ext p
  rcases coverCharts a ha p with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact SetLike.ext_iff.mp hz q
  · exact SetLike.ext_iff.mp hy q

abbrev chart (R : Type u) [CommRing R] (i : Fin 3) :=
  standardOpen index (Spec (.of R)) ⟨i⟩

lemma basic_sec {S : Type u} [CommRing S] (r : S) :
    (Spec (.of S)).basicOpen (sec r) = basic r := basicOpen_eq_of_affine _

lemma pre_Z : embed a ha ⁻¹ᵁ chart R 2 = (iZ a ha).opensRange := by
  apply opens_ext
  · rw [← Scheme.Hom.comp_preimage, embed_Z, zMap, homOfSections_preimage_standardOpen,
      Scheme.Hom.preimage_opensRange]
    exact (basic_sec (1 : A a)).trans (basic_unit isUnit_one)
  · rw [← Scheme.Hom.comp_preimage, embed_Y, yMap, homOfSections_preimage_standardOpen,
      pre_ZY]
    exact basic_sec _

lemma pre_Y : embed a ha ⁻¹ᵁ chart R 1 = (iY a ha).opensRange := by
  apply opens_ext
  · rw [← Scheme.Hom.comp_preimage, embed_Z, zMap, homOfSections_preimage_standardOpen,
      pre_YZ]
    exact basic_sec _
  · rw [← Scheme.Hom.comp_preimage, embed_Y, yMap, homOfSections_preimage_standardOpen,
      Scheme.Hom.preimage_opensRange]
    exact (basic_sec (1 : T a)).trans (basic_unit isUnit_one)

instance immersion_embed : IsImmersion (embed a ha) := by
  have : MorphismProperty.HasOfPostcompProperty @IsImmersion.{u} @IsOpenImmersion :=
    ⟨fun f g _ _ ↦ IsImmersion.of_comp f g⟩
  apply IsZariskiLocalAtTarget.of_forall_source_exists_preimage (P := @IsImmersion)
  intro p
  rcases coverCharts a ha p with h | h
  · refine ⟨chart R 2, ?_, ?_⟩
    · change p ∈ embed a ha ⁻¹ᵁ chart R 2
      rw [pre_Z]
      exact h
    · rw [pre_Z, ← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc, embed_Z]
      infer_instance
  · refine ⟨chart R 1, ?_, ?_⟩
    · change p ∈ embed a ha ⁻¹ᵁ chart R 1
      rw [pre_Y]
      exact h
    · rw [pre_Y, ← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc, embed_Y]
      infer_instance

instance closed_embed : IsClosedImmersion (embed a ha) := by
  have : IsProper (embed a ha ≫ plane R ↘ Spec (.of R)) := by
    rw [embed_over]
    infer_instance
  have := IsProper.of_comp (embed a ha) (plane R ↘ Spec (.of R))
  exact IsClosedImmersion.of_universallyClosed _

end Chart.Plane

section Embeddings

open Chart.Plane

variable (k₀ : Type u) [Field k₀]

/-- The Legendre cubic in the projective plane over the punctured line. -/
def legendrePlaneEmbedding : legendreFamily k₀ ⟶ ℙ(index.{u}; legendreBase k₀) :=
  embed (parameter k₀) (isUnit_parameter k₀) ≫
    ProjectiveSpace.map index (legendreBase k₀).isoSpec.inv

instance isClosedImmersion_legendrePlaneEmbedding :
    IsClosedImmersion (legendrePlaneEmbedding k₀) := by
  let e := (legendreBase k₀).isoSpec
  have : IsIso (ProjectiveSpace.map index e.inv) :=
    ⟨ProjectiveSpace.map index e.hom, by rw [← ProjectiveSpace.map_comp, e.inv_hom_id,
      ProjectiveSpace.map_id], by rw [← ProjectiveSpace.map_comp, e.hom_inv_id,
      ProjectiveSpace.map_id]⟩
  exact IsClosedImmersion.comp (embed (parameter k₀) (isUnit_parameter k₀))
    (ProjectiveSpace.map index e.inv)

theorem legendrePlaneEmbedding_over :
    legendrePlaneEmbedding k₀ ≫ ℙ(index.{u}; legendreBase k₀) ↘ legendreBase k₀ =
      legendreProj k₀ := by
  exact (Category.assoc (embed (parameter k₀) (isUnit_parameter k₀))
    (ProjectiveSpace.map index (legendreBase k₀).isoSpec.inv) _).trans (by
      rw [ProjectiveSpace.map_over, ← Category.assoc, embed_over]
      rfl)

variable {k₀} (a : k₀) (h₀ : a ≠ 0)

/-- The plane model of the specialized fiber. -/
def legendreFiberEmbedding (h₀ : a ≠ 0) :
    legendreFiber a h₀ ⟶ ℙ(index.{u}; Spec (.of k₀)) :=
  embed a (isUnit_iff_ne_zero.mpr h₀)

instance isClosedImmersion_legendreFiberEmbedding :
    IsClosedImmersion (legendreFiberEmbedding a h₀) :=
  closed_embed a (isUnit_iff_ne_zero.mpr h₀)

theorem legendreFiberEmbedding_over :
    legendreFiberEmbedding a h₀ ≫ ℙ(index.{u}; Spec (.of k₀)) ↘ Spec (.of k₀) =
      legendreFiber a h₀ ↘ Spec (.of k₀) :=
  embed_over a (isUnit_iff_ne_zero.mpr h₀)

end Embeddings

end Paley.Arithmetic.LegendreSheaf

end
