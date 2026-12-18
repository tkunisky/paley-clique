/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeilConjectures.AlgebraicGeometry.AffineSpace.FieldPoints
public import WeilConjectures.AlgebraicGeometry.AffineSpace.GeometricallyConnected
public import WeilConjectures.AlgebraicGeometry.AffineSpace.Line
public import WeilConjectures.AlgebraicGeometry.AffineSpace.ZeroLocus
public import WeilConjectures.WeilSheaf.AffineLineCohomology
public import WeilConjectures.WeilSheaf.Curve
public import WeilConjectures.WeilSheaf.CurveTopCohomology
public import WeilConjectures.WeilSheaf.OpenClosedTriangle
public import WeilConjectures.WeilSheaf.PointTraceComparison
public import WeilConjectures.WeilSheaf.TraceFunctionCongr
public import WeilConjectures.WeilSheaf.TraceFunctionOps
public import WeilConjectures.WeilSheaf.TraceIsomorphism
public import WeilConjectures.WeilSheaf.UpperStarConstant
public import WeilConjectures.WeilSheaf.UpperStarId
public import WeilConjectures.WeilSheaf.UpperStarLowerStar
public import WeilConjectures.WeilSheaf.WeilAffineSpaceTrace
public import WeilConjectures.ZetaFunction.Rationality
public import WeilConjectures.ZetaFunction.Weights
public import WeilConjectures.ZetaFunction.WeilObjectComparison
public import WeilConjectures.ZetaFunction.WeilObjectComparisonOpenClosed
public import WeilConjectures.ZetaLinearAlgebra.FrobeniusModule.Trace
public import WeilConjectures.ZetaSeries

/-!
# Trace sums on affine curves

For a lisse sheaf without geometric coinvariants only degree one contributes to the
Grothendieck–Lefschetz formula. Deligne's weight bound then gives the trace estimate in
terms of the first compactly supported Betti number. On the affine line with rational
punctures we separate this estimate from the numerical input of Grothendieck–Ogg–Shafarevich.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace Paley.Arithmetic.TameCurveBound

section Curve

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {U : Scheme.{u}} [U.Over (Spec (.of k₀))] [LocallyOfFiniteType (U ↘ Spec (.of k₀))]
  {ι : PadicAlgCl l →+* ℂ} {w : ℝ} {F : WeilSheaf k₀ l U}

/-- A punctually pure sheaf placed in degree zero has the same upper weight bound. -/
theorem isMixedOfWeightsAtMost_toComplex_of_isPunctuallyPureOfWeight
    (hw : F.IsPunctuallyPureOfWeight ι w) :
    (WeilSheaf.toComplex.obj F).IsMixedOfWeightsAtMost ι w :=
  (WeilComplex.isMixedOfWeightsAtMost_toComplex_iff F).2 hw.isMixedOfWeightsAtMost

variable [IsSeparated (U ↘ Spec (.of k₀))] [QuasiCompact (U ↘ Spec (.of k₀))]
  [SmoothOfRelativeDimension 1 (U ↘ Spec (.of k₀))]

/-- The Tate twist in the description of top cohomology preserves vanishing. -/
theorem subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants
    (hF : F.IsLisse) (hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier) :
    Subsingleton (F.compactlySupportedCohomology 2).carrier := by
  obtain ⟨e⟩ := F.nonempty_equiv_compactlySupportedCohomology_two hF
  exact e.toLinearEquiv.injective.subsingleton (β := (F.geometricCoinvariants hF).carrier)

variable [IsAffine U] [GeometricallyConnected (U ↘ Spec (.of k₀))]

/-- With vanishing geometric coinvariants the trace formula reduces to minus the trace
on the first compactly supported cohomology group, over every finite extension. -/
theorem sum_traceFunction_eq_neg_trace_h1
    (hF : F.IsLisse) (hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier)
    {m : ℕ} (hm : m ≠ 0) :
    (∑ᶠ y : (U ↘ Spec (.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ m),
      F.traceFunction m y) =
      -LinearMap.trace (PadicAlgCl l) (F.compactlySupportedCohomology 1).carrier
        ((F.compactlySupportedCohomology 1).frobeniusEnd ^ m) := by
  have h := WeilComplex.sum_trace_compactlySupportedCohomology_eq_sum_traceFunction
    (WeilSheaf.toComplex.obj F) hm
  change (∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl l) _
    ((F.compactlySupportedCohomology i).frobeniusEnd ^ m)) = _ at h
  simp_rw [WeilComplex.traceFunction_toComplex] at h
  rw [← h, finsum_eq_single _ 1]
  · simp
  intro i hi
  have : Subsingleton (F.compactlySupportedCohomology i).carrier := by
    by_cases hi' : i = 2
    · subst i
      exact subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants hF hcoinv
    exact F.subsingleton_compactlySupportedCohomology_of_notMem hF (by simp [hi, hi'])
  rw [LinearMap.trace_eq_zero_of_subsingleton, smul_zero]

/-- The weight bound for a trace sum over the degree-`m` extension. -/
theorem norm_sum_traceFunction_le_finrank_h1
    (hF : F.IsLisse) (hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier)
    (hw : (WeilSheaf.toComplex.obj F).IsMixedOfWeightsAtMost ι w) {m : ℕ} (hm : m ≠ 0) :
    ‖ι (∑ᶠ y : (U ↘ Spec (.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ m),
      F.traceFunction m y)‖ ≤
      (Module.finrank (PadicAlgCl l) (F.compactlySupportedCohomology 1).carrier : ℝ) *
        ((Nat.card k₀ : ℝ) ^ ((w + 1) / 2)) ^ m := by
  rw [sum_traceFunction_eq_neg_trace_h1 hF hcoinv hm, map_neg, norm_neg]
  have h := hw.hasWeightsAtMostOver_compactlySupportedCohomology 1
  rw [Int.cast_one] at h
  exact FrobeniusModule.HasWeightsAtMost.norm_map_trace_frobeniusEnd_pow_le h m

/-- The extension-field estimate for a punctually pure sheaf. -/
theorem norm_sum_traceFunction_le_finrank_h1_of_isPunctuallyPureOfWeight
    (hF : F.IsLisse) (hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier)
    (hw : F.IsPunctuallyPureOfWeight ι w) {m : ℕ} (hm : m ≠ 0) :
    ‖ι (∑ᶠ y : (U ↘ Spec (.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ m),
      F.traceFunction m y)‖ ≤
      (Module.finrank (PadicAlgCl l) (F.compactlySupportedCohomology 1).carrier : ℝ) *
        ((Nat.card k₀ : ℝ) ^ ((w + 1) / 2)) ^ m :=
  norm_sum_traceFunction_le_finrank_h1 hF hcoinv
    (isMixedOfWeightsAtMost_toComplex_of_isPunctuallyPureOfWeight hw) hm

/-- The trace estimate over the ground field. -/
theorem norm_sum_traceFunction_one_le_finrank_h1
    (hF : F.IsLisse) (hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier)
    (hw : (WeilSheaf.toComplex.obj F).IsMixedOfWeightsAtMost ι w) :
    ‖ι (∑ᶠ y : (U ↘ Spec (.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ 1),
      F.traceFunction 1 y)‖ ≤
      (Module.finrank (PadicAlgCl l) (F.compactlySupportedCohomology 1).carrier : ℝ) *
        (Nat.card k₀ : ℝ) ^ ((w + 1) / 2) := by
  simpa only [pow_one] using norm_sum_traceFunction_le_finrank_h1 hF hcoinv hw one_ne_zero

/-- The ground-field estimate in the punctually pure case. -/
theorem norm_sum_traceFunction_one_le_finrank_h1_of_isPunctuallyPureOfWeight
    (hF : F.IsLisse) (hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier)
    (hw : F.IsPunctuallyPureOfWeight ι w) :
    ‖ι (∑ᶠ y : (U ↘ Spec (.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ 1),
      F.traceFunction 1 y)‖ ≤
      (Module.finrank (PadicAlgCl l) (F.compactlySupportedCohomology 1).carrier : ℝ) *
        (Nat.card k₀ : ℝ) ^ ((w + 1) / 2) :=
  norm_sum_traceFunction_one_le_finrank_h1 hF hcoinv
    (isMixedOfWeightsAtMost_toComplex_of_isPunctuallyPureOfWeight hw)

end Curve

section Geometry

variable (k₀ : Type u) [Field k₀] (S : Finset k₀)

/-- The global section `∏ s ∈ S, (X - s)` of the affine line. -/
def puncturePolynomial : Γ(affineLine k₀, ⊤) :=
  ∏ s ∈ S, (AffineSpace.coord (Spec (.of k₀)) PUnit.unit -
    (affineLine k₀ ↘ Spec (.of k₀)).appTop ((Scheme.ΓSpecIso (.of k₀)).inv.hom s))

/-- The basic open where the coordinate avoids the elements of `S`. -/
def puncturedAffineLineOpen : (affineLine k₀).Opens :=
  (affineLine k₀).basicOpen (puncturePolynomial k₀ S)

/-- The affine line with the rational points of `S` removed. -/
def puncturedAffineLine : Scheme.{u} :=
  (puncturedAffineLineOpen k₀ S).toScheme

/-- The canonical inclusion of the punctured line. -/
def puncturedAffineLineIncl : puncturedAffineLine k₀ S ⟶ affineLine k₀ :=
  (puncturedAffineLineOpen k₀ S).ι

instance : (puncturedAffineLine k₀ S).Over (Spec (.of k₀)) :=
  ⟨puncturedAffineLineIncl k₀ S ≫ affineLine k₀ ↘ Spec (.of k₀)⟩

instance : (puncturedAffineLineIncl k₀ S).IsOver (Spec (.of k₀)) := ⟨rfl⟩

instance : IsOpenImmersion (puncturedAffineLineIncl k₀ S) :=
  inferInstanceAs (IsOpenImmersion (puncturedAffineLineOpen k₀ S).ι)

instance : IsAffine (puncturedAffineLine k₀ S) :=
  (isAffineOpen_top (affineLine k₀)).basicOpen (puncturePolynomial k₀ S)

instance : IsSeparated (puncturedAffineLine k₀ S ↘ Spec (.of k₀)) :=
  inferInstanceAs (IsSeparated (puncturedAffineLineIncl k₀ S ≫ affineLine k₀ ↘ Spec (.of k₀)))

instance : LocallyOfFiniteType (puncturedAffineLine k₀ S ↘ Spec (.of k₀)) :=
  inferInstanceAs (LocallyOfFiniteType
    (puncturedAffineLineIncl k₀ S ≫ affineLine k₀ ↘ Spec (.of k₀)))

instance : QuasiCompact (puncturedAffineLine k₀ S ↘ Spec (.of k₀)) :=
  (quasiCompact_iff_compactSpace _).2 inferInstance

instance : SmoothOfRelativeDimension 1 (puncturedAffineLine k₀ S ↘ Spec (.of k₀)) :=
  AffineSpace.smoothOfRelativeDimension_one_of_isOpenImmersion (puncturedAffineLineIncl k₀ S)

variable (K : Type u) [Field K] [Algebra k₀ K]

/-- Evaluate the section defining the open at a field point. -/
theorem eval_puncturePolynomial
    (x : (affineLine k₀ ↘ Spec (.of k₀)).fieldPoints K) :
    (Scheme.ΓSpecIso (.of K)).hom.hom (x.val.appTop (puncturePolynomial k₀ S)) =
      ∏ s ∈ S, (AffineSpace.fieldPointsEquiv k₀ K x - algebraMap k₀ K s) := by
  unfold puncturePolynomial
  rw [map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro s _
  rw [map_sub, map_sub, AffineSpace.fieldPointsEquiv_apply]
  congr 1
  rw [← CommRingCat.comp_apply _ x.val.appTop, ← Scheme.Hom.comp_appTop, x.property,
    ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, ← CommRingCat.comp_apply,
    Iso.inv_hom_id_assoc]
  rfl

/-- A point factors through the open exactly when its coordinate avoids all punctures. -/
theorem mem_puncturedAffineLineOpen_iff
    (x : (affineLine k₀ ↘ Spec (.of k₀)).fieldPoints K) :
    x.val default ∈ puncturedAffineLineOpen k₀ S ↔
      ∀ s ∈ S, AffineSpace.fieldPointsEquiv k₀ K x ≠ algebraMap k₀ K s := by
  have h : x.val default ∈ puncturedAffineLineOpen k₀ S ↔
      IsUnit (x.val.appTop (puncturePolynomial k₀ S)) := by
    rw [← Scheme.Hom.mem_preimage, puncturedAffineLineOpen, Scheme.preimage_basicOpen_top]
    refine ⟨fun hx ↦ Scheme.isUnit_of_le_basicOpen ?_, fun hu ↦ ?_⟩
    · intro y _
      rwa [Unique.eq_default y]
    · rw [Scheme.basicOpen_of_isUnit _ hu]
      trivial
  rw [h, ← MulEquiv.isUnit_map (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv]
  change IsUnit ((Scheme.ΓSpecIso (.of K)).hom.hom _) ↔ _
  rw [eval_puncturePolynomial, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp only [sub_ne_zero]

/-- Coordinates of the punctured line over any extension of the ground field. -/
def puncturedAffineLinePointsEquiv :
    (puncturedAffineLine k₀ S ↘ Spec (.of k₀)).fieldPoints K ≃
      {x : K // ∀ s ∈ S, x ≠ algebraMap k₀ K s} :=
  ((affineLine k₀ ↘ Spec (.of k₀)).fieldPointsOpensEquiv
    (puncturedAffineLineOpen k₀ S) K).trans
    ((AffineSpace.fieldPointsEquiv k₀ K).subtypeEquiv
      (mem_puncturedAffineLineOpen_iff k₀ S K))

/-- Even when every rational point is removed, a geometric point survives. -/
instance : Nonempty (puncturedAffineLine k₀ S) := by
  let L := AlgebraicClosure k₀
  obtain ⟨a, ha⟩ := (S.finite_toSet.image (algebraMap k₀ L)).exists_notMem
  let x := (puncturedAffineLinePointsEquiv k₀ S L).symm
    ⟨a, fun s hs h ↦ ha ⟨s, hs, h.symm⟩⟩
  exact ⟨x.val default⟩

instance : IsDominant (puncturedAffineLineIncl k₀ S) :=
  Opens.isDominant_ι ((puncturedAffineLineOpen k₀ S).isOpen.dense
    (Set.nonempty_coe_sort.mp (inferInstanceAs (Nonempty (puncturedAffineLine k₀ S)))))

instance : GeometricallyConnected (puncturedAffineLine k₀ S ↘ Spec (.of k₀)) :=
  AffineSpace.geometricallyConnected_of_isOpenImmersion (puncturedAffineLineIncl k₀ S)

variable [Finite k₀]

/-- Over the degree-one extension, use the inverse of the structure map to recover a
ground-field coordinate. -/
def puncturedAffineLineFieldPointsEquiv :
    (puncturedAffineLine k₀ S ↘ Spec (.of k₀)).fieldPoints
      (FiniteField.galoisExtension k₀ 1) ≃ {x : k₀ // x ∉ S} := by
  let K := FiniteField.galoisExtension k₀ 1
  let e : k₀ ≃ K := Equiv.ofBijective (algebraMap k₀ K)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (FiniteField.finrank_galoisExtension k₀ 1 one_ne_zero))
  refine (puncturedAffineLinePointsEquiv k₀ S K).trans (e.subtypeEquiv ?_).symm
  intro x
  change x ∉ S ↔ ∀ s ∈ S, e x ≠ e s
  simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
  exact ⟨fun hx s hs h ↦ hx (h ▸ hs), fun h hx ↦ h x hx rfl⟩

/-- The degree-one point with coordinate `x`, for `x` outside `S`. -/
def puncturedAffineLinePoint (x : k₀) (hx : x ∉ S) :
    (puncturedAffineLine k₀ S ↘ Spec (.of k₀)).fieldPoints
      (FiniteField.galoisExtension k₀ 1) :=
  (puncturedAffineLineFieldPointsEquiv k₀ S).symm ⟨x, hx⟩

/-- The inclusion sends the point indexed by `x` to the affine coordinate `x`. -/
@[simp]
theorem fieldPointsEquiv_puncturedAffineLinePoint (x : k₀) (hx : x ∉ S) :
    AffineSpace.fieldPointsEquiv k₀ (FiniteField.galoisExtension k₀ 1)
      ((puncturedAffineLineIncl k₀ S).mapFieldPoints _ (puncturedAffineLinePoint k₀ S x hx)) =
      algebraMap k₀ (FiniteField.galoisExtension k₀ 1) x := by
  change (puncturedAffineLinePointsEquiv k₀ S (FiniteField.galoisExtension k₀ 1)
    (puncturedAffineLinePoint k₀ S x hx)).val = _
  unfold puncturedAffineLinePoint puncturedAffineLineFieldPointsEquiv
  rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  rfl

end Geometry

section TraceSum

variable {k₀ : Type u} [Field k₀] [Fintype k₀] [DecidableEq k₀] {S : Finset k₀}
  {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)] {ι : PadicAlgCl l →+* ℂ} {w : ℝ}
  {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)}

/-- Reindex the field-point sum. The dependent conditional supplies the proof that
`x ∉ S` required by `puncturedAffineLinePoint`. -/
theorem sum_puncturedAffineLine_eq (ι : PadicAlgCl l →+* ℂ)
    (F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)) :
    (∑ x ∈ Finset.univ.filter (· ∉ S),
      if hx : x ∉ S then ι (F.traceFunction 1 (puncturedAffineLinePoint k₀ S x hx)) else 0) =
      ι (∑ᶠ y, F.traceFunction 1 y) := by
  rw [← finsum_comp_equiv (puncturedAffineLineFieldPointsEquiv k₀ S).symm,
    finsum_eq_sum_of_fintype, map_sum,
    Finset.sum_subtype _ (p := fun x ↦ x ∉ S) (by simp)]
  exact Finset.sum_congr rfl fun x _ ↦ dite_eq_left x.property

/-- The estimate over the unpunctured rational coordinates for a mixed sheaf. -/
theorem norm_sum_puncturedAffineLine_le_finrank_h1_of_isMixedOfWeightsAtMost
    (hF : F.IsLisse) (hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier)
    (hw : (WeilSheaf.toComplex.obj F).IsMixedOfWeightsAtMost ι w) :
    ‖∑ x ∈ Finset.univ.filter (· ∉ S),
      if hx : x ∉ S then ι (F.traceFunction 1 (puncturedAffineLinePoint k₀ S x hx)) else 0‖ ≤
      (Module.finrank (PadicAlgCl l) (F.compactlySupportedCohomology 1).carrier : ℝ) *
        (Nat.card k₀ : ℝ) ^ ((w + 1) / 2) := by
  rw [sum_puncturedAffineLine_eq]
  exact norm_sum_traceFunction_one_le_finrank_h1 hF hcoinv hw

/-- The estimate on the punctured line for a punctually pure sheaf. -/
theorem norm_sum_puncturedAffineLine_le_finrank_h1
    (hF : F.IsLisse) (hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier)
    (hw : F.IsPunctuallyPureOfWeight ι w) :
    ‖∑ x ∈ Finset.univ.filter (· ∉ S),
      if hx : x ∉ S then ι (F.traceFunction 1 (puncturedAffineLinePoint k₀ S x hx)) else 0‖ ≤
      (Module.finrank (PadicAlgCl l) (F.compactlySupportedCohomology 1).carrier : ℝ) *
        (Nat.card k₀ : ℝ) ^ ((w + 1) / 2) :=
  norm_sum_puncturedAffineLine_le_finrank_h1_of_isMixedOfWeightsAtMost hF hcoinv
    (isMixedOfWeightsAtMost_toComplex_of_isPunctuallyPureOfWeight hw)

/-- Lemma 2.2 for rational punctures, given the bound on the first Betti number.
The point at infinity brings the number of punctures on the projective line to `S.card + 1`. -/
theorem norm_sum_puncturedAffineLine_le_of_finrank_le
    (hF : F.IsLisse) (hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier)
    (hw : F.IsPunctuallyPureOfWeight ι w) {r : ℕ}
    (hr : Module.finrank (PadicAlgCl l) (F.compactlySupportedCohomology 1).carrier ≤
      (S.card + 1 - 2) * r) :
    ‖∑ x ∈ Finset.univ.filter (· ∉ S),
      if hx : x ∉ S then ι (F.traceFunction 1 (puncturedAffineLinePoint k₀ S x hx)) else 0‖ ≤
      (((S.card + 1 - 2) * r : ℕ) : ℝ) * (Nat.card k₀ : ℝ) ^ ((w + 1) / 2) :=
  (norm_sum_puncturedAffineLine_le_finrank_h1 hF hcoinv hw).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end TraceSum

section Euler

-- On the point, use the identity structure morphism throughout.
attribute [local instance 1100] CategoryTheory.instOverClass

open WeilSheaf

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {X : Scheme.{u}} [X.Over (Spec (.of k₀))] [IsSeparated (X ↘ Spec (.of k₀))]
  [LocallyOfFiniteType (X ↘ Spec (.of k₀))] [QuasiCompact (X ↘ Spec (.of k₀))]

/-- The alternating sum of compactly supported Betti numbers over the algebraic closure. -/
def compactlySupportedEulerChar (G : WeilSheaf k₀ l X) : ℤ :=
  ∑ᶠ n : ℤ, (n.negOnePow : ℤ) *
    (Module.finrank (PadicAlgCl l) (G.compactlySupportedCohomology n).carrier : ℤ)

theorem compactlySupportedEulerChar_congr {F G : WeilSheaf k₀ l X} (e : F ≅ G) :
    compactlySupportedEulerChar F = compactlySupportedEulerChar G :=
  finsum_congr fun n ↦ by
    rw [(compactlySupportedCohomologyEquivOfIso e n).toLinearEquiv.finrank_eq]

/-- Use the zeroth power of Frobenius to read off the dimensions in the trace identity. -/
private theorem cast_eulerChar (G : WeilSheaf k₀ l X) :
    (compactlySupportedEulerChar G : PadicAlgCl l) =
      ∑ᶠ n : ℤ, (n.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl l) _
        (((toComplex.obj G).compactlySupportedCohomology n).frobeniusEnd ^ 0) := by
  refine ((Int.castAddHom (PadicAlgCl l)).map_finsum_of_injective
    Int.cast_injective _).trans (finsum_congr fun n ↦ ?_)
  simp only [Int.coe_castAddHom, Int.cast_mul, Int.cast_natCast, pow_zero,
    LinearMap.trace_one, zsmul_eq_mul]
  rfl

/-- A rational point contributes the dimension of its geometric stalk. -/
theorem compactlySupportedEulerChar_spec (G : WeilSheaf k₀ l (Spec (.of k₀))) :
    compactlySupportedEulerChar G =
      (Module.finrank (PadicAlgCl l) G.globalSections.carrier : ℤ) := by
  apply Int.cast_injective (α := PadicAlgCl l)
  rw [cast_eulerChar, finsum_trace_compactlySupportedCohomology_spec,
    pow_zero, LinearMap.trace_one, Int.cast_natCast]

variable {U : Scheme.{u}} [U.Over (Spec (.of k₀))] [IsSeparated (U ↘ Spec (.of k₀))]
  [LocallyOfFiniteType (U ↘ Spec (.of k₀))] [QuasiCompact (U ↘ Spec (.of k₀))]

/-- Additivity along an open immersion and its closed complement. -/
theorem compactlySupportedEulerChar_openClosed {Z : Scheme.{u}}
    [Z.Over (Spec (.of k₀))] [IsSeparated (Z ↘ Spec (.of k₀))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k₀))] [QuasiCompact (Z ↘ Spec (.of k₀))]
    (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (.of k₀))]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k₀))]
    (hij : Set.range i = (Set.range j)ᶜ) (G : WeilSheaf k₀ l X) :
    compactlySupportedEulerChar G =
      compactlySupportedEulerChar ((upperStar j).obj G) +
      compactlySupportedEulerChar ((upperStar i).obj G) := by
  apply Int.cast_injective (α := PadicAlgCl l)
  rw [Int.cast_add, cast_eulerChar, cast_eulerChar, cast_eulerChar]
  obtain ⟨α, β, γ, hT⟩ :=
    WeilComplex.exists_distTriang_derivedLowerShriek_structure_openClosed j i hij (toComplex.obj G)
  exact (WeilComplex.finsum_trace_cohomologyFrobeniusModule_eq_add_of_distTriang _ hT 0).trans
    (congrArg₂ (· + ·)
      (WeilComplex.finsum_trace_compactlySupportedCohomology_congr
        (WeilComplex.upperStarToComplexIso j G) 0)
      (WeilComplex.finsum_trace_compactlySupportedCohomology_congr
        (WeilComplex.upperStarToComplexIso i G) 0))

/-- Transport compactly supported cohomology across an isomorphism of schemes. -/
theorem compactlySupportedEulerChar_upperStar_of_isIso
    (j : U ⟶ X) [IsIso j] [j.IsOver (Spec (.of k₀))] (G : WeilSheaf k₀ l X) :
    compactlySupportedEulerChar ((upperStar j).obj G) = compactlySupportedEulerChar G := by
  obtain ⟨e⟩ := WeilComplex.nonempty_iso_upperStar_comp_derivedLowerShriek_of_isIso
    (k₀ := k₀) (l := l) j
  obtain ⟨c⟩ := WeilComplex.nonempty_iso_derivedLowerShriek_comp (k₀ := k₀) (l := l)
    j (X ↘ Spec (.of k₀))
  let E := (WeilComplex.derivedLowerShriek k₀ l (U ↘ Spec (.of k₀))).mapIso
    (WeilComplex.upperStarToComplexIso j G).symm ≪≫
    (WeilComplex.derivedLowerShriekIsoOfEq (comp_over j (Spec (.of k₀))).symm).app _ ≪≫
    c.app _ ≪≫ (WeilComplex.derivedLowerShriek k₀ l (X ↘ Spec (.of k₀))).mapIso
      (e.app (toComplex.obj G))
  exact finsum_congr fun n ↦ congrArg (fun d : ℕ ↦ (n.negOnePow : ℤ) * d)
    (WeilComplex.cohomologyEquivOfIso E n).toLinearEquiv.finrank_eq

/-- On a smooth geometrically connected affine curve only degrees one and two remain. -/
theorem compactlySupportedEulerChar_curve [IsAffine X]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k₀))]
    [GeometricallyConnected (X ↘ Spec (.of k₀))] {G : WeilSheaf k₀ l X} (hG : G.IsLisse) :
    compactlySupportedEulerChar G =
      (Module.finrank (PadicAlgCl l) (G.compactlySupportedCohomology 2).carrier : ℤ) -
      (Module.finrank (PadicAlgCl l) (G.compactlySupportedCohomology 1).carrier : ℤ) := by
  unfold compactlySupportedEulerChar
  rw [finsum_eq_sum_of_support_subset _ (s := {1, 2})]
  · have h₂ : (2 : ℤ).negOnePow = 1 := by decide
    simp [h₂, sub_eq_neg_add]
  intro n hn
  by_contra h
  have := G.subsingleton_compactlySupportedCohomology_of_notMem hG h
  exact hn (by simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])

variable (k₀ l X) in
/-- For constant coefficients the top group is a line by the trace isomorphism. -/
theorem compactlySupportedEulerChar_adicConstant_curve [IsAffine X]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k₀))]
    [GeometricallyConnected (X ↘ Spec (.of k₀))] :
    compactlySupportedEulerChar (adicConstant k₀ l X) =
      1 - (Module.finrank (PadicAlgCl l)
        ((adicConstant k₀ l X).compactlySupportedCohomology 1).carrier : ℤ) := by
  obtain ⟨e, _⟩ := (traceIsomorphism_adicConstant k₀ l X 1).2.2.1
  have h₂ : Module.finrank (PadicAlgCl l)
      ((adicConstant k₀ l X).compactlySupportedCohomology 2).carrier = 1 :=
    e.finrank_eq.trans (Module.finrank_self _)
  rw [compactlySupportedEulerChar_curve (isLisse_adicConstant k₀ l X), h₂, Nat.cast_one]

/-- The Euler characteristic input of Lemma 2.2 determines the first Betti number
when the top cohomology vanishes. Here `b` counts all geometric punctures. -/
theorem finrank_h1_eq_of_eulerChar [IsAffine X]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k₀))]
    [GeometricallyConnected (X ↘ Spec (.of k₀))] {F : WeilSheaf k₀ l X}
    (hF : F.IsLisse) (hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier)
    {b r : ℕ} (hb : 2 ≤ b) (hχ : compactlySupportedEulerChar F = (2 - (b : ℤ)) * r) :
    Module.finrank (PadicAlgCl l) (F.compactlySupportedCohomology 1).carrier = (b - 2) * r := by
  have := subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants hF hcoinv
  rw [compactlySupportedEulerChar_curve hF, Module.finrank_zero_of_subsingleton,
    Nat.cast_zero, zero_sub] at hχ
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul, Nat.cast_sub hb, Nat.cast_ofNat, ← neg_sub, neg_mul, ← hχ, neg_neg]

end Euler

section Punctures

attribute [local instance 1100] CategoryTheory.instOverClass

open AffineSpace Limits

variable (k₀ : Type u) [Field k₀]

/-- The section of the affine line with constant coordinate `a`. -/
def affineLineSection (a : k₀) : Spec (.of k₀) ⟶ affineLine k₀ :=
  homOfVector (𝟙 _) fun _ ↦ (Scheme.ΓSpecIso (.of k₀)).inv.hom a

instance (a : k₀) : (affineLineSection k₀ a).IsOver (Spec (.of k₀)) :=
  ⟨homOfVector_over _ _⟩

/-- The section at `a` is the zero locus of `X - a`. -/
theorem range_affineLineSection (a : k₀) :
    Set.range (affineLineSection k₀ a) =
      (puncturedAffineLineOpen k₀ {a} : Set (affineLine k₀))ᶜ := by
  let p := affineLine k₀ ↘ Spec (.of k₀)
  let c := (Scheme.ΓSpecIso (.of k₀)).inv.hom a
  let t := coord (n := PUnit.{u + 1}) (Spec (.of k₀)) PUnit.unit
  let h : affineLine k₀ ⟶ affineLine k₀ := homOfVector p fun _ ↦ t - p.appTop c
  let i := affineLineSection k₀ a
  have hip : i ≫ p = 𝟙 _ := homOfVector_over _ _
  have hp : h ≫ p = p := homOfVector_over _ _
  have hic : i.appTop t = c := homOfVector_appTop_coord _ _ _
  have ht : h.appTop t = t - p.appTop c := homOfVector_appTop_coord _ _ _
  have sq : IsPullback (𝟙 _) i (zeroSection PUnit.{u + 1} (Spec (.of k₀))) h := by
    have hc : 𝟙 _ ≫ zeroSection PUnit.{u + 1} (Spec (.of k₀)) = i ≫ h := by
      rw [Category.id_comp]
      refine hom_ext ?_ fun _ ↦ ?_
      · rw [zeroSection_over, Category.assoc, hp, hip]
      change (zeroSection PUnit.{u + 1} (Spec (.of k₀))).appTop t = (i ≫ h).appTop t
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ht, map_sub, hic,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hip]
      simp [t]
    refine ⟨⟨hc⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst) (fun s ↦ Category.comp_id _)
      (fun s ↦ ?_) (fun s f hf _ ↦ (Category.comp_id f).symm.trans hf)⟩⟩
    have hs : s.fst = s.snd ≫ p := by
      rw [← hp, ← Category.assoc, ← s.condition, Category.assoc, zeroSection_over,
        Category.comp_id]
    refine hom_ext ?_ fun _ ↦ ?_
    · rw [Category.assoc, hip, Category.comp_id, hs]
    have hv := congrArg (fun f ↦ f.appTop t) s.condition
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, ht, map_sub, show (zeroSection _ _).appTop t = 0 from
        zeroSection_appTop_coord _ _ _, map_zero] at hv
    change (s.fst ≫ i).appTop t = s.snd.appTop t
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hic, hs, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply]
    exact (sub_eq_zero.mp hv.symm).symm
  have hr := range_eq_compl_basicOpen_of_isPullback h i _ sq
  change Set.range i = ((affineLine k₀).basicOpen (h.appTop t) : Set (affineLine k₀))ᶜ at hr
  rw [ht] at hr
  simpa only [puncturedAffineLineOpen, puncturePolynomial, Finset.prod_singleton] using hr

theorem range_puncturedAffineLineIncl (S : Finset k₀) :
    Set.range (puncturedAffineLineIncl k₀ S) =
      (puncturedAffineLineOpen k₀ S : Set (affineLine k₀)) :=
  Scheme.Opens.range_ι _

instance : IsIso (puncturedAffineLineIncl k₀ ∅) := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  refine (Scheme.Opens.opensRange_ι (puncturedAffineLineOpen k₀ ∅)).trans ?_
  simp [puncturedAffineLineOpen, puncturePolynomial]

instance (S : Finset k₀) : QuasiCompact (puncturedAffineLineIncl k₀ S) :=
  (quasiCompact_iff_compactSpace _).2 inferInstance

/-- A rational section outside `S` factors through the punctured line. -/
theorem range_affineLineSection_subset {S : Finset k₀} {a : k₀} (ha : a ∉ S) :
    Set.range (affineLineSection k₀ a) ⊆ Set.range (puncturedAffineLineIncl k₀ S) := by
  let x : (affineLine k₀ ↘ Spec (.of k₀)).fieldPoints k₀ :=
    ⟨affineLineSection k₀ a, by
      rw [affineLineSection, homOfVector_over]
      exact (Spec.map_id _).symm⟩
  have hx : fieldPointsEquiv k₀ k₀ x = a := by
    rw [fieldPointsEquiv_apply]
    change (Scheme.ΓSpecIso (.of k₀)).hom.hom ((affineLineSection k₀ a).appTop _) = _
    rw [affineLineSection, homOfVector_appTop_coord, ← CommRingCat.comp_apply,
      Iso.inv_hom_id, CommRingCat.id_apply]
  rw [range_puncturedAffineLineIncl]
  rintro _ ⟨y, rfl⟩
  rw [Unique.eq_default y]
  apply (mem_puncturedAffineLineOpen_iff k₀ S k₀ x).mpr
  rw [hx]
  intro s hs h
  change a = s at h
  exact ha (h ▸ hs)

/-- Removing one more point gives an open immersion with a single rational point as
closed complement. Both maps commute with the inclusions into the affine line. -/
theorem exists_puncturedAffineLine_insert [DecidableEq k₀] {S : Finset k₀}
    {a : k₀} (ha : a ∉ S) :
    ∃ (j : puncturedAffineLine k₀ (insert a S) ⟶ puncturedAffineLine k₀ S)
      (i : Spec (.of k₀) ⟶ puncturedAffineLine k₀ S),
      j ≫ puncturedAffineLineIncl k₀ S = puncturedAffineLineIncl k₀ (insert a S) ∧
      i ≫ puncturedAffineLineIncl k₀ S = affineLineSection k₀ a ∧
      IsOpenImmersion j ∧ j.IsOver (Spec (.of k₀)) ∧
      IsClosedImmersion i ∧ i.IsOver (Spec (.of k₀)) ∧ Set.range i = (Set.range j)ᶜ := by
  let f := puncturedAffineLineIncl k₀ S
  let g := puncturedAffineLineIncl k₀ (insert a S)
  have hr : Set.range g = (Set.range (affineLineSection k₀ a))ᶜ ∩ Set.range f := by
    rw [range_affineLineSection, compl_compl, range_puncturedAffineLineIncl,
      range_puncturedAffineLineIncl]
    simp only [puncturedAffineLineOpen, puncturePolynomial, Finset.prod_insert ha,
      Finset.prod_singleton, Scheme.basicOpen_mul]
    rfl
  have hg : Set.range g ⊆ Set.range f := hr.trans_subset Set.inter_subset_right
  let j := IsOpenImmersion.lift f g hg
  let i := IsOpenImmersion.lift f (affineLineSection k₀ a) (range_affineLineSection_subset k₀ ha)
  have hj : j ≫ f = g := IsOpenImmersion.lift_fac _ _ _
  have hi : i ≫ f = affineLineSection k₀ a := IsOpenImmersion.lift_fac _ _ _
  have hi' : i ≫ puncturedAffineLine k₀ S ↘ Spec (.of k₀) = 𝟙 _ := by
    change i ≫ f ≫ affineLine k₀ ↘ Spec (.of k₀) = _
    rw [← Category.assoc, hi]
    exact homOfVector_over _ _
  refine ⟨j, i, hj, hi, ?_, ⟨?_⟩, isClosedImmersion_of_comp_eq_id _ _ hi', ⟨hi'⟩, ?_⟩
  · have : IsOpenImmersion (j ≫ f) := by rw [hj]; infer_instance
    exact IsOpenImmersion.of_comp j f
  · change j ≫ f ≫ affineLine k₀ ↘ Spec (.of k₀) = g ≫ affineLine k₀ ↘ Spec (.of k₀)
    rw [← Category.assoc, hj]
  · have pre {Y : Scheme.{u}} (p : Y ⟶ puncturedAffineLine k₀ S) :
        Set.range p = f ⁻¹' Set.range (p ≫ f) := by
      change Set.range p = f ⁻¹' Set.range (f ∘ p)
      rw [Set.range_comp, Set.preimage_image_eq _ f.isOpenEmbedding.injective]
    rw [pre i, pre j, hi, hj, hr]
    ext y
    simp

end Punctures

section Excision

attribute [local instance 1100] CategoryTheory.instOverClass

open WeilSheaf

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

/-- The geometric stalk dimension of a sheaf on the affine line at a rational point.
Pull back to the point, then take sections over the algebraic closure. -/
def rationalStalkRank (G : WeilSheaf k₀ l (affineLine k₀)) (a : k₀) : ℕ :=
  Module.finrank (PadicAlgCl l)
    ((upperStar (affineLineSection k₀ a)).obj G).globalSections.carrier

/-- Excision for a sheaf on the affine line, with one stalk contribution per puncture. -/
theorem compactlySupportedEulerChar_affineLine (S : Finset k₀)
    (G : WeilSheaf k₀ l (affineLine k₀)) :
    compactlySupportedEulerChar G =
      compactlySupportedEulerChar ((upperStar (puncturedAffineLineIncl k₀ S)).obj G) +
        ∑ a ∈ S, (rationalStalkRank G a : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero, compactlySupportedEulerChar_upperStar_of_isIso]
  | @insert a S ha ih =>
    obtain ⟨j, i, hj, hi, _, _, _, _, hij⟩ := exists_puncturedAffineLine_insert k₀ ha
    obtain ⟨ej⟩ := nonempty_iso_upperStar_obj_upperStar_obj j (puncturedAffineLineIncl k₀ S)
      (puncturedAffineLineIncl k₀ (insert a S)) hj G
    obtain ⟨ei⟩ := nonempty_iso_upperStar_obj_upperStar_obj i (puncturedAffineLineIncl k₀ S)
      (affineLineSection k₀ a) hi G
    rw [ih, compactlySupportedEulerChar_openClosed j i hij,
      compactlySupportedEulerChar_congr ej, compactlySupportedEulerChar_congr ei,
      compactlySupportedEulerChar_spec, Finset.sum_insert ha, add_assoc]
    rfl

/-- For the ordinary direct image `j_* F`, the difference of Euler characteristics is
the sum of its boundary stalk dimensions. This holds even without lissity. -/
theorem compactlySupportedEulerChar_puncturedAffineLine {S : Finset k₀}
    (F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)) :
    compactlySupportedEulerChar F =
      compactlySupportedEulerChar ((lowerStar (puncturedAffineLineIncl k₀ S)).obj F) -
      ∑ a ∈ S, (rationalStalkRank ((lowerStar (puncturedAffineLineIncl k₀ S)).obj F) a : ℤ) :=
  (compactlySupportedEulerChar_congr
    (upperStarDirectImageIso (puncturedAffineLineIncl k₀ S) F)).symm.trans
    (eq_sub_of_add_eq (compactlySupportedEulerChar_affineLine S
      ((lowerStar (puncturedAffineLineIncl k₀ S)).obj F)).symm)

variable (k₀ l)

/-- The constant sheaf has a one-dimensional geometric stalk at each puncture. -/
theorem rationalStalkRank_adicConstant (a : k₀) :
    rationalStalkRank (adicConstant k₀ l (affineLine k₀)) a = 1 := by
  have : GeometricallyConnected (Spec (.of k₀) ↘ Spec (.of k₀)) :=
    GeometricallyConnected.of_connectedSpace_of_section _ (𝟙 _) (Category.comp_id _)
  let e := upperStarAdicConstantIso (k₀ := k₀) (l := l) (affineLineSection k₀ a)
  unfold rationalStalkRank
  rw [(globalSectionsEquivOfIso e).toLinearEquiv.finrank_eq,
    ← (cohomologyZeroEquiv (adicConstant k₀ l (Spec (.of k₀)))).toLinearEquiv.finrank_eq,
    finrank_cohomology_zero_adicConstant]

/-- The affine line has compactly supported Euler characteristic one. -/
theorem compactlySupportedEulerChar_adicConstant_affineLine :
    compactlySupportedEulerChar (adicConstant k₀ l (affineLine k₀)) = 1 := by
  have := subsingleton_compactlySupportedCohomology_adicConstant_affineLine k₀ l
    (r := 1) (by decide)
  rw [compactlySupportedEulerChar_adicConstant_curve, Module.finrank_zero_of_subsingleton,
    Nat.cast_zero, sub_zero]

/-- Removing each rational point subtracts one from the constant Euler characteristic. -/
theorem compactlySupportedEulerChar_adicConstant_puncturedAffineLine (S : Finset k₀) :
    compactlySupportedEulerChar (adicConstant k₀ l (puncturedAffineLine k₀ S)) =
      1 - (S.card : ℤ) := by
  have h := compactlySupportedEulerChar_affineLine S (adicConstant k₀ l (affineLine k₀))
  rw [compactlySupportedEulerChar_adicConstant_affineLine,
    compactlySupportedEulerChar_congr
      (upperStarAdicConstantIso (l := l) (puncturedAffineLineIncl k₀ S))] at h
  simpa [rationalStalkRank_adicConstant] using eq_sub_of_add_eq h.symm

/-- With constant coefficients the first compactly supported Betti number is the number
of finite punctures, including the case of the full affine line. -/
theorem finrank_h1_adicConstant_puncturedAffineLine (S : Finset k₀) :
    Module.finrank (PadicAlgCl l)
      ((adicConstant k₀ l (puncturedAffineLine k₀ S)).compactlySupportedCohomology 1).carrier =
        S.card := by
  have h := compactlySupportedEulerChar_adicConstant_puncturedAffineLine k₀ l S
  rw [compactlySupportedEulerChar_adicConstant_curve] at h
  omega

end Excision

/-- Lemma 2.2 for rational punctures, with the tame Euler characteristic identity as
input. The parameter `r` is the rank occurring in that identity. -/
theorem norm_sum_puncturedAffineLine_le_of_eulerChar
    {k₀ : Type u} [Field k₀] [Fintype k₀] [DecidableEq k₀] {S : Finset k₀}
    {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)] {ι : PadicAlgCl l →+* ℂ} {w : ℝ}
    {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)} (hS : S.Nonempty)
    (hF : F.IsLisse) (hcoinv : Subsingleton (F.geometricCoinvariants hF).carrier)
    (hw : F.IsPunctuallyPureOfWeight ι w) {r : ℕ}
    (hχ : compactlySupportedEulerChar F =
      compactlySupportedEulerChar (WeilSheaf.adicConstant k₀ l (puncturedAffineLine k₀ S)) * r) :
    ‖∑ x ∈ Finset.univ.filter (· ∉ S),
      if hx : x ∉ S then ι (F.traceFunction 1 (puncturedAffineLinePoint k₀ S x hx)) else 0‖ ≤
      (((S.card + 1 - 2) * r : ℕ) : ℝ) * (Nat.card k₀ : ℝ) ^ ((w + 1) / 2) := by
  have hb : 2 ≤ S.card + 1 := Nat.succ_le_succ hS.card_pos
  rw [compactlySupportedEulerChar_adicConstant_puncturedAffineLine] at hχ
  refine norm_sum_puncturedAffineLine_le_of_finrank_le hF hcoinv hw
    (finrank_h1_eq_of_eulerChar hF hcoinv hb ?_).le
  rw [hχ, show 2 - ((S.card + 1 : ℕ) : ℤ) = 1 - (S.card : ℤ) by omega]

end Paley.Arithmetic.TameCurveBound
