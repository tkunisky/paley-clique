/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Paley.Arithmetic.LegendreSymPowerEuler
public import Paley.Arithmetic.LegendreSymPowerIrred
public import Paley.Arithmetic.MellinBoundUnconditional
public import Paley.Mellin.PureMellinLaw
public import WeilConjectures.DeligneLaumon.Reduction.DirectImage
public import WeilConjectures.DeligneLaumon.Reduction.MixedTensor
public import WeilConjectures.WeilSheaf.FourierInversion.UpperStar
public import WeilConjectures.WeilSheaf.TraceFunctionTensor
public import WeilConjectures.WeilSheaf.TraceFunctionLowerShriek
import all Paley.Arithmetic.MellinModTwoEuler

/-!
# Compactly supported multiplicative convolution

A kernel consists of a lisse sheaf on a locally closed subscheme of the torus, extended
by zero. We integrate on the support of the first factor. The second factor can be any
Weil complex, in particular the result of an earlier integration.

The three normalized kernels give the two Legendre factors and the Jacobi phase.
The Chebyshev recursion acts on finite integral combinations of their convolutions.
For the phase of order `d + 1`, the identity stalk has alternating dimension
`(-1)^d d`. We compute this by interpolating extension-field counts at exponent zero.
The rank of the middle cohomology follows if the other degrees vanish.

`MiddleConvolutionInput` records the remaining geometric assumptions for the marginal.
Neither the Euler characteristic nor the weight estimate alone implies concentration.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Paley.Arithmetic.MellinMultConv

open QuadraticKummer LegendreSymPower MellinSheaf

variable (k : Type u) [Field k]

local notation "S" => Spec (CommRingCat.of k)
local notation "G" => gmScheme k
local notation "π₀" => G ↘ S

/-- The identity section of the torus. -/
def gmOne : S ⟶ G := gmOfUnit k 1 isUnit_one

instance : (gmOne k).IsOver S := by unfold gmOne; infer_instance

instance : IsClosedImmersion (gmOne k) := by
  have : IsClosedImmersion (gmOne k ≫ π₀) := by
    rw [comp_over]
    exact inferInstanceAs (IsClosedImmersion (𝟙 S))
  exact IsClosedImmersion.of_comp _ π₀

/-- Inversion on the torus. -/
def gmInv : G ⟶ G := gmOfUnit k _ (gmCoord_unit k).unit⁻¹.isUnit

instance : (gmInv k).IsOver S := by unfold gmInv; infer_instance

lemma gmInv_coord : gmCoord k * (gmInv k).appTop (gmCoord k) = 1 := by
  rw [gmInv, gmOfUnit_coord, IsUnit.mul_val_inv]

section Product

variable (U : Scheme.{u}) [U.Over (Spec (CommRingCat.of k))]

/-- The product of a scheme with the torus over the ground field. -/
def torusProduct : Scheme.{u} := pullback (U ↘ S) π₀

/-- Projection to the first coordinate. -/
def fst : torusProduct k U ⟶ U := pullback.fst (U ↘ S) π₀

/-- Projection to the torus. -/
def snd : torusProduct k U ⟶ G := pullback.snd (U ↘ S) π₀

instance : (torusProduct k U).Over S := ⟨fst k U ≫ U ↘ S⟩

instance : (fst k U).IsOver S := ⟨rfl⟩

instance : (snd k U).IsOver S := ⟨(pullback.condition (f := U ↘ S) (g := π₀)).symm⟩

instance : LocallyOfFiniteType (fst k U) :=
  inferInstanceAs (LocallyOfFiniteType (pullback.fst (U ↘ S) π₀))

instance : QuasiCompact (fst k U) :=
  inferInstanceAs (QuasiCompact (pullback.fst (U ↘ S) π₀))

instance : IsSeparated (fst k U) :=
  inferInstanceAs (IsSeparated (pullback.fst (U ↘ S) π₀))

instance [LocallyOfFiniteType (U ↘ S)] : LocallyOfFiniteType (torusProduct k U ↘ S) :=
  inferInstanceAs (LocallyOfFiniteType (fst k U ≫ U ↘ S))

instance [QuasiCompact (U ↘ S)] : QuasiCompact (torusProduct k U ↘ S) :=
  inferInstanceAs (QuasiCompact (fst k U ≫ U ↘ S))

instance [IsSeparated (U ↘ S)] : IsSeparated (torusProduct k U ↘ S) :=
  inferInstanceAs (IsSeparated (fst k U ≫ U ↘ S))

variable {U}

/-- Multiplication restricted along the first coordinate. -/
def mulAlong (j : U ⟶ G) : torusProduct k U ⟶ G :=
  gmOfUnit k _ (((gmCoord_unit k).map (fst k U ≫ j).appTop.hom).mul
    ((gmCoord_unit k).map (snd k U).appTop.hom))

instance (j : U ⟶ G) : (mulAlong k j).IsOver S := by unfold mulAlong; infer_instance

lemma mulAlong_coord (j : U ⟶ G) :
    (mulAlong k j).appTop (gmCoord k) =
      (fst k U ≫ j).appTop (gmCoord k) * (snd k U).appTop (gmCoord k) :=
  gmOfUnit_coord _ _ _

instance (j : U ⟶ G) [LocallyOfFiniteType (U ↘ S)] : LocallyOfFiniteType (mulAlong k j) := by
  have : LocallyOfFiniteType (mulAlong k j ≫ π₀) := by rw [comp_over]; infer_instance
  exact locallyOfFiniteType_of_comp _ π₀

instance (j : U ⟶ G) [QuasiCompact (U ↘ S)] : QuasiCompact (mulAlong k j) := by
  have : QuasiCompact (mulAlong k j ≫ π₀) := by rw [comp_over]; infer_instance
  exact QuasiCompact.of_comp _ π₀

instance (j : U ⟶ G) [IsSeparated (U ↘ S)] : IsSeparated (mulAlong k j) := by
  have : IsSeparated (mulAlong k j ≫ π₀) := by rw [comp_over]; infer_instance
  exact IsSeparated.of_comp _ π₀

/-- Multiplication on the torus. -/
abbrev gmMul : torusProduct k G ⟶ G := mulAlong k (𝟙 G)

variable (j : U ⟶ gmScheme k) [j.IsOver (Spec (CommRingCat.of k))]

/-- Parametrization of the fibre over the identity. -/
def graphInv : U ⟶ torusProduct k U :=
  pullback.lift (𝟙 U) (j ≫ gmInv k) (by simp only [comp_over])

@[reassoc]
lemma graphInv_fst : graphInv k j ≫ fst k U = 𝟙 U := pullback.lift_fst _ _ _

@[reassoc]
lemma graphInv_snd : graphInv k j ≫ snd k U = j ≫ gmInv k := pullback.lift_snd _ _ _

instance : (graphInv k j).IsOver S := by
  constructor
  change graphInv k j ≫ fst k U ≫ U ↘ S = _
  rw [graphInv_fst_assoc]

lemma graphInv_mulAlong : graphInv k j ≫ mulAlong k j = U ↘ S ≫ gmOne k := by
  apply gm_ext k (by simp only [comp_over])
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, mulAlong_coord, map_mul,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, graphInv_fst_assoc,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, graphInv_snd,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← map_mul, gmInv_coord, map_one,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmOne, gmOfUnit_coord, map_one]

theorem isPullback_graphInv :
    IsPullback (graphInv k j) (U ↘ S) (mulAlong k j) (gmOne k) := by
  refine IsPullback.mk' (graphInv_mulAlong k j) ?_ ?_
  · intro T a b h _
    simpa only [Category.assoc, graphInv_fst, Category.comp_id] using
      congrArg (· ≫ fst k U) h
  intro T a b h
  have hb : a ≫ torusProduct k U ↘ S = b := by
    have he := congrArg (· ≫ π₀) h
    rw [Category.assoc, comp_over (mulAlong k j), Category.assoc, comp_over (gmOne k)] at he
    exact he.trans (Category.comp_id b)
  refine ⟨a ≫ fst k U, ?_, by rw [Category.assoc, comp_over, hb]⟩
  have hmul : (a ≫ fst k U) ≫ graphInv k j ≫ mulAlong k j = a ≫ mulAlong k j := by
    rw [graphInv_mulAlong, ← Category.assoc (a ≫ _), Category.assoc a, comp_over, hb, h]
  apply pullback.hom_ext (f := U ↘ S) (g := π₀)
  · change _ ≫ fst k U = a ≫ fst k U
    rw [Category.assoc, graphInv_fst, Category.comp_id]
  change _ ≫ snd k U = a ≫ snd k U
  apply gm_ext k (by simp only [Category.assoc, comp_over])
  rw [← Category.assoc] at hmul
  have hc := congrArg (fun f ↦ f.appTop (gmCoord k)) hmul
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, mulAlong_coord, map_mul] at hc ⊢
  exact ((gmCoord_unit k).map (a ≫ fst k U ≫ j).appTop.hom).mul_left_cancel
    (by simpa only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      graphInv_fst_assoc] using hc)

end Product

section Points

variable {U : Scheme.{u}} [U.Over (Spec (CommRingCat.of k))]
  (j : U ⟶ gmScheme k) [j.IsOver (Spec (CommRingCat.of k))]
  (L : Type u) [Field L] [Algebra k L]

lemma mulAlong_points (t : (torusProduct k U ↘ S).fieldPoints L) :
    gmPointsEquiv k L ((mulAlong k j).mapFieldPoints L t) =
      gmPointsEquiv k L (j.mapFieldPoints L ((fst k U).mapFieldPoints L t)) *
        gmPointsEquiv k L ((snd k U).mapFieldPoints L t) := by
  apply Units.ext
  simp only [Units.val_mul, gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, mulAlong_coord, map_mul]

def pairPoint (x : (U ↘ S).fieldPoints L) (y : (π₀).fieldPoints L) :
    (torusProduct k U ↘ S).fieldPoints L :=
  ⟨pullback.lift x.val y.val (x.property.trans y.property.symm), by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.lift_fst_assoc]
    exact x.property⟩

variable (z : Lˣ)

lemma snd_fibre (t : (torusProduct k U ↘ S).fieldPoints L)
    (ht : (mulAlong k j).mapFieldPoints L t = (gmPointsEquiv k L).symm z) :
    (snd k U).mapFieldPoints L t = (gmPointsEquiv k L).symm
      (z * (gmPointsEquiv k L (j.mapFieldPoints L ((fst k U).mapFieldPoints L t)))⁻¹) := by
  rw [Equiv.eq_symm_apply] at ht
  rw [Equiv.eq_symm_apply, ← ht, mulAlong_points, mul_comm _ (gmPointsEquiv k L
    ((snd k U).mapFieldPoints L t)), mul_inv_cancel_right]

/-- Projection identifies the fibre over `z` with the first factor on field points. -/
def fibreEquiv :
    {t // (mulAlong k j).mapFieldPoints L t = (gmPointsEquiv k L).symm z} ≃
      (U ↘ S).fieldPoints L := by
  refine Equiv.ofBijective (fun t ↦ (fst k U).mapFieldPoints L t.val) ⟨?_, ?_⟩
  · intro x y h
    change (fst k U).mapFieldPoints L x.val = (fst k U).mapFieldPoints L y.val at h
    apply Subtype.ext
    apply Subtype.ext
    apply pullback.hom_ext (f := U ↘ S) (g := π₀)
    · exact congrArg Subtype.val h
    · have hs := snd_fibre k j L z x.val x.property
      rw [h, ← snd_fibre k j L z y.val y.property] at hs
      exact congrArg Subtype.val hs
  · intro x
    let a := gmPointsEquiv k L (j.mapFieldPoints L x)
    let y := (gmPointsEquiv k L).symm (z * a⁻¹)
    let t := pairPoint k L x y
    have hx : (fst k U).mapFieldPoints L t = x := Subtype.ext (pullback.lift_fst _ _ _)
    have hy : (snd k U).mapFieldPoints L t = y := Subtype.ext (pullback.lift_snd _ _ _)
    refine ⟨⟨t, ?_⟩, hx⟩
    rw [Equiv.eq_symm_apply, mulAlong_points, hx, hy]
    change a * gmPointsEquiv k L ((gmPointsEquiv k L).symm (z * a⁻¹)) = z
    rw [Equiv.apply_symm_apply, mul_comm, inv_mul_cancel_right]

end Points

section Convolution

variable [Finite k] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]

/-- A lisse sheaf on a locally closed subscheme, to be extended by zero. -/
structure Kernel where
  X : Scheme.{u}
  [overBase : X.Over (Spec (CommRingCat.of k))]
  inc : X ⟶ gmScheme k
  [overInc : inc.IsOver (Spec (CommRingCat.of k))]
  [imm : IsImmersion inc]
  [qc : QuasiCompact inc]
  sheaf : WeilSheaf k l X
  lisse : sheaf.IsLisse

attribute [instance] Kernel.overBase Kernel.overInc Kernel.imm Kernel.qc

variable {k l} (A : Kernel k l) (B : WeilComplex k l (gmScheme k))

instance : LocallyOfFiniteType (A.X ↘ S) := by
  rw [← comp_over A.inc S]
  infer_instance

instance : QuasiCompact (A.X ↘ S) := by
  rw [← comp_over A.inc S]
  infer_instance

instance : IsSeparated (A.X ↘ S) := by
  rw [← comp_over A.inc S]
  infer_instance

/-- A lisse sheaf on the whole torus can be used directly as a kernel. -/
def onTorus (F : WeilSheaf k l G) (hF : F.IsLisse) : Kernel k l where
  X := G
  inc := 𝟙 G
  sheaf := F
  lisse := hF

/-- Extension by zero to the torus. -/
def Kernel.extend : WeilComplex k l G :=
  (WeilComplex.derivedLowerShriek k l A.inc).obj (WeilSheaf.toComplex.obj A.sheaf)

/-- Tensor of two inverse images, with the first factor lisse. -/
def tensorPullbacks {T X Y : Scheme.{u}} [T.Over S] [X.Over S] [Y.Over S]
    [LocallyOfFiniteType (T ↘ S)] (f : T ⟶ X) (s : T ⟶ Y) [f.IsOver S] [s.IsOver S]
    (F : WeilSheaf k l X) (h : F.IsLisse) (D : WeilComplex k l Y) : WeilComplex k l T :=
  (WeilComplex.tensorLisse ((WeilSheaf.upperStar f).obj F) (h.upperStar f)).obj
    ((WeilComplex.upperStar s).obj D)

section Pullbacks

variable {T X Y : Scheme.{u}} [T.Over (Spec (CommRingCat.of k))]
  [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of k))]
  [LocallyOfFiniteType (T ↘ Spec (CommRingCat.of k))]
  (f : T ⟶ X) (s : T ⟶ Y) [f.IsOver (Spec (CommRingCat.of k))]
  [s.IsOver (Spec (CommRingCat.of k))]
  (F : WeilSheaf k l X) (h : F.IsLisse) (D : WeilComplex k l Y)

theorem traceFunction_tensorPullbacks (n : ℕ)
    (x : (T ↘ S).fieldPoints (FiniteField.galoisExtension k n)) :
    (tensorPullbacks f s F h D).traceFunction n x =
      F.traceFunction n (f.mapFieldPoints _ x) * D.traceFunction n (s.mapFieldPoints _ x) := by
  rw [tensorPullbacks, WeilComplex.traceFunction_tensorLisse, WeilSheaf.traceFunction_upperStar,
    WeilComplex.traceFunction_upperStar]

theorem hasWeightsAtMost_tensorPullbacks [LocallyOfFiniteType (X ↘ S)]
    [LocallyOfFiniteType (Y ↘ S)] [QuasiCompact (T ↘ S)]
    {ι : PadicAlgCl l →+* ℂ} {a b : ℝ}
    (hF : F.IsMixedOfWeightsAtMost ι a) (hD : D.IsMixedOfWeightsAtMost ι b) :
    (tensorPullbacks f s F h D).IsMixedOfWeightsAtMost ι (a + b) := by
  intro i
  rw [add_assoc]
  have ht := (hF.upperStar f).tensorObj (h.upperStar f)
    (((hD i).upperStar s).of_iso (WeilComplex.homologySheafUpperStarIso s i D).symm)
  exact ht.of_iso (WeilComplex.homologySheafTensorLisseIso _ (h.upperStar f)
    ((WeilComplex.upperStar s).obj D) i).symm

/-- Restriction along a section of the first projection. -/
theorem upperStar_tensorPullbacks [LocallyOfFiniteType (X ↘ S)]
    (g : X ⟶ T) (r : X ⟶ Y) [g.IsOver S] [r.IsOver S]
    (hf : g ≫ f = 𝟙 X) (hs : g ≫ s = r) :
    Nonempty ((WeilComplex.upperStar g).obj (tensorPullbacks f s F h D) ≅
      (WeilComplex.tensorLisse F h).obj ((WeilComplex.upperStar r).obj D)) := by
  obtain ⟨t⟩ := WeilComplex.nonempty_iso_tensorLisse_comp_upperStar g _
    (h.upperStar f)
  have e : (WeilSheaf.upperStar g).obj ((WeilSheaf.upperStar f).obj F) ≅ F :=
    (WeilSheaf.upperStarCompIso g f).symm.app F ≪≫
      (WeilSheaf.upperStarCongr hf).app F ≪≫ (WeilSheaf.upperStarIdIso X).app F
  obtain ⟨a⟩ := WeilComplex.nonempty_iso_tensorLisse_of_iso e
    ((h.upperStar f).upperStar g) h
  have b : (WeilComplex.upperStar g).obj ((WeilComplex.upperStar s).obj D) ≅
      (WeilComplex.upperStar r).obj D :=
    (WeilComplex.upperStarCompIso g s).symm.app D ≪≫
      (WeilComplex.upperStarCongrIso hs).app D
  exact ⟨t.app ((WeilComplex.upperStar s).obj D) ≪≫ a.app _ ≪≫
    (WeilComplex.tensorLisse F h).mapIso b⟩

end Pullbacks

/-- Exterior tensor product on the support of the first factor. -/
def boxTensor : WeilComplex k l (torusProduct k A.X) :=
  tensorPullbacks (fst k A.X) (snd k A.X) A.sheaf A.lisse B

/-- Multiplicative convolution with compact supports. For `onTorus` the map is `gmMul`. -/
def multConv : WeilComplex k l G :=
  (WeilComplex.derivedLowerShriek k l (mulAlong k A.inc)).obj (boxTensor A B)

local notation "Lₙ" n => FiniteField.galoisExtension k n

/-- Fibre integration directly on the support of the first kernel. -/
theorem traceFunction_multConv_support {n : ℕ} (hn : n ≠ 0) (z : (Lₙ n)ˣ) :
    (multConv A B).traceFunction n (gmPoint k n z) =
      ∑ᶠ x : (A.X ↘ S).fieldPoints (Lₙ n), A.sheaf.traceFunction n x *
        B.traceFunction n (gmPoint k n (z * (gmPointsEquiv k (Lₙ n)
          (A.inc.mapFieldPoints (Lₙ n) x))⁻¹)) := by
  rw [multConv, WeilComplex.traceFunction_derivedLowerShriek _ _ hn,
    ← finsum_comp_equiv (fibreEquiv k A.inc (Lₙ n) z)]
  refine finsum_congr fun t ↦ ?_
  rw [boxTensor, traceFunction_tensorPullbacks, snd_fibre k A.inc _ z _ t.property]
  rfl

/-- The trace formula in every finite extension, including the zero stalks. -/
theorem traceFunction_multConv {n : ℕ} (hn : n ≠ 0)
    [Fintype (Lₙ n)] [DecidableEq (Lₙ n)] (z : (Lₙ n)ˣ) :
    (multConv A B).traceFunction n (gmPoint k n z) =
      ∑ x : (Lₙ n)ˣ, A.extend.traceFunction n (gmPoint k n x) *
        B.traceFunction n (gmPoint k n (z * x⁻¹)) := by
  classical
  let E := gmPointsEquiv k (Lₙ n)
  let e := fibreEquiv k A.inc (Lₙ n) z
  let := Fintype.ofFinite ((A.X ↘ S).fieldPoints (Lₙ n))
  let := Fintype.ofEquiv _ e.symm
  rw [multConv, WeilComplex.traceFunction_derivedLowerShriek _ _ hn]
  conv_lhs => unfold gmPoint
  rw [finsum_eq_sum_of_fintype]
  refine Fintype.sum_of_injective (fun t ↦ E (A.inc.mapFieldPoints _ (e t)))
    (E.injective.comp (A.inc.mapFieldPoints_injective.comp e.injective)) _ _ ?_ ?_
  · intro x hx
    have h : gmPoint k n x ∉ Set.range (A.inc.mapFieldPoints (Lₙ n)) := by
      rintro ⟨y, hy⟩
      apply hx
      refine ⟨e.symm y, ?_⟩
      dsimp only
      rw [Equiv.apply_symm_apply, hy]
      exact E.apply_symm_apply _
    rw [Kernel.extend, WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _ hn _ h,
      zero_mul]
  · intro t
    rw [boxTensor, traceFunction_tensorPullbacks, snd_fibre k A.inc _ z _ t.property]
    have he : gmPoint k n (E (A.inc.mapFieldPoints _ (e t))) =
        A.inc.mapFieldPoints _ (e t) := E.symm_apply_apply _
    rw [he, Kernel.extend, WeilComplex.traceFunction_derivedLowerShriek_mapFieldPoints _ _ hn,
      WeilComplex.traceFunction_toComplex]
    rfl

/-- Deligne's upper bound for the convolution of mixed inputs. -/
theorem hasWeightsAtMost_multConv {ι : PadicAlgCl l →+* ℂ} {a b : ℝ}
    (hA : A.sheaf.IsMixedOfWeightsAtMost ι a) (hB : B.IsMixedOfWeightsAtMost ι b) :
    (multConv A B).IsMixedOfWeightsAtMost ι (a + b) := by
  exact (hasWeightsAtMost_tensorPullbacks (fst k A.X) (snd k A.X) A.sheaf A.lisse B hA hB
    ).derivedLowerShriek (mulAlong k A.inc)

/-- The compactly supported fibre integral on the support of the first factor. -/
def oneIntegral : WeilComplex k l S :=
  (WeilComplex.derivedLowerShriek k l (A.X ↘ S)).obj
    ((WeilComplex.tensorLisse A.sheaf A.lisse).obj
      ((WeilComplex.upperStar (A.inc ≫ gmInv k)).obj B))

/-- Base change at the identity. The fibre is the graph of inversion. -/
theorem stalk_one_multConv :
    Nonempty ((WeilComplex.upperStar (gmOne k)).obj (multConv A B) ≅ oneIntegral A B) := by
  let g := graphInv k A.inc
  let f := fst k A.X
  let s := snd k A.X
  obtain ⟨bc⟩ := WeilComplex.nonempty_upperStar_derivedLowerShriek_iso
    (k₀ := k) (l := l) (isPullback_graphInv k A.inc)
  obtain ⟨t⟩ := upperStar_tensorPullbacks f s A.sheaf A.lisse B g (A.inc ≫ gmInv k)
    (graphInv_fst k A.inc) (graphInv_snd k A.inc)
  exact ⟨bc.app (boxTensor A B) ≪≫ (WeilComplex.derivedLowerShriek k l (A.X ↘ S)).mapIso t⟩

/-- In the full-support case the integral is `RΓ_c(G, F ⊗ inv^* B)`. -/
theorem stalk_one_multConv_onTorus (F : WeilSheaf k l G) (hF : F.IsLisse) :
    Nonempty ((WeilComplex.upperStar (gmOne k)).obj (multConv (onTorus F hF) B) ≅
      (WeilComplex.derivedLowerShriek k l π₀).obj
        ((WeilComplex.tensorLisse F hF).obj ((WeilComplex.upperStar (gmInv k)).obj B))) := by
  obtain ⟨e⟩ := stalk_one_multConv (onTorus F hF) B
  have b := (WeilComplex.upperStarCongrIso (k₀ := k) (l := l)
    (Category.id_comp (gmInv k))).app B
  have t := (WeilComplex.derivedLowerShriek k l π₀).mapIso
    ((WeilComplex.tensorLisse F hF).mapIso b)
  exact ⟨e ≪≫ t⟩

/-- In degree `i` the fibre integral has weights at most `a + b + i`. -/
theorem hasWeightsAtMost_oneIntegral {ι : PadicAlgCl l →+* ℂ} {a b : ℝ}
    (hA : A.sheaf.IsMixedOfWeightsAtMost ι a) (hB : B.IsMixedOfWeightsAtMost ι b)
    (i : ℤ) :
    ((WeilComplex.homologySheaf i).obj (oneIntegral A B)).HasWeightsAtMost ι (a + b + i) := by
  obtain ⟨e⟩ := stalk_one_multConv A B
  have h := (hasWeightsAtMost_multConv A B hA hB).upperStar (gmOne k)
  exact ((h.of_iso e) i).hasWeightsAtMost

end Convolution

section Mellin

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Multiplication in the group algebra of the units. -/
def conv (f g : Kˣ → ℂ) (z : Kˣ) : ℂ := ∑ x, f x * g (z * x⁻¹)

theorem mellinTransform_conv (f g : Kˣ → ℂ) (η : MulChar K ℂ) :
    mellinTransform (conv f g) η = mellinTransform f η * mellinTransform g η := by
  unfold mellinTransform conv
  rw [Finset.sum_mul]
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun y ↦ ?_
  change η x * f x * (η y * g y) = η ↑(y * x) * (f x * g (y * x * x⁻¹))
  rw [mul_inv_cancel_right, Units.val_mul, map_mul]
  ring

/-- The identity of the group algebra. -/
def delta (x : Kˣ) : ℂ := if x = 1 then 1 else 0

theorem mellinTransform_delta (η : MulChar K ℂ) : mellinTransform delta η = 1 := by
  simp [mellinTransform, delta]

theorem conv_delta (f : Kˣ → ℂ) : conv f delta = f := by
  funext z
  simp [conv, delta, mul_inv_eq_one]

variable {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)] (ι : PadicAlgCl l →+* ℂ)

/-- Complex trace in degree one, in multiplicative coordinates. -/
def trace (B : WeilComplex K l (gmScheme K)) (z : Kˣ) : ℂ :=
  ι (B.traceFunction 1 (gmBasePoint K z))

theorem trace_multConv (A : Kernel K l) (B : WeilComplex K l (gmScheme K)) :
    trace ι (multConv A B) = conv (trace ι A.extend) (trace ι B) := by
  classical
  let : Fintype (FiniteField.galoisExtension K 1) :=
    Fintype.ofEquiv K (NecklaceMC.degreeOneEquiv K).toEquiv
  let e := Units.mapEquiv (NecklaceMC.degreeOneEquiv K).toMulEquiv
  funext z
  change ι ((multConv A B).traceFunction 1 (gmPoint K 1 (e z))) = _
  rw [traceFunction_multConv A B one_ne_zero, map_sum]
  symm
  refine Fintype.sum_equiv e.toEquiv _ _ fun x ↦ ?_
  rw [map_mul]
  change _ * ι (B.traceFunction 1 (gmPoint K 1 (e (z * x⁻¹)))) = _
  rw [map_mul, map_inv]
  rfl

/-- The Mellin transform takes compactly supported convolution to multiplication. -/
theorem mellinTransform_multConv (A : Kernel K l) (B : WeilComplex K l (gmScheme K))
    (η : MulChar K ℂ) :
    mellinTransform (trace ι (multConv A B)) η =
      mellinTransform (trace ι A.extend) η * mellinTransform (trace ι B) η := by
  rw [trace_multConv, mellinTransform_conv]

/-- A finite string of geometric convolutions, with an arbitrary final complex. -/
def iteratedMultConv (As : List (Kernel K l)) (B : WeilComplex K l (gmScheme K)) :=
  As.foldr multConv B

theorem mellinTransform_iterated_multConv (As : List (Kernel K l))
    (B : WeilComplex K l (gmScheme K)) (η : MulChar K ℂ) :
    mellinTransform (trace ι (iteratedMultConv As B)) η =
      (As.map fun A ↦ mellinTransform (trace ι A.extend) η).prod *
        mellinTransform (trace ι B) η := by
  induction As with
  | nil => simp [iteratedMultConv]
  | cons A As ih =>
    change mellinTransform (trace ι (multConv A (iteratedMultConv As B))) η = _
    rw [mellinTransform_multConv, ih, List.map_cons, List.prod_cons, mul_assoc]

/-- Iteration at the level of traces allows arbitrary complexes, including the empty list. -/
theorem mellinTransform_foldr_trace (Bs : List (WeilComplex K l (gmScheme K)))
    (η : MulChar K ℂ) :
    mellinTransform ((Bs.map (trace ι)).foldr conv delta) η =
      (Bs.map fun B ↦ mellinTransform (trace ι B) η).prod := by
  induction Bs with
  | nil => exact mellinTransform_delta η
  | cons B Bs ih =>
    rw [List.map_cons, List.foldr_cons, mellinTransform_conv, ih, List.map_cons, List.prod_cons]

end Mellin

section Kernels

open LegendreSheaf TameCurveBound

variable (K : Type) [Field K]

local notation "Y" => legendreBase K
local notation "L₁" => FiniteField.galoisExtension K 1

theorem parameter_open : IsOpenImmersion (parameterMap K) := by
  have e : parameterMap K ≫ (gmOpen K).ι = puncturedAffineLineIncl K (punctures K) := by
    rw [parameterMap, gmOfUnit_ι]
    refine AffineSpace.hom_ext ?_ fun _ ↦ ?_
    · rw [affineLine.homOfSection, AffineSpace.homOfVector_over, comp_over]
    rw [affineLine.homOfSection, AffineSpace.homOfVector_appTop_coord]
    rfl
  have : IsOpenImmersion (parameterMap K ≫ (gmOpen K).ι) := by rw [e]; infer_instance
  exact IsOpenImmersion.of_comp _ (gmOpen K).ι

theorem parameter_qc : QuasiCompact (parameterMap K) := by
  let b := gmScheme K ↘ Spec (.of K)
  have : QuasiCompact (parameterMap K ≫ b) := by unfold b; rw [comp_over]; infer_instance
  exact QuasiCompact.of_comp _ b

variable [Fintype K] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- A lisse kernel on the twice-punctured affine line. -/
def fromParameter (F : WeilSheaf K l Y) (h : F.IsLisse) : Kernel K l where
  X := Y
  inc := parameterMap K
  imm := by have := parameter_open K; infer_instance
  qc := parameter_qc K
  sheaf := F
  lisse := h

variable {K} (ι : PadicAlgCl l →+* ℂ)

theorem trace_fromParameter (F : WeilSheaf K l Y) (h : F.IsLisse)
    (x : Kˣ) (hx : (x : K) ≠ 1) :
    trace ι (fromParameter K F h).extend x =
      ι (F.traceFunction 1 (legendreBasePoint K x x.ne_zero hx)) := by
  have := parameter_open K
  have := parameter_qc K
  have eq := parameterMap_point K x x.ne_zero hx
  rw [show Units.mk0 (x : K) x.ne_zero = x from Units.ext rfl] at eq
  unfold trace
  rw [← eq]
  exact congrArg ι ((WeilComplex.traceFunction_derivedLowerShriek_mapFieldPoints
    (parameterMap K) (WeilSheaf.toComplex.obj F) one_ne_zero _).trans
      (WeilComplex.traceFunction_toComplex _ _ _))

theorem trace_fromParameter_one (F : WeilSheaf K l Y) (h : F.IsLisse) :
    trace ι (fromParameter K F h).extend 1 = 0 := by
  have he : gmBasePoint K 1 ∉ Set.range ((parameterMap K).mapFieldPoints (L₁)) := by
    rintro ⟨y, hy⟩
    have hc := congrArg (fun t ↦ (gmPointsEquiv K (L₁) t).val) hy
    rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, parameterMap, gmOfUnit_coord, gmBasePoint, gmPoint,
      Equiv.apply_symm_apply, map_one, Units.val_one] at hc
    have hu := ((isUnit_parameter_sub_one K).map y.val.appTop.hom).map
      (Scheme.ΓSpecIso (.of (L₁))).hom.hom
    rw [map_sub, map_one, map_sub, map_one, hc, sub_self] at hu
    exact hu.ne_zero rfl
  have := parameter_open K
  have := parameter_qc K
  unfold trace
  rw [Kernel.extend, fromParameter, WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _
    one_ne_zero _ he, map_zero]

variable (K) (l)

omit [Fact (ringChar K ≠ l)] in
/-- A square root chosen to map to the positive real square root under the embedding. -/
theorem exists_rootUnit (ι : PadicAlgCl l →+* ℂ) :
    ∃ b : (PadicAlgCl l)ˣ, ι b = (Real.sqrt (Fintype.card K) : ℂ) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (Fintype.card K : PadicAlgCl l)
    (show 0 < 2 by decide)
  have hn : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at ha
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero ha.symm
  have e : ι a ^ 2 = (Real.sqrt (Fintype.card K) : ℂ) ^ 2 := by
    rw [← map_pow, ha, map_natCast, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
      Complex.ofReal_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e | e
  · exact ⟨Units.mk0 a hn, e⟩
  · exact ⟨Units.mk0 (-a) (neg_ne_zero.mpr hn), (map_neg ι a).trans (by rw [e, neg_neg])⟩

/-- Frobenius multiplier for the half Tate normalization. -/
def halfTwist (ι : PadicAlgCl l →+* ℂ) : (PadicAlgCl l)ˣ :=
  (exists_rootUnit K l ι).choose⁻¹

omit [Fact (ringChar K ≠ l)] in
theorem map_halfTwist (ι : PadicAlgCl l →+* ℂ) :
    ι (halfTwist K l ι) = (Real.sqrt (Fintype.card K) : ℂ)⁻¹ := by
  rw [halfTwist, Units.val_inv_eq_inv_val, map_inv₀, (exists_rootUnit K l ι).choose_spec]

variable [Fact (ringChar K ≠ 2)]

/-- The Jacobi line, normalized to have weight minus one. -/
def jacobiKernel (ι : PadicAlgCl l →+* ℂ) : Kernel K l :=
  fromParameter K ((quadraticKummerPullback l (complementMap K)).constantTwist
    (halfTwist K l ι)) (WeilSheaf.isLisse_constantTwist.mpr
      (isLisse_quadraticKummerPullback _ _))

/-- The signed Legendre kernel with Frobenius multiplier `-1/q`. -/
def legendreKernel (ι : PadicAlgCl l →+* ℂ) : Kernel K l :=
  fromParameter K ((KatzMC.kummerTwist (complementMap K)
    (legendreSheaf K l)).constantTwist (-(halfTwist K l ι ^ 2)))
    (WeilSheaf.isLisse_constantTwist.mpr
      (KatzMC.isLisse_kummerTwist _ (isLisse_legendreSheaf K l)))

variable {K l}

/-- Multiplication by the quadratic line on the input coordinate. -/
def quadTwist (A : Kernel K l) : Kernel K l where
  X := A.X
  inc := A.inc
  sheaf := KatzMC.kummerTwist A.inc A.sheaf
  lisse := KatzMC.isLisse_kummerTwist _ A.lisse

omit [Fact (ringChar K ≠ 2)] in
private lemma sqrt_sq :
    (Real.sqrt (Fintype.card K) : ℂ) ^ 2 = (Fintype.card K : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

theorem isPure_jacobiKernel :
    (jacobiKernel K l ι).sheaf.IsPunctuallyPureOfWeight ι (-1) := by
  have hq : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have h := (isPunctuallyPureOfWeight_quadraticKummerPullback l (complementMap K) ι
    ).constantTwist (b := halfTwist K l ι) (c := -1) (by
      rw [map_halfTwist, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Nat.card_eq_fintype_card, Real.sqrt_eq_rpow,
        ← Real.rpow_neg (by positivity), Real.logb_rpow (by positivity) hq.ne']
      ring)
  rw [zero_add] at h
  exact h

theorem isPure_legendreKernel :
    (legendreKernel K l ι).sheaf.IsPunctuallyPureOfWeight ι (-1) := by
  have hq : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have h := (KatzMC.isPunctuallyPureOfWeight_kummerTwist (complementMap K)
    (isPunctuallyPureOfWeight_legendreSheaf K l ι)).constantTwist
      (b := -(halfTwist K l ι ^ 2)) (c := -2) (by
        rw [Units.val_neg, Units.val_pow_eq_pow_val, map_neg, map_pow, map_halfTwist,
          inv_pow, sqrt_sq, norm_neg, norm_inv, Complex.norm_natCast, Nat.card_eq_fintype_card,
          Real.logb_inv, Real.logb_self_eq_one hq]
        norm_num)
  norm_num at h
  exact h

variable [DecidableEq K]

local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)

/-- A twist in the kernel translates the Mellin variable, even at exceptional characters. -/
theorem trace_quadTwist (A : Kernel K l) (x : Kˣ) :
    trace ι (quadTwist A).extend x = χ x * trace ι A.extend x := by
  change ι (((WeilComplex.derivedLowerShriek K l A.inc).obj (WeilSheaf.toComplex.obj
    (KatzMC.kummerTwist A.inc A.sheaf))).traceFunction 1 (gmBasePoint K x)) = _
  by_cases hx : gmBasePoint K x ∈ Set.range (A.inc.mapFieldPoints (L₁))
  · obtain ⟨y, hy⟩ := hx
    unfold trace
    rw [← hy]
    unfold Kernel.extend
    rw [WeilComplex.traceFunction_derivedLowerShriek_mapFieldPoints _ _ one_ne_zero,
      WeilComplex.traceFunction_derivedLowerShriek_mapFieldPoints _ _ one_ne_zero,
      WeilComplex.traceFunction_toComplex, WeilComplex.traceFunction_toComplex,
      KatzMC.traceFunction_kummerTwist, quadraticKummerPullback, WeilSheaf.traceFunction_upperStar,
      hy, traceFunction_quadraticKummerSheaf_one, map_mul, map_intCast]
    rfl
  · unfold trace Kernel.extend
    rw [WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _ one_ne_zero _ hx,
      WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _ one_ne_zero _ hx,
      map_zero, mul_zero]

theorem mellinTransform_quadTwist (A : Kernel K l) (η : MulChar K ℂ) :
    mellinTransform (trace ι (quadTwist A).extend) η =
      mellinTransform (trace ι A.extend) (η * χ) := by
  simp only [mellinTransform, trace_quadTwist, MulChar.mul_apply, mul_assoc]

theorem trace_jacobiKernel (x : Kˣ) :
    trace ι (jacobiKernel K l ι).extend x = χ (1 - x.val) /
      (Real.sqrt (Fintype.card K) : ℂ) := by
  by_cases hx : x.val = 1
  · rw [jacobiKernel, show x = 1 from Units.ext hx, trace_fromParameter_one]
    simp
  rw [jacobiKernel, trace_fromParameter _ _ _ x hx, WeilSheaf.traceFunction_constantTwist,
    pow_one, quadraticKummerPullback, WeilSheaf.traceFunction_upperStar, complementMap_point,
    traceFunction_quadraticKummerSheaf_one, map_mul, map_halfTwist, map_intCast, div_eq_inv_mul]
  rfl

theorem mellinTransform_jacobiKernel (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    mellinTransform (trace ι (jacobiKernel K l ι).extend) η = jacobiPhase K hq η := by
  rw [mellinTransform, jacobiPhase, jacobiSum, Finset.sum_div]
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ ?_
  · intro x hx
    have h : x = 0 := by
      by_contra h
      exact hx ⟨Units.mk0 x h, rfl⟩
    simp [h, MulChar.map_zero]
  · intro x
    rw [trace_jacobiKernel, mul_div_assoc]

theorem mellinTransform_legendreKernel (η : MulChar K ℂ) :
    mellinTransform (trace ι (legendreKernel K l ι).extend) η = twistedMellin ι η := by
  rw [mellinTransform, twistedMellin, Finset.sum_erase_eq_sub (by simp),
    Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp only [ne_eq, not_true_eq_false, and_false, false_and, dite_false, sub_zero,
    Finset.mul_sum]
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ ?_
  · intro x hx
    have h : x = 0 := by
      by_contra h
      exact hx ⟨Units.mk0 x h, rfl⟩
    simp [h]
  intro x
  by_cases hx : x.val = 1
  · rw [legendreKernel, show x = 1 from Units.ext hx, trace_fromParameter_one]
    simp
  rw [legendreKernel, trace_fromParameter _ _ _ x hx, dite_eq_left ⟨x.ne_zero, hx⟩,
    WeilSheaf.traceFunction_constantTwist, pow_one, Units.val_neg, Units.val_pow_eq_pow_val,
    KatzMC.traceFunction_kummerTwist, quadraticKummerPullback, WeilSheaf.traceFunction_upperStar,
    complementMap_point, traceFunction_quadraticKummerSheaf_one, traceFunction_legendreSymPower,
    symTrace, map_mul, map_mul, map_neg, map_pow, map_halfTwist, inv_pow, sqrt_sq, map_intCast]
  change _ * (_ * ((quadraticChar K (1 - x.val) : ℂ) * _)) = _
  ring

theorem mellinTransform_twistedLegendreKernel (η : MulChar K ℂ) :
    mellinTransform (trace ι (quadTwist (legendreKernel K l ι)).extend) η =
      twistedMellin ι (η * χ) := by
  rw [mellinTransform_quadTwist, mellinTransform_legendreKernel]

end Kernels

section Iteration

open Polynomial Chebyshev

variable (K : Type) [Field K] [Fintype K] (l : ℕ) [Fact l.Prime] [Fact (ringChar K ≠ l)]

/-- The skyscraper at the identity gives the empty convolution. -/
def unitComplex : WeilComplex K l (gmScheme K) :=
  (WeilComplex.derivedLowerShriek K l (gmOne K)).obj
    (WeilSheaf.toComplex.obj (WeilSheaf.adicConstant K l (Spec (.of K))))

variable {K l} (ι : PadicAlgCl l →+* ℂ) [DecidableEq K]

theorem trace_unitComplex : trace ι (unitComplex K l) = delta := by
  let L := FiniteField.galoisExtension K 1
  let S₀ := Spec (CommRingCat.of K)
  have h (y : (S₀ ↘ S₀).fieldPoints L) :
      (gmOne K).mapFieldPoints L y = gmBasePoint K 1 := by
    apply (gmPointsEquiv K L).injective
    rw [gmBasePoint, gmPoint, Equiv.apply_symm_apply, map_one]
    apply Units.ext
    rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, gmOne, gmOfUnit_coord, map_one, map_one, Units.val_one]
  funext x
  unfold trace unitComplex delta
  split_ifs with hx
  · subst x
    let y : (S₀ ↘ S₀).fieldPoints L :=
      ⟨Spec.map (CommRingCat.ofHom (algebraMap K L)), Category.comp_id _⟩
    rw [← h y, WeilComplex.traceFunction_derivedLowerShriek_mapFieldPoints _ _ one_ne_zero,
      WeilComplex.traceFunction_toComplex, WeilSheaf.traceFunction_adicConstant, map_one]
  have hn : gmBasePoint K x ∉ Set.range ((gmOne K).mapFieldPoints L) := by
    rintro ⟨y, hy⟩
    have e := hy.symm.trans (h y)
    rw [gmBasePoint, gmBasePoint, gmPoint, gmPoint, Equiv.apply_eq_iff_eq] at e
    exact hx ((Units.mapEquiv (NecklaceMC.degreeOneEquiv K).toMulEquiv).injective e)
  rw [WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _ one_ne_zero _ hn,
    map_zero]

omit [DecidableEq K] in
theorem mixed_unitComplex :
    (unitComplex K l).IsMixedOfWeightsAtMost ι 0 := by
  apply WeilComplex.IsMixedOfWeightsAtMost.derivedLowerShriek
  rw [WeilComplex.isMixedOfWeightsAtMost_toComplex_iff]
  exact WeilSheaf.IsPunctuallyPureOfWeight.isMixedOfWeightsAtMost
    WeilSheaf.isPunctuallyPureOfWeight_adicConstant

/-- A finite integral linear combination of complexes, used only through its trace. -/
abbrev Combination (K : Type) [Field K] [Finite K] (l : ℕ) [Fact l.Prime]
    [Fact (ringChar K ≠ l)] := List (ℤ × WeilComplex K l (gmScheme K))

/-- Trace of an integral linear combination. -/
def sumTrace (D : Combination K l) : Kˣ → ℂ :=
  fun x ↦ (D.map fun d ↦ (d.1 : ℂ) * trace ι d.2 x).sum

/-- Prepend one factor to every convolution in a linear combination. -/
def prepend (A : Kernel K l) (D : Combination K l) : Combination K l :=
  D.map fun d ↦ (d.1, multConv A d.2)

/-- Change the signs of the coefficients. -/
def negate (D : Combination K l) : Combination K l := D.map fun d ↦ (-d.1, d.2)

/-- The integral recurrence for `U_m(t/2)`, acting on a linear combination of convolutions. -/
def chebyshev (A : Kernel K l) (D : Combination K l) : ℕ → Combination K l
  | 0 => D
  | 1 => prepend A D
  | m + 2 => prepend A (chebyshev A D (m + 1)) ++ negate (chebyshev A D m)

variable (η : MulChar K ℂ)

theorem mellinTransform_sumTrace (D : Combination K l) :
    mellinTransform (sumTrace ι D) η =
      (D.map fun d ↦ (d.1 : ℂ) * mellinTransform (trace ι d.2) η).sum := by
  induction D with
  | nil => simp [mellinTransform, sumTrace]
  | cons d D ih =>
    simp only [mellinTransform, sumTrace, List.map_cons, List.sum_cons,
      mul_add, Finset.sum_add_distrib] at ih ⊢
    rw [ih, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _)

theorem mellinTransform_prepend (A : Kernel K l) (D : Combination K l) :
    mellinTransform (sumTrace ι (prepend A D)) η =
      mellinTransform (trace ι A.extend) η * mellinTransform (sumTrace ι D) η := by
  simp only [mellinTransform_sumTrace, prepend, List.map_map, Function.comp_def,
    mellinTransform_multConv]
  induction D with
  | nil => simp
  | cons d D ih => simp only [List.map_cons, List.sum_cons, mul_add, ih, mul_left_comm]

theorem mellinTransform_sub (C D : Combination K l) :
    mellinTransform (sumTrace ι (C ++ negate D)) η =
      mellinTransform (sumTrace ι C) η - mellinTransform (sumTrace ι D) η := by
  simp only [mellinTransform_sumTrace, List.map_append, List.sum_append, negate, List.map_map,
    Function.comp_def, Int.cast_neg, neg_mul, sub_eq_add_neg]
  congr 1
  induction D with
  | nil => simp
  | cons d D ih => simp only [List.map_cons, List.sum_cons, ih, neg_add]

theorem mellinTransform_chebyshev (A : Kernel K l) (D : Combination K l) (m : ℕ) :
    mellinTransform (sumTrace ι (chebyshev A D m)) η =
      (U ℂ m).eval (mellinTransform (trace ι A.extend) η / 2) *
        mellinTransform (sumTrace ι D) η := by
  induction m using Nat.twoStepInduction with
  | zero => simp [chebyshev]
  | one =>
    rw [chebyshev, mellinTransform_prepend]
    simp only [Nat.cast_one, U_one, eval_mul, eval_ofNat, eval_X]
    ring
  | more m h₀ h₁ =>
    rw [chebyshev, mellinTransform_sub, mellinTransform_prepend, h₀, h₁]
    push_cast
    rw [U_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
    ring

variable [Fact (ringChar K ≠ 2)]

local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)

/-- Negative powers use the quadratic twist, keeping the exceptional coefficients bounded. -/
def phaseKernel (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    [Fact (ringChar K ≠ l)] (ι : PadicAlgCl l →+* ℂ) (j : ℤ) : Kernel K l :=
  if j < 0 then quadTwist (jacobiKernel K l ι) else jacobiKernel K l ι

/-- The compactly supported power for either sign of the exponent. -/
def phasePower (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    [Fact (ringChar K ≠ l)] (ι : PadicAlgCl l →+* ℂ) (j : ℤ) :=
  iteratedMultConv (List.replicate j.natAbs (phaseKernel K ι j)) (unitComplex K l)

theorem mellinTransform_phasePower (hq : Fintype.card K % 4 = 1) (j : ℤ) :
    mellinTransform (trace ι (phasePower K ι j)) η =
      (jacobiPhase K hq (if j < 0 then η * χ else η)) ^ j.natAbs := by
  rw [phasePower, mellinTransform_iterated_multConv, trace_unitComplex, mellinTransform_delta,
    mul_one, List.map_replicate, List.prod_replicate]
  unfold phaseKernel
  split
  · rw [mellinTransform_quadTwist, mellinTransform_jacobiKernel ι hq]
  · rw [mellinTransform_jacobiKernel ι hq]

theorem mellinTransform_phasePower_of_admissible (hq : Fintype.card K % 4 = 1)
    (j : ℤ) (ha : η ^ 4 ≠ 1) :
    mellinTransform (trace ι (phasePower K ι j)) η = jacobiPhase K hq η ^ j := by
  rw [mellinTransform_phasePower ι η hq]
  split_ifs with hj
  · have h := Mellin.jacobiPhase_mul_twist K hq ha
    have hi : jacobiPhase K hq (η * χ) = (jacobiPhase K hq η)⁻¹ :=
      eq_inv_of_mul_eq_one_right h
    rw [hi, inv_pow, ← zpow_natCast, Int.natCast_natAbs, abs_of_neg hj, zpow_neg, inv_inv]
  · rw [← zpow_natCast, Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hj)]

/-- The exact virtual object for the two Chebyshev factors and the phase. -/
def marginalTerms (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    [Fact (ringChar K ≠ l)] (ι : PadicAlgCl l →+* ℂ) (m n : ℕ) (j : ℤ) : Combination K l :=
  chebyshev (legendreKernel K l ι)
    (chebyshev (quadTwist (legendreKernel K l ι)) [(1, phasePower K ι j)] n) m

theorem mellinTransform_marginalTerms (m n : ℕ) (j : ℤ) :
    mellinTransform (sumTrace ι (marginalTerms K ι m n j)) η =
      (U ℂ m).eval (twistedMellin ι η / 2) *
      (U ℂ n).eval (twistedMellin ι (η * χ) / 2) *
      mellinTransform (trace ι (phasePower K ι j)) η := by
  rw [marginalTerms, mellinTransform_chebyshev, mellinTransform_chebyshev,
    mellinTransform_legendreKernel, mellinTransform_twistedLegendreKernel, mul_assoc]
  simp [mellinTransform_sumTrace]

end Iteration

section CoefficientBounds

open Polynomial Chebyshev

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)

/-- The two exceptional Jacobi sums have modulus one before normalization. -/
theorem norm_jacobiPhase_le_one (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    ‖jacobiPhase K hq η‖ ≤ 1 := by
  have hc : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr
      (quadraticChar_ne_one (Basic.ringChar_ne_two_of_card_mod_four hq))
  have hi : MulChar.IsQuadratic χ := (quadraticChar_isQuadratic K).comp _
  have hq' : 1 ≤ Real.sqrt (Fintype.card K) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (Fintype.one_lt_card (α := K)).le)
  rw [jacobiPhase, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_one_of_le₀ _ (Real.sqrt_nonneg _)
  by_cases h : η = 1
  · rwa [h, jacobiSum_one_nontrivial hc, norm_neg, norm_one]
  by_cases h' : η * χ = 1
  · have e : η = χ := (eq_inv_of_mul_eq_one_left h').trans hi.inv
    have he := jacobiSum_nontrivial_inv hc
    rw [hi.inv] at he
    rw [e, he, norm_neg]
    have hn : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_sq, one_pow, map_one]
    have hm := congrArg norm hn
    rw [norm_pow, norm_one] at hm
    exact (show ‖χ (-1)‖ ≤ 1 by nlinarith).trans hq'
  have hchar : ringChar ℂ ≠ ringChar K := by
    simpa only [ringChar.eq_zero] using (CharP.ringChar_ne_zero_of_finite K).symm
  have hp := jacobiSum_mul_jacobiSum_inv hchar h hc h'
  have he : starRingEnd ℂ (jacobiSum η χ) = jacobiSum η⁻¹ χ := by
    have hs (φ : MulChar K ℂ) (x : K) : starRingEnd ℂ (φ x) = φ⁻¹ x :=
      MulChar.star_apply' φ x
    simp only [jacobiSum, map_sum, map_mul, hs, hi.inv]
  rw [hi.inv, ← he] at hp
  have hn := congrArg norm hp
  rw [norm_mul, Complex.norm_conj, Complex.norm_natCast, ← sq] at hn
  rw [← hn, Real.sqrt_sq (norm_nonneg _)]

/-- The Euler characteristic and geometric irreducibility apply over arbitrary finite fields. -/
theorem norm_mellinSignedSum_le_two (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    ‖mellinSignedSum K hq η‖ ≤ 2 := by
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ξ, hξ, -⟩ := exists_lift_mulChar K ι η
  exact norm_mellinSignedSum_le_two_of_tame_eulerChar ξ ι hq η hξ
    (LegendreIrred.isGeometricallyIrreducible_legendreSheaf K 2)
    (MellinModTwoEuler.eulerChar_mellinLegendreSheaf_two K ξ)

/-- A bound valid at the endpoints as well. -/
theorem norm_eval_U_le {z : ℂ} (hr : starRingEnd ℂ z = z) (hz : ‖z‖ ≤ 2) (m : ℕ) :
    ‖(U ℂ m).eval (z / 2)‖ ≤ (m : ℝ) + 1 := by
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.mp hr
  rw [Complex.norm_real, Real.norm_eq_abs] at hz
  have ha : |r / 2| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have ht (a : ℤ) : |(T ℝ a).eval (r / 2)| ≤ 1 := by
    have he := Real.cos_arccos (abs_le.mp ha).1 (abs_le.mp ha).2
    rw [← he, T_real_cos]
    exact Real.abs_cos_le_one _
  rw [show (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) by push_cast; rfl, ← complex_ofReal_eval_U,
    Complex.norm_real, Real.norm_eq_abs]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, Nat.cast_succ, U_eq_X_mul_U_add_T, eval_add, eval_mul, eval_X]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) ha).trans ih)) (ht _))

variable [Fact (ringChar K ≠ 2)] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]
  (ι : PadicAlgCl l →+* ℂ) (hq : Fintype.card K % 4 = 1)
include hq

theorem norm_U_twistedMellin_le (η : MulChar K ℂ) (m : ℕ) :
    ‖(U ℂ m).eval (twistedMellin ι η / 2)‖ ≤ (m : ℝ) + 1 := by
  have he : twistedMellin ι η = mellinSignedSum K hq η :=
    (mellinSignedSum_eq_traceFunction ι hq η).symm
  rw [he]
  exact norm_eval_U_le (mellinSignedSum_real_of_quad hq η) (norm_mellinSignedSum_le_two hq η) m

theorem norm_mellinTransform_phasePower_le (j : ℤ) (η : MulChar K ℂ) :
    ‖mellinTransform (trace ι (phasePower K ι j)) η‖ ≤ 1 := by
  rw [mellinTransform_phasePower ι η hq, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_jacobiPhase_le_one hq _)

/-- The deleted-character estimate holds for every character. -/
theorem norm_mellinTransform_marginalTerms_le (m n : ℕ) (j : ℤ) (η : MulChar K ℂ) :
    ‖mellinTransform (sumTrace ι (marginalTerms K ι m n j)) η‖ ≤ (m + 1 : ℝ) * (n + 1 : ℝ) := by
  rw [mellinTransform_marginalTerms, norm_mul, norm_mul]
  exact (mul_le_of_le_one_right (by positivity)
    (norm_mellinTransform_phasePower_le ι hq j η)).trans
    (mul_le_mul (norm_U_twistedMellin_le ι hq η m)
      (norm_U_twistedMellin_le ι hq (η * χ) n) (norm_nonneg _) (by positivity))

end CoefficientBounds

section Phase

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)] (ι : PadicAlgCl l →+* ℂ)

local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)
local notation "q" => Fintype.card K
local notation "J" => trace ι (Kernel.extend (jacobiKernel K l ι))

omit [DecidableEq K] in
theorem mixed_phasePower (j : ℤ) :
    (phasePower K ι j).IsMixedOfWeightsAtMost ι (-(j.natAbs : ℝ)) := by
  have h : (phaseKernel K ι j).sheaf.IsPunctuallyPureOfWeight ι (-1) := by
    by_cases hj : j < 0
    · rw [phaseKernel, ite_eq_left hj]
      exact KatzMC.isPunctuallyPureOfWeight_kummerTwist (jacobiKernel K l ι).inc
        (isPure_jacobiKernel ι)
    · rw [phaseKernel, ite_eq_right hj]
      exact isPure_jacobiKernel ι
  unfold phasePower
  generalize j.natAbs = d
  induction d with
  | zero => simpa [iteratedMultConv] using mixed_unitComplex (K := K) ι
  | succ d ih =>
    rw [List.replicate_succ, Nat.cast_succ, add_comm, neg_add]
    exact hasWeightsAtMost_multConv _ _ h.isMixedOfWeightsAtMost ih

/-- The normalized Jacobi kernel raised to a nonnegative convolution power. -/
def jacobiPower (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
    [Fact (ringChar K ≠ l)] (ι : PadicAlgCl l →+* ℂ) : ℕ → Kˣ → ℂ
  | 0 => delta
  | d + 1 => conv (trace ι (jacobiKernel K l ι).extend) (jacobiPower K ι d)

theorem trace_phasePower (j : ℤ) (x : Kˣ) :
    trace ι (phasePower K ι j) x =
      (if j < 0 then χ x else 1) * jacobiPower K ι j.natAbs x := by
  unfold phasePower
  generalize j.natAbs = d
  induction d generalizing x with
  | zero =>
    simp only [List.replicate_zero, iteratedMultConv, List.foldr_nil, trace_unitComplex,
      jacobiPower, delta]
    split_ifs <;> simp_all
  | succ d ih =>
    rw [List.replicate_succ]
    change trace ι (multConv _ (iteratedMultConv _ _)) x = _
    rw [trace_multConv, jacobiPower, conv, conv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ih]
    unfold phaseKernel
    split
    · rw [trace_quadTwist, ← mul_assoc, mul_right_comm (χ a), ← map_mul,
        ← Units.val_mul, mul_comm a, inv_mul_cancel_right, mul_assoc]
    · simp

/-- The identity trace is independent of the sign of the exponent. -/
theorem trace_phasePower_one (j : ℤ) :
    trace ι (phasePower K ι j) 1 = jacobiPower K ι j.natAbs 1 := by
  simp [trace_phasePower]

theorem jacobiPower_one : jacobiPower K ι 1 = J := by
  rw [jacobiPower, jacobiPower, conv_delta]

theorem jacobiPower_one_one : jacobiPower K ι 1 1 = 0 := by
  rw [jacobiPower_one, jacobiKernel, trace_fromParameter_one]

variable (hq : Fintype.card K % 4 = 1)

omit [Fact (ringChar K ≠ 2)] in
include hq in
private lemma chi_sub (a b : K) : χ (a - b) = χ (b - a) := by
  simp only [MulChar.ringHomComp_apply, Basic.quadraticChar_sub_comm hq a b]

omit [Fact (ringChar K ≠ 2)] in
private lemma chi_inv (x : K) : χ x⁻¹ = χ x := by
  have hi : MulChar.IsQuadratic χ := (quadraticChar_isQuadratic K).comp _
  rw [← MulChar.inv_apply', hi.inv]

include hq in
/-- The square recovers the unshifted cubic sum even at the singular parameter. -/
theorem jacobiPower_two (z : Kˣ) :
    jacobiPower K ι 2 z = (q : ℂ)⁻¹ *
      ∑ x : K, χ (x * (x - 1) * (x - z.val)) := by
  rw [jacobiPower, jacobiPower_one, conv, Finset.mul_sum]
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ ?_
  · intro x hx
    have h : x = 0 := by
      by_contra h
      exact hx ⟨Units.mk0 x h, rfl⟩
    simp [h, MulChar.map_zero]
  intro x
  have he : 1 - ↑(z * x⁻¹) = (x.val - z.val) * x.val⁻¹ := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, sub_mul, mul_inv_cancel₀ x.ne_zero]
  rw [trace_jacobiKernel, trace_jacobiKernel, div_mul_div_comm, ← sq, sqrt_sq,
    he, chi_sub hq 1 x.val, map_mul χ _ x.val⁻¹, chi_inv, map_mul χ (_ * _), map_mul]
  ring

include hq in
theorem jacobiPower_two_one : jacobiPower K ι 2 1 = -(q : ℂ)⁻¹ := by
  rw [jacobiPower_two ι hq, Units.val_one]
  have h : ∑ x : K, χ (x * (x - 1) * (x - 1)) = -1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : K))]
    have he : ∑ x ∈ Finset.univ.erase (1 : K), χ (x * (x - 1) * (x - 1)) =
        ∑ x ∈ Finset.univ.erase (1 : K), χ x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [mul_assoc, ← sq, map_mul]
      have hs : χ ((x - 1) ^ 2) = 1 := by
        simp [quadraticChar_sq_one' (sub_ne_zero.mpr (Finset.mem_erase.mp hx).1)]
      rw [hs, mul_one]
    have hz : ∑ x : K, χ x = 0 := by
      rw [show (∑ x : K, χ x) = (Int.castRingHom ℂ) (∑ x : K, quadraticChar K x) by
        rw [map_sum]; rfl, quadraticChar_sum_zero (Basic.ringChar_ne_two_of_card_mod_four hq),
        map_zero]
    rw [he, Finset.sum_erase_eq_sub (Finset.mem_univ _), hz]
    simp [MulChar.map_zero]
  rw [h, mul_neg_one]

include hq in
/-- Closing a triangle gives the quadratic Mellin coefficient of the Legendre kernel. -/
theorem jacobiPower_three_one :
    jacobiPower K ι 3 1 = mellinSignedSum K hq χ / (Real.sqrt q : ℂ) := by
  rw [jacobiPower, conv, mellinSignedSum, Finset.sum_erase_eq_sub (by simp),
    Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, sub_zero,
    MulChar.map_zero, one_mul]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Fintype.sum_of_injective (fun x : Kˣ ↦ (x⁻¹).val)
    (Units.val_injective.comp inv_injective) _ _ ?_ ?_
  · intro x hx
    have h : x = 0 := by
      by_contra h
      exact hx ⟨(Units.mk0 x h)⁻¹, by dsimp only; rw [inv_inv]; rfl⟩
    simp [h, MulChar.map_zero]
  intro x
  have he : 1 - x.val = ((x⁻¹).val - 1) * x.val := by
    rw [sub_mul, Units.inv_mul, one_mul]
  have hc : χ (1 - x.val) = χ (x⁻¹).val * χ (1 - (x⁻¹).val) := by
    rw [he, map_mul, chi_sub hq _ 1, mul_comm, Units.val_inv_eq_inv_val, chi_inv]
  rw [trace_jacobiKernel, jacobiPower_two ι hq, hc]
  simp only [MulChar.ringHomComp_apply, eq_intCast]
  ring

end Phase

section FourthPower

open LegendreSheaf TameCurveBound LegendreSymEuler

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)
local notation "q" => Fintype.card K
local notation "E" => PadicAlgCl 2
local notation "Y" => legendreBase K

/-- The full cubic sum, including the two singular parameters. -/
def cubic (x : K) : ℂ := ∑ t : K, χ (t * (t - 1) * (t - x))

private lemma cubic_complement (hq : q % 4 = 1) (x : K) : cubic (1 - x) = cubic x := by
  unfold cubic
  refine Fintype.sum_equiv (Equiv.subLeft 1) _ _ fun t ↦ ?_
  change _ = χ ((1 - t) * (1 - t - 1) * (1 - t - x))
  rw [show (1 - t) * (1 - t - 1) * (1 - t - x) =
    (-1) * (t * (t - 1) * (t - (1 - x))) by ring, map_mul χ (-1)]
  have he : χ (-1) = 1 := by
    rw [MulChar.ringHomComp_apply, Basic.quadraticChar_neg_one_of_card_mod_four hq, map_one]
  rw [he, one_mul]

private lemma conv_assoc (f g h : Kˣ → ℂ) : conv (conv f g) h = conv f (conv g h) := by
  funext z
  simp only [conv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  symm
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun y ↦ ?_
  change f x * (g y * h (z * x⁻¹ * y⁻¹)) = f x * g (y * x * x⁻¹) * h (z * (y * x)⁻¹)
  rw [mul_inv_cancel_right, mul_assoc, mul_inv_rev, mul_assoc]

variable [Fact (ringChar K ≠ 2)]

local notation "M₂" => mellinLegendreSymPower K 2 1 2

open ProEtale in
private lemma remove_constant {X : Scheme} {L N : AdicSheaf 2 X} (e : L ≅ AdicSheaf.unit 2 X)
    (h : IsIrreducibleAdicLocalSystem N) :
    IsIrreducibleAdicLocalSystem
      ((AdicSheaf.ihom ((AdicSheaf.ihom L).obj (AdicSheaf.unit 2 X))).obj N) := by
  let a := (Mod.ihomMapIso e.symm).app (AdicSheaf.unit 2 X) ≪≫ Mod.ihomRegularIso.app _
  exact h.of_iso ((Mod.ihomMapIso a.symm).app N ≪≫ Mod.ihomRegularIso.app N).symm

omit [DecidableEq K] [Fintype K] in
private lemma irred_signed_square [Finite K] : (M₂).IsGeometricallyIrreducible := by
  obtain ⟨e⟩ := nonempty_iso_kummerSheaf_one K 2
  let a : parameterLine K 2 1 ≅ WeilSheaf.adicConstant K 2 Y :=
    (WeilSheaf.upperStar (parameterMap K)).mapIso e ≪≫ WeilSheaf.upperStarAdicConstantIso _
  have h := NecklaceMC.isGeometricallyIrreducible_kummerTwist (complementMap K)
    (LegendreSymIrred.isGeometricallyIrreducible_legendreSymPower K 2 2)
  exact remove_constant (L := (parameterLine K 2 1).obj.carrier)
    ((WeilSheaf.carrierFunctor K 2 _).mapIso a) h

private lemma trace_signed_square (e : E →+* ℂ) (a : K) (ha : a ≠ 0) (hb : a ≠ 1) :
    e ((M₂).traceFunction 1 (legendreBasePoint K a ha hb)) =
      χ (1 - a) * (cubic a ^ 2 - q) := by
  rw [mellinLegendreSymPower, WeilSheaf.traceFunction_tensorObj, parameterLine,
    WeilSheaf.traceFunction_upperStar, parameterMap_point, traceFunction_kummerSheaf,
    MulChar.one_apply_coe, mul_one, KatzMC.traceFunction_kummerTwist, quadraticKummerPullback,
    WeilSheaf.traceFunction_upperStar, complementMap_point, traceFunction_quadraticKummerSheaf_one,
    traceFunction_legendreSymPower, symTrace, symTrace, symTrace, mul_one,
    Nat.card_eq_fintype_card, map_mul, map_sub, map_mul, map_intCast, map_natCast,
    map_traceFunction_legendreSheaf]
  simp only [cubic, MulChar.ringHomComp_apply, eq_intCast, Units.val_mk0, neg_mul_neg, sq]

/-- The signed symmetric square has rank three and vanishing top cohomology. -/
theorem norm_signed_square_le :
    ‖∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, χ (1 - a) * (cubic a ^ 2 - q)‖ ≤
      3 * ((q : ℝ) * Real.sqrt q) := by
  obtain ⟨e⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hL : (M₂).IsLisse := (isLisse_parameterLine K 2 1).tensorObj
    (KatzMC.isLisse_kummerTwist _ (isLisse_legendreSymPower K 2 2))
  have : IrreducibleSpace (Y ↘ Spec (.of K)).geometricFiber :=
    (NecklaceMC.puncturedDatum _ _ hL).irreducibleSpace_geometricFiber
  let x := parameterPoint (-1 : K) (neg_ne_zero.mpr one_ne_zero) (fun h ↦
    Ring.two_ne_zero (Fact.out : ringChar K ≠ 2)
      (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact h))
  have hr : 2 ≤ Module.finrank E ((M₂).stalk x).carrier := by
    rw [mellinLegendreSymPower, KatzMC.finrank_stalk_tensorObj, KatzMC.finrank_stalk_kummerTwist,
      finrank_stalk_legendreSymPower, parameterLine, WeilSheaf.finrank_stalk_upperStar,
      finrank_stalk_kummerSheaf]
    decide
  have hc :=
    NecklaceMC.subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank
    (irred_signed_square (K := K)) hr
  have hw : (M₂).IsPunctuallyPureOfWeight e 2 := by
    have h : (parameterLine K 2 1).IsPunctuallyPureOfWeight e 0 :=
      (isPunctuallyPureOfWeight_kummerSheaf K 2 1 e).upperStar _
    simpa only [zero_add, mellinLegendreSymPower, Nat.cast_ofNat] using
      WeilSheaf.IsPunctuallyPureOfWeight.tensorObj (isLisse_parameterLine K 2 1) h
        (KatzMC.isPunctuallyPureOfWeight_kummerTwist (complementMap K)
          (isPunctuallyPureOfWeight_legendreSymPower K 2 e 2))
  have he := finrank_h1_eq_of_eulerChar (b := 3) (r := 3) hL hc (by decide) (by
    rw [eulerChar_mellinLegendreSymPower_two]
    norm_num)
  have hp : (punctures K).card = 2 := by rw [punctures_eq]; simp
  have hs := norm_sum_puncturedAffineLine_le_of_finrank_le («S» := punctures K) (r := 3)
    hL hc hw (by rw [he, hp])
  have ht : Finset.univ.filter (· ∉ punctures K) = (Finset.univ.erase (0 : K)).erase 1 := by
    ext a
    simp [punctures, and_comm]
  rw [← ht]
  refine le_trans (le_of_eq (congrArg norm (Finset.sum_congr rfl ?_))) (hs.trans_eq ?_)
  · intro a ha
    have h := (Finset.mem_filter.mp ha).2
    rw [dite_eq_left h]
    simp only [punctures, Finset.mem_cons, Finset.mem_singleton, not_or] at h
    exact (trace_signed_square e a h.1 h.2).symm
  · rw [hp, Nat.card_eq_fintype_card, add_div, div_self (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow]
    norm_num

omit [Fact (ringChar K ≠ 2)] in
private lemma cubic_inv (z : Kˣ) : cubic (z⁻¹).val = χ z.val * cubic z.val := by
  unfold cubic
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight₀ z.val z.ne_zero) _ _ fun t ↦ ?_
  simp only [Equiv.mulRight₀_apply, Units.val_inv_eq_inv_val]
  have he : t * z.val * (t * z.val - 1) * (t * z.val - z.val) =
      z.val ^ 2 * z.val * (t * (t - 1) * (t - z.val⁻¹)) := by
    field_simp
  have hs : χ (z.val ^ 2) = 1 := by simp [quadraticChar_sq_one' z.ne_zero]
  rw [he, map_mul χ (z.val ^ 2 * z.val), map_mul χ (z.val ^ 2), hs, one_mul,
    ← mul_assoc, ← map_mul χ z.val, ← sq, hs, one_mul]

variable {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)] (ι : PadicAlgCl l →+* ℂ)
  (hq : Fintype.card K % 4 = 1)

include hq in
private lemma cubic_zero : cubic (0 : K) = -1 := by
  have e := (jacobiPower_two (K := K) (l := 2)
    (PadicAlgCl.nonempty_ringHom_complex 2).some hq 1).symm.trans
    (jacobiPower_two_one _ hq)
  change (q : ℂ)⁻¹ * cubic (1 : K) = _ at e
  rw [← cubic_complement hq 0, sub_zero]
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (e.trans (mul_neg_one _).symm)

include hq in
private lemma weighted_square :
    ∑ z : Kˣ, χ z.val * cubic z.val ^ 2 =
      (∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, χ (1 - a) * (cubic a ^ 2 - q)) +
        (1 - q) := by
  have hz : ∑ a : K, χ (1 - a) = 0 := by
    have hc : ∑ x : K, χ x = 0 := by
      rw [show (∑ x : K, χ x) = (Int.castRingHom ℂ) (∑ x : K, quadraticChar K x) by
        rw [map_sum]; rfl, quadraticChar_sum_zero (Basic.ringChar_ne_two_of_card_mod_four hq),
        map_zero]
    exact ((Equiv.subLeft (1 : K)).sum_comp χ).trans hc
  calc
    _ = ∑ a : K, χ (1 - a) * cubic a ^ 2 := by
      refine Fintype.sum_of_injective (fun z : Kˣ ↦ 1 - z.val)
        ((Equiv.subLeft (1 : K)).injective.comp Units.val_injective) _ _ ?_ ?_
      · intro a ha
        have h : 1 - a = 0 := by
          by_contra h
          exact ha ⟨Units.mk0 (1 - a) h, sub_sub_cancel _ _⟩
        rw [h, MulChar.map_zero, zero_mul]
      · intro z
        rw [sub_sub_cancel, cubic_complement hq]
    _ = _ := by
      rw [Finset.sum_erase_eq_sub (by simp), Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      simp only [sub_self, sub_zero, map_one, MulChar.map_zero, zero_mul, one_mul,
        cubic_zero hq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz]
      ring

include hq in
/-- The fourth power at one is a signed symmetric-square sum with an endpoint correction. -/
theorem jacobiPower_four_one :
    jacobiPower K ι 4 1 =
      ((∑ a ∈ (Finset.univ.erase (0 : K)).erase 1, χ (1 - a) * (cubic a ^ 2 - q)) +
        (1 - q)) / (q : ℂ) ^ 2 := by
  have he : jacobiPower K ι 4 = conv (jacobiPower K ι 2) (jacobiPower K ι 2) := by
    rw [jacobiPower, jacobiPower, ← conv_assoc]
    congr 2
    rw [jacobiPower_one]
  rw [he, conv, ← weighted_square hq, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [one_mul, jacobiPower_two ι hq, jacobiPower_two ι hq]
  change (q : ℂ)⁻¹ * cubic z.val * ((q : ℂ)⁻¹ * cubic (z⁻¹).val) = _
  rw [cubic_inv]
  ring

include hq in
theorem norm_jacobiPower_four_one_le :
    ‖jacobiPower K ι 4 1‖ ≤ 4 / Real.sqrt q := by
  have hp : 1 ≤ (q : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K)).le
  have hs : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr hp
  have hn : ‖1 - (q : ℂ)‖ ≤ (q : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  rw [jacobiPower_four_one ι hq, norm_div, norm_pow, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right
    ((norm_add_le _ _).trans (add_le_add norm_signed_square_le hn)) (sq_nonneg _)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q)
  calc
    _ ≤ (3 * ((q : ℝ) * Real.sqrt q) + q * Real.sqrt q) * Real.sqrt q := by
      gcongr
      exact le_mul_of_one_le_right (by positivity) hs
    _ = 4 * (q : ℝ) ^ 2 := by linear_combination 4 * (q : ℝ) * he

end FourthPower

section SecondPowerExample

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem cubic_sum_thirteen :
    ∑ t : ZMod 13, quadraticChar (ZMod 13) (t * (t - 1) * (t - 2)) = -6 := by
  let d (x : ZMod 13) : ℤ :=
    if x = 0 then 0 else if ∃ y : ZMod 13, x = y * y then 1 else -1
  have h (x : ZMod 13) : quadraticChar (ZMod 13) x = d x := by
    simp [quadraticChar_apply, quadraticCharFun, IsSquare, d]
  simp_rw [h]
  unfold d
  decide +kernel

local instance : Fact (ringChar (ZMod 13) ≠ 2) := ⟨by rw [ZMod.ringChar_zmod_n]; decide⟩

/-- A rank-one estimate of weight minus one away from the identity already fails for
the second convolution. The stalk bound sought at the identity has a different scope. -/
theorem jacobiPower_two_exceeds_rank_one (ι : PadicAlgCl 2 →+* ℂ) :
    let z := Units.mk0 (2 : ZMod 13) (by decide)
    1 / Real.sqrt 13 < ‖jacobiPower (ZMod 13) ι 2 z‖ := by
  have hq : Fintype.card (ZMod 13) % 4 = 1 := by rw [ZMod.card]
  have he : cubic (2 : ZMod 13) = -6 := by
    simpa only [cubic, MulChar.ringHomComp_apply, eq_intCast, Int.cast_sum, Int.cast_neg,
      Int.cast_ofNat] using congrArg (Int.cast (R := ℂ)) cubic_sum_thirteen
  intro z
  rw [jacobiPower_two ι hq]
  change _ < ‖(Fintype.card (ZMod 13) : ℂ)⁻¹ * cubic (2 : ZMod 13)‖
  rw [he, ZMod.card, norm_mul, norm_inv, norm_neg]
  norm_num
  rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13), Real.sqrt_nonneg 13]

end SecondPowerExample

section Identity

variable {K : Type} [Field K] [Fintype K] {l : ℕ} [Fact l.Prime]
  (ι : PadicAlgCl l →+* ℂ)

local notation "E" => PadicAlgCl l
local notation "q" => Fintype.card K

/-- The identity-stalk condition of the marginal, with an integral rank bound. -/
def RealizesAtOne (f : Kˣ → ℂ) (d : ℕ) : Prop :=
  ∃ M : FrobeniusModule.{1} E, M.HasWeightsAtMost ι q (-1) ∧
    Module.finrank E M.carrier ≤ d ∧ ‖f 1‖ = ‖ι (LinearMap.trace E _ M.frobeniusEnd)‖

/-- Scalar Frobenius, used for numerical witnesses when a trace is already known. -/
def scalarModule (a : E) (ha : a ≠ 0) (d : ℕ) : FrobeniusModule.{1} E where
  carrier := ULift.{1} (Fin d → E)
  frobenius := LinearEquiv.smulOfNeZero _ _ a ha

theorem finrank_scalarModule (a : E) (ha : a ≠ 0) (d : ℕ) :
    Module.finrank E (scalarModule a ha d).carrier = d :=
  (ULift.moduleEquiv (R := E) (M := Fin d → E)).finrank_eq.trans
    ((Module.finrank_pi E).trans (Fintype.card_fin d))

theorem trace_scalarModule (a : E) (ha : a ≠ 0) (d : ℕ) :
    LinearMap.trace E _ (scalarModule a ha d).frobeniusEnd = a * d := by
  have h : (scalarModule a ha d).frobeniusEnd =
      a • (1 : Module.End E (scalarModule a ha d).carrier) := by
    ext x
    exact LinearEquiv.smulOfNeZero_apply E _ a ha x
  rw [h, map_smul, LinearMap.trace_one, finrank_scalarModule, smul_eq_mul]

theorem realizesAtOne_zero {f : Kˣ → ℂ} (h : f 1 = 0) (d : ℕ) :
    RealizesAtOne ι f d := by
  refine ⟨scalarModule 1 one_ne_zero 0, ?_, by rw [finrank_scalarModule]; exact Nat.zero_le _,
    by rw [trace_scalarModule, Nat.cast_zero, mul_zero, map_zero, h]⟩
  intro a ha
  obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
  exact (hx.2 (Subsingleton.elim (α := ULift.{1} (Fin 0 → E)) x 0)).elim

/-- A numerical witness, without any assertion of geometric origin. -/
theorem realizesAtOne_of_bound {f : Kˣ → ℂ} {d : ℕ} {a : E} (he : ι a = f 1)
    (h : ‖f 1‖ ≤ (d : ℝ) / Real.sqrt q) : RealizesAtOne ι f d := by
  by_cases hz : f 1 = 0
  · exact realizesAtOne_zero ι hz d
  have hd : d ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, zero_div] at h
    exact (norm_pos_iff.mpr hz).not_ge h
  have hd' : (d : E) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have ha : a / (d : E) ≠ 0 := div_ne_zero (fun h₀ ↦ hz (by rw [← he, h₀, map_zero])) hd'
  refine ⟨scalarModule _ ha d, ?_, (finrank_scalarModule _ ha d).le, ?_⟩
  · intro b hb
    obtain ⟨x, hx⟩ := hb.exists_hasEigenvector
    have e : a / (d : E) = b := by
      apply smul_left_injective E hx.2
      exact Module.End.mem_eigenspace_iff.mp hx.1
    rw [← e, map_div₀, map_natCast, he, norm_div, Complex.norm_natCast, neg_div,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, div_le_iff₀ (by positivity),
      mul_comm, ← div_eq_mul_inv]
    exact h
  · rw [trace_scalarModule, div_mul_cancel₀ _ hd', he]

variable [DecidableEq K]

/-- Mellin inversion with all characters. -/
theorem norm_one_le_of_mellinTransform {f : Kˣ → ℂ} {c : ℝ}
    (h : ∀ η, ‖mellinTransform f η‖ ≤ c) : ‖f 1‖ ≤ c := by
  let := Fintype.ofFinite (MulChar K ℂ)
  have hs := (norm_sum_le Finset.univ (mellinTransform f)).trans
    (Finset.sum_le_sum fun η _ ↦ h η)
  rw [sum_mellinTransform, norm_mul, Complex.norm_natCast, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hs
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < Fintype.card (MulChar K ℂ))).mp hs

variable [Fact (ringChar K ≠ l)] [Fact (ringChar K ≠ 2)]

omit [DecidableEq K] in
/-- The first four nonzero phase powers require no middle-convolution hypothesis. -/
theorem norm_phasePower_one_le_four (hq : q % 4 = 1) (j : ℤ) (hj : j ≠ 0)
    (hd : j.natAbs ≤ 4) :
    ‖trace ι (phasePower K ι j) 1‖ ≤ (j.natAbs : ℝ) / Real.sqrt q := by
  classical
  rw [trace_phasePower_one]
  have hpos : 1 ≤ (q : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K)).le
  have hs : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr hpos
  have ht : j.natAbs = 1 ∨ j.natAbs = 2 ∨ j.natAbs = 3 ∨ j.natAbs = 4 := by omega
  rcases ht with ht | ht | ht | ht
  · rw [ht, jacobiPower_one_one, norm_zero]
    positivity
  · rw [ht, jacobiPower_two_one ι hq, norm_neg, norm_inv, Complex.norm_natCast,
      inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hs' := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q)
    push_cast
    nlinarith
  · rw [ht, jacobiPower_three_one ι hq, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right
      ((norm_mellinSignedSum_le_two hq _).trans (by norm_num)) (Real.sqrt_nonneg _)
  · rw [ht, Nat.cast_ofNat]
    exact norm_jacobiPower_four_one_le ι hq

omit [DecidableEq K] in
/-- The phase-only fibre for small powers and for powers at least the square root of the
field size. For the latter range the triangle inequality already gives the required rank. -/
theorem phase_realizesAtOne (hq : q % 4 = 1) (j : ℤ) (hj : j ≠ 0)
    (hd : j.natAbs ≤ 4 ∨ Real.sqrt q ≤ (j.natAbs : ℝ)) :
    RealizesAtOne ι (trace ι (phasePower K ι j)) j.natAbs := by
  classical
  refine realizesAtOne_of_bound ι (a := (phasePower K ι j).traceFunction 1 (gmBasePoint K 1))
    rfl ?_
  rcases hd with hd | hd
  · exact norm_phasePower_one_le_four ι hq j hj hd
  exact (norm_one_le_of_mellinTransform (norm_mellinTransform_phasePower_le ι hq j)).trans
    ((one_le_div (by positivity)).mpr hd)

end Identity

section Stalk

variable {K : Type} [Field K] [Fintype K] {l : ℕ} [Fact l.Prime]
  [Fact (ringChar K ≠ l)] (ι : PadicAlgCl l →+* ℂ)

local notation "E" => PadicAlgCl l
local notation "y₀" => gmBasePoint K 1
local notation "x₀" => WeilSheaf.finitePointOfFieldPoint (gmBasePoint K 1)

/-- Frobenius on degree `i` of the stalk at one. -/
def stalkOne (C : WeilComplex K l (gmScheme K)) (i : ℤ) : FrobeniusModule.{1} E :=
  ((WeilComplex.homologySheaf i).obj C).stalk (x₀)

/-- A condition only on the identity stalk. For an unshifted curve integral in degrees
zero through two, concentration at one asks for vanishing in degrees zero and two. -/
structure MiddleStalk (C : WeilComplex K l (gmScheme K)) (i : ℤ) (d : ℕ) : Prop where
  vanish : ∀ r, r ≠ i → Subsingleton (stalkOne C r).carrier
  rank : Module.finrank E (stalkOne C i).carrier ≤ d

omit [Fintype K] in
private lemma degree_one [Finite K] :
    (gmScheme K ↘ Spec (.of K)).degreeOver (x₀).val = 1 :=
  Nat.eq_one_of_dvd_one (WeilSheaf.degreeOver_finitePointOfFieldPoint_dvd (y₀))

theorem trace_one_of_middle {C : WeilComplex K l (gmScheme K)} {i : ℤ} {d : ℕ}
    (h : MiddleStalk C i d) :
    ‖trace ι C 1‖ = ‖ι (LinearMap.trace E _ (stalkOne C i).frobeniusEnd)‖ := by
  have ht (a : ℤ) : ((WeilComplex.homologySheaf a).obj C).traceFunction 1 (y₀) =
      LinearMap.trace E _ (stalkOne C a).frobeniusEnd := by
    rw [WeilSheaf.traceFunction_eq_trace, degree_one, Nat.div_one, pow_one]
    rfl
  rw [trace, WeilComplex.traceFunction, finsum_eq_single _ i, ht]
  · rcases Int.units_eq_one_or i.negOnePow with he | he <;> simp [he]
  · intro r hr
    have := h.vanish r hr
    rw [ht, Subsingleton.elim (stalkOne C r).frobeniusEnd 0, map_zero, smul_zero]

theorem realizesAtOne_of_middle {C : WeilComplex K l (gmScheme K)} {i : ℤ} {d : ℕ}
    {w : ℝ} (hw : C.IsMixedOfWeightsAtMost ι w) (hi : w + i ≤ -1)
    (h : MiddleStalk C i d) : RealizesAtOne ι (trace ι C) d := by
  refine ⟨stalkOne C i, ?_, h.rank, trace_one_of_middle ι h⟩
  have he := (hw i).hasWeightsAtMost (x₀)
  rw [Scheme.Hom.residueCard, degree_one, pow_one, Nat.card_eq_fintype_card] at he
  exact he.mono Fintype.card_pos hi

/-- For a convolution of two weight-minus-one sheaves, it suffices to control degree one. -/
theorem realizesAtOne_multConv (A : Kernel K l) (B : WeilComplex K l (gmScheme K))
    (hA : A.sheaf.IsMixedOfWeightsAtMost ι (-1)) (hB : B.IsMixedOfWeightsAtMost ι (-1))
    {d : ℕ} (h : MiddleStalk (multConv A B) 1 d) :
    RealizesAtOne ι (trace ι (multConv A B)) d :=
  realizesAtOne_of_middle ι (hasWeightsAtMost_multConv A B hA hB) (by norm_num) h

/-- For the unshifted Jacobi power only degree `|j| - 1` is needed. -/
theorem phase_realizesAtOne_of_middle [Fact (ringChar K ≠ 2)] (j : ℤ)
    (h : MiddleStalk (phasePower K ι j) ((j.natAbs : ℤ) - 1) j.natAbs) :
    RealizesAtOne ι (trace ι (phasePower K ι j)) j.natAbs :=
  realizesAtOne_of_middle ι (mixed_phasePower ι j)
    (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]; linarith) h

end Stalk

section PhaseEuler

open MellinModTwoEuler

local notation "E" => PadicAlgCl 2

/-- Eliminate the final variable in a product constrained to equal `z`. The extra
factor `∏ i, v i` clears the denominator up to a square and kills zero coordinates. -/
def phasePolynomial {R : Type*} [CommRing R] {d : ℕ} (v : Fin d → R) (z : R) : R :=
  (∏ i, v i * (1 - v i)) * ((∏ i, v i) - z)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The unnormalized power with the last coordinate eliminated. -/
def phaseSum (μ : MulChar F ℤ) (d : ℕ) (z : Fˣ) : ℤ :=
  ∑ v : Fin d → F, μ (phasePolynomial v z.val)

omit [DecidableEq F] in
theorem phaseSum_zero (μ : MulChar F ℤ) (z : Fˣ) :
    phaseSum μ 0 z = μ (1 - z.val) := by
  simp [phaseSum, phasePolynomial]

theorem phaseSum_succ (μ : MulChar F ℤ) (h : μ.IsQuadratic) (d : ℕ) (z : Fˣ) :
    phaseSum μ (d + 1) z = ∑ x : Fˣ, μ (1 - x.val) * phaseSum μ d (z * x⁻¹) := by
  have he (x : Fˣ) (v : Fin d → F) :
      phasePolynomial (Fin.cons x.val v) z.val =
        x.val ^ 2 * (1 - x.val) * phasePolynomial v (z * x⁻¹).val := by
    rw [phasePolynomial, phasePolynomial, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Units.val_mul, Units.val_inv_eq_inv_val]
    simp only [Fin.cons_zero, Fin.cons_succ]
    field_simp
  rw [phaseSum, ← (Fin.consEquiv (fun _ : Fin (d + 1) ↦ F)).sum_comp,
    Fintype.sum_prod_type]
  symm
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ ?_
  · intro a ha
    have h₀ : a = 0 := by
      by_contra h₀
      exact ha ⟨Units.mk0 a h₀, rfl⟩
    apply Finset.sum_eq_zero
    intro v _
    change μ (phasePolynomial (Fin.cons a v) _) = _
    rw [phasePolynomial, Fin.prod_univ_succ]
    simp [h₀, MulChar.map_zero]
  intro x
  rw [phaseSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change _ = μ (phasePolynomial (Fin.cons x.val v) z.val)
  have hx : μ (x.val ^ 2) = 1 := by
    rw [map_pow, ← MulChar.pow_apply', h.sq_eq_one, MulChar.one_apply x.isUnit]
    decide
  rw [he, map_mul, map_mul, hx, one_mul]

private lemma support_sum (d : ℕ) :
    ∑ z : Fˣ, phaseSum 1 d z = (Fintype.card F - 2 : ℤ) ^ (d + 1) := by
  have h (x : Fˣ) : (1 : MulChar F ℤ) (1 - x.val) = 1 - if x = 1 then 1 else 0 := by
    by_cases hx : x = 1
    · simp [hx, MulChar.map_zero]
    have hn : 1 - x.val ≠ 0 := sub_ne_zero.mpr (fun e ↦ hx (Units.ext e.symm))
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hn), ite_eq_right hx, sub_zero]
  have hs : ∑ x : Fˣ, (1 : MulChar F ℤ) (1 - x.val) = Fintype.card F - 2 := by
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one,
      Fintype.card_units, Nat.cast_sub Fintype.one_lt_card.le]
    simp
    ring
  induction d with
  | zero => simpa only [phaseSum_zero, zero_add, pow_one] using hs
  | succ d ih =>
    have hq : (1 : MulChar F ℤ).IsQuadratic := by
      rw [MulChar.isQuadratic_iff_sq_eq_one]; simp
    simp_rw [phaseSum_succ 1 hq d]
    rw [Finset.sum_comm]
    have hu (x : Fˣ) : ∑ z : Fˣ, phaseSum 1 d (z * x⁻¹) = (Fintype.card F - 2 : ℤ) ^ (d + 1) :=
      (Equiv.sum_comp (Equiv.mulRight x⁻¹) (phaseSum 1 d)).trans ih
    simp_rw [← Finset.mul_sum, hu]
    rw [← Finset.sum_mul, hs, pow_succ' _ (d + 1)]

omit [DecidableEq F] in
private lemma support_one (d : ℕ) :
    phaseSum (1 : MulChar F ℤ) (d + 1) 1 =
      (Fintype.card F - 2 : ℤ) ^ (d + 1) - phaseSum (1 : MulChar F ℤ) d 1 := by
  classical
  have hq : (1 : MulChar F ℤ).IsQuadratic := by
    rw [MulChar.isQuadratic_iff_sq_eq_one]; simp
  rw [phaseSum_succ 1 hq, ← support_sum (F := F)]
  have he : ∑ x : Fˣ, phaseSum 1 d x⁻¹ = ∑ x : Fˣ, phaseSum 1 d x :=
    Equiv.sum_comp (Equiv.inv _) (phaseSum 1 d)
  rw [← he, ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : Fˣ)),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : Fˣ))]
  simp only [Units.val_one, sub_self, MulChar.map_zero, zero_mul, add_zero, inv_one,
    add_sub_cancel_right, one_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hn : 1 - x.val ≠ 0 := sub_ne_zero.mpr
    (fun e ↦ (Finset.mem_erase.mp hx).1 (Units.ext e.symm))
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hn), one_mul]

omit [DecidableEq F] in
private lemma support_mod (d : ℕ) {r : ℤ} (hc : (Fintype.card F : ℤ) ≡ 1 [ZMOD r]) :
    phaseSum (1 : MulChar F ℤ) d 1 ≡ (-1) ^ d * d [ZMOD r] := by
  induction d with
  | zero => simp [phaseSum_zero, MulChar.map_zero]
  | succ d ih =>
    rw [support_one]
    have hp := (hc.sub (Int.ModEq.refl (2 : ℤ))).pow (d + 1)
    convert hp.sub ih using 1
    push_cast
    ring

private abbrev nonsquares (F : Type) [Field F] (d : ℕ) :=
  {v : Fin d → F // ¬IsSquare (phasePolynomial v 1)}

private def act (d : ℕ) (e : F ≃+* F) : Equiv.Perm (nonsquares F d) :=
  (Equiv.arrowCongr (Equiv.refl _) e.toEquiv).subtypeEquiv fun v ↦ by
    change (¬IsSquare (phasePolynomial v 1)) ↔ ¬IsSquare (phasePolynomial (e ∘ v) 1)
    rw [show phasePolynomial (e ∘ v) 1 = e (phasePolynomial v 1) by
      simp [phasePolynomial, map_prod]]
    exact not_congr ⟨IsSquare.map e, fun h ↦ by simpa using h.map e.symm⟩

variable (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]

omit [DecidableEq F] in
open FiniteField in
private lemma nonsquares_dvd [Algebra K F] (d m b : ℕ)
    (hc : Fintype.card F = Fintype.card K ^ (b * 2 ^ (m + 1))) :
    2 ^ (m + 1) ∣ Nat.card (nonsquares F d) := by
  classical
  let e := frobeniusAlgEquivOfAlgebraic K F
  let σ := act d e.toRingEquiv
  have hp (x : nonsquares F d) (r : ℕ) (i : Fin d) :
      ((σ ^ r) x).val i = (e ^ r) (x.val i) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', pow_succ' e, AlgEquiv.mul_apply]
      exact congrArg e ih
  have hf (a : F) (r : ℕ) : (e ^ r) a = a ^ (Fintype.card K ^ r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, show e = _ from rfl,
        coe_frobeniusAlgEquivOfAlgebraic, pow_succ, pow_mul]
  rw [Nat.card_eq_fintype_card]
  apply card_multiple (σ ^ b) m
  · rw [← pow_mul]
    ext x i
    rw [hp, hf, ← hc, pow_card]
    rfl
  intro x hx
  rw [← pow_mul] at hx
  have hh : (e ^ (b * 2 ^ m)) ∘ x.val = x.val := by
    funext i
    rw [Function.comp_apply, ← hp, hx]
  apply x.property
  have hK : ringChar K ≠ 2 := Fact.out
  apply square_of_fixed (by rw [← Algebra.ringChar_eq K F]; exact hK)
    (Fintype.card K ^ (b * 2 ^ m)) ((Nat.odd_iff.mpr (odd_card_of_char_ne_two hK)).pow)
    (by rw [hc, pow_succ, ← mul_assoc, pow_mul])
  rw [← hf]
  simpa only [phasePolynomial, map_prod, map_sub, map_one, map_mul, Function.comp_apply]
    using congrArg (fun v ↦ phasePolynomial v 1) hh

private lemma card_mod (a : ℤ) (ha : Odd a) (m : ℕ) :
    1 ≡ a ^ (2 ^ (m + 1)) [ZMOD (2 : ℤ) ^ (m + 1)] := by
  have h (i : ℕ) : 1 ≡ a ^ (2 ^ i) [ZMOD (2 : ℤ) ^ (i + 1)] := by
    induction i with
    | zero =>
      obtain ⟨t, ht⟩ := ha
      simp only [pow_zero, zero_add, pow_one, Int.modEq_iff_dvd]
      exact ⟨t, by linarith⟩
    | succ i ih =>
      rw [pow_succ 2 i, pow_mul, Int.modEq_iff_dvd, pow_succ, ← one_pow 2 (M := ℤ),
        sq_sub_sq, mul_comm (_ + 1)]
      exact mul_dvd_mul ((Int.modEq_iff_dvd.mp ih)) (by
        obtain ⟨t, ht⟩ := ha.pow (n := 2 ^ i)
        exact ⟨t + 1, by linarith⟩)
  exact (h (m + 1)).of_dvd (pow_dvd_pow _ (by omega))

private lemma phaseSum_dvd [Algebra K F] (d m b : ℕ)
    (hc : Fintype.card F = Fintype.card K ^ (b * 2 ^ (m + 1))) :
    (2 : ℤ) ^ (m + 1) ∣ phaseSum (quadraticChar F) d 1 - (-1) ^ d * d := by
  classical
  have hp : phaseSum (quadraticChar F) d 1 + 2 * Nat.card (nonsquares F d) =
      phaseSum (1 : MulChar F ℤ) d 1 := by
    rw [Nat.card_eq_fintype_card, ← sum_indicator, Finset.mul_sum,
      phaseSum, phaseSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Units.val_one]
    generalize phasePolynomial v 1 = a
    by_cases hz : a = 0
    · simp [hz, MulChar.map_zero]
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hz)]
    by_cases hs : IsSquare a
    · simp [hs, (quadraticChar_one_iff_isSquare hz).mpr hs]
    simp [hs, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  have ho : Odd (Fintype.card K : ℤ) := by
    exact_mod_cast Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two
      (Fact.out : ringChar K ≠ 2))
  have he : (Fintype.card F : ℤ) ≡ 1 [ZMOD (2 : ℤ) ^ (m + 1)] := by
    rw [hc, Nat.cast_pow, pow_mul]
    exact (card_mod _ ho.pow m).symm
  have hd : (2 : ℤ) ^ (m + 1) ∣ (Nat.card (nonsquares F d) : ℤ) := by
    exact_mod_cast nonsquares_dvd K d m b hc
  rw [show phaseSum (quadraticChar F) d 1 =
    phaseSum (1 : MulChar F ℤ) d 1 - 2 * Nat.card (nonsquares F d) by linarith,
    sub_right_comm]
  exact dvd_sub (Int.modEq_iff_dvd.mp (support_mod d he).symm) (dvd_mul_of_dvd_right hd _)

section Cover

local notation "B₀" => Spec (CommRingCat.of K)
local notation "A₀" d:max => 𝔸(Fin (d + 1); B₀)

variable (d : ℕ)

private def coverOpen : (A₀ d).Opens :=
  let y := AffineSpace.coord B₀ (0 : Fin (d + 1))
  let v := fun i : Fin d ↦ AffineSpace.coord B₀ i.succ
  (A₀ d).basicOpen (y ^ 2 - phasePolynomial v 1)

private abbrev cover := (coverOpen K d).toScheme

private instance : IsAffine (cover K d) :=
  (isAffineOpen_top (A₀ d)).basicOpen _

private instance : QuasiCompact (cover K d ↘ B₀) :=
  (quasiCompact_iff_compactSpace _).mpr inferInstance

private instance : LocallyOfFiniteType (cover K d ↘ B₀) :=
  inferInstanceAs (LocallyOfFiniteType ((coverOpen K d).ι ≫ (A₀ d) ↘ B₀))

private instance : IsSeparated (cover K d ↘ B₀) :=
  inferInstanceAs (IsSeparated ((coverOpen K d).ι ≫ (A₀ d) ↘ B₀))

variable (F) [Algebra K F]

private def coverPoints :
    (cover K d ↘ B₀).fieldPoints F ≃
      {x : F × (Fin d → F) // x.1 ^ 2 ≠ phasePolynomial x.2 1} := by
  refine ((A₀ d ↘ B₀).fieldPointsOpensEquiv (coverOpen K d) F).trans
    (((AffineSpace.fieldPointsEquivPi (Fin (d + 1)) K F).trans
      (Fin.consEquiv (fun _ ↦ F)).symm).subtypeEquiv ?_)
  intro x
  let y := AffineSpace.coord B₀ (0 : Fin (d + 1))
  let v := fun i : Fin d ↦ AffineSpace.coord B₀ i.succ
  let p := y ^ 2 - phasePolynomial v 1
  have h : x.val default ∈ coverOpen K d ↔ IsUnit (x.val.appTop p) := by
    rw [← Scheme.Hom.mem_preimage, show coverOpen K d = (A₀ d).basicOpen p from rfl,
      Scheme.preimage_basicOpen_top]
    refine ⟨fun hx ↦ Scheme.isUnit_of_le_basicOpen ?_, fun hu ↦ ?_⟩
    · intro w _
      rwa [Unique.eq_default w]
    · rw [Scheme.basicOpen_of_isUnit _ hu]
      trivial
  rw [h, ← MulEquiv.isUnit_map (Scheme.ΓSpecIso (.of F)).commRingCatIsoToRingEquiv]
  change IsUnit ((Scheme.ΓSpecIso (.of F)).hom.hom _) ↔ _
  simp only [isUnit_iff_ne_zero, p, phasePolynomial, map_mul, map_sub, map_one, map_pow,
    map_prod, sub_ne_zero]
  rfl

omit [Fintype K] in
private theorem cover_count :
    (Nat.card ((cover K d ↘ B₀).fieldPoints F) : ℤ) =
      (Fintype.card F : ℤ) ^ d * (Fintype.card F - 1) - phaseSum (quadraticChar F) d 1 := by
  rw [Nat.card_congr (coverPoints F K d), Nat.card_eq_fintype_card, ← sum_indicator,
    Fintype.sum_prod_type, Finset.sum_comm]
  have hk : ringChar F ≠ 2 := by rw [← Algebra.ringChar_eq K F]; exact Fact.out
  have h (v : F) : (∑ y : F, if y ^ 2 ≠ v then (1 : ℤ) else 0) =
      Fintype.card F - 1 - quadraticChar F v := by
    have he : (Fintype.card {s : F // s ^ 2 = v} : ℤ) = quadraticChar F v + 1 := by
      simpa only [Set.toFinset_card] using! quadraticChar_card_sqrts hk v
    rw [sum_indicator, Fintype.card_subtype_compl (fun y : F ↦ y ^ 2 = v), Nat.cast_sub
      (Fintype.card_subtype_le _), he]
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, phaseSum, Units.val_one]
  ring

end Cover

local notation "L" n:max => FiniteField.galoisExtension K n
local notation "q" => Fintype.card K

omit [Fintype K] in
private lemma interpolate [Finite K] (d : ℕ) {s : ℕ → E} (hs : Series ⊤ s)
    (c : ℤ) (hc : s 0 = c)
    (he : ∀ n : ℕ, n ≠ 0 → ∀ [Fintype (L n)] [DecidableEq (L n)],
      s n = ↑(phaseSum (quadraticChar (L n)) d 1)) :
    c = (-1) ^ d * d := by
  classical
  let := Fintype.ofFinite K
  obtain ⟨t, ht, ht'⟩ := count_series K (cover K d)
  have ho : Odd q := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two
    (Fact.out : ringChar K ≠ 2))
  let f := fun n ↦ (q : E) ^ n
  let g := fun n ↦ f n ^ d * (f n - 1) - t n
  have hg : Series integers g := by
    convert ((series_card ho (d + 1) 1).sub (series_card ho d 1)).sub ht using 1
    funext n
    simp only [g, f, pow_succ]
    ring
  have hgs (n : ℕ) (hn : n ≠ 0) : g n = s n := by
    let : Finite (L n) := Module.finite_of_finite K
    let := Fintype.ofFinite (L n)
    have hcard : Fintype.card (L n) = q ^ n := by
      simpa only [Nat.card_eq_fintype_card] using FiniteField.nat_card_galoisExtension K n hn
    have h := congrArg (Int.cast (R := E)) (cover_count (L n) K d)
    rw [hcard] at h
    push_cast at h
    rw [he n hn]
    simp only [g, f, ht' n hn, Scheme.Hom.pointCount, h]
    ring
  let a : ℤ := (-1) ^ d * d
  have h₀ := (hg.forget.eq_zero hs hgs).trans hc
  have ha : Series integers (fun _ ↦ (a : E)) := by
    simpa only [pow_zero, mul_one] using series_card ho 0 a
  apply sub_eq_zero.mp
  apply zero_by_congruences (hg.sub ha) (by rw [h₀, Int.cast_sub])
  intro m b hb
  let n := 2 ^ (m + 1) * b
  have hn : n ≠ 0 := by unfold n; positivity
  let : Finite (L n) := Module.finite_of_finite K
  let := Fintype.ofFinite (L n)
  have hcard : Fintype.card (L n) = q ^ (b * 2 ^ (m + 1)) := by
    rw [mul_comm b]
    simpa only [Nat.card_eq_fintype_card] using FiniteField.nat_card_galoisExtension K n hn
  obtain ⟨z, hz⟩ := phaseSum_dvd K d m b hcard
  refine ⟨z, ?_⟩
  rw [hgs n hn, he n hn, ← Int.cast_sub]
  exact_mod_cast hz

section ExtensionTrace

open LegendreSheaf TameCurveBound

variable (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0)

local notation "a₀" => (halfTwist K 2 ι : E)
local notation "B₀" => Spec (CommRingCat.of K)

omit [Fact (ringChar K ≠ 2)] [Fintype K] in
private lemma gmOne_point [Finite K] (y : (B₀ ↘ B₀).fieldPoints (L n)) :
    (gmOne K).mapFieldPoints (L n) y = gmPoint K n 1 := by
  apply (gmPointsEquiv K (L n)).injective
  rw [gmPoint, Equiv.apply_symm_apply]
  apply Units.ext
  rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, gmOne, gmOfUnit_coord, map_one, map_one, Units.val_one]

omit [Fact (ringChar K ≠ 2)] [Fintype K] in
private lemma finitePoint_one [Finite K] (n : ℕ) :
    WeilSheaf.finitePointOfFieldPoint (gmPoint K n 1) =
      WeilSheaf.finitePointOfFieldPoint (gmBasePoint K 1) := by
  have hp (m : ℕ) : (WeilSheaf.finitePointOfFieldPoint (gmPoint K m 1)).val =
      (gmOne K).base (IsLocalRing.closedPoint K) := by
    let y : (B₀ ↘ B₀).fieldPoints (L m) :=
      ⟨Spec.map (CommRingCat.ofHom (algebraMap K (L m))), Category.comp_id _⟩
    rw [← gmOne_point K y]
    exact congrArg (gmOne K).base (Subsingleton.elim
      (y.val.base (IsLocalRing.closedPoint (L m))) _)
  apply Subtype.ext
  rw [gmBasePoint, map_one, hp, hp]

include hn in
private lemma traceFunction_unitComplex [DecidableEq (L n)] (x : (L n)ˣ) :
    (unitComplex K 2).traceFunction n (gmPoint K n x) = if x = 1 then 1 else 0 := by
  unfold unitComplex
  split_ifs with hx
  · subst x
    let y : (B₀ ↘ B₀).fieldPoints (L n) :=
      ⟨Spec.map (CommRingCat.ofHom (algebraMap K (L n))), Category.comp_id _⟩
    rw [← gmOne_point K y, WeilComplex.traceFunction_derivedLowerShriek_mapFieldPoints _ _ hn,
      WeilComplex.traceFunction_toComplex, WeilSheaf.traceFunction_adicConstant]
  have he : gmPoint K n x ∉ Set.range ((gmOne K).mapFieldPoints (L n)) := by
    rintro ⟨y, hy⟩
    exact hx ((gmPointsEquiv K (L n)).symm.injective (hy.symm.trans (gmOne_point K y)))
  rw [WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _ hn _ he]

include hn in
theorem traceFunction_jacobiKernel [Fintype (L n)] [DecidableEq (L n)] (x : (L n)ˣ) :
    (jacobiKernel K 2 ι).extend.traceFunction n (gmPoint K n x) =
      a₀ ^ n * (quadraticChar (L n) (1 - x.val) : E) := by
  have := parameter_open K
  have := parameter_qc K
  rw [jacobiKernel, Kernel.extend, fromParameter]
  by_cases h : x.val = 1
  · have he : gmPoint K n x ∉ Set.range ((parameterMap K).mapFieldPoints (L n)) := by
      rintro ⟨y, hy⟩
      have hc := congrArg (fun t ↦ (gmPointsEquiv K (L n) t).val) hy
      rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, parameterMap, gmOfUnit_coord, gmPoint,
        Equiv.apply_symm_apply, h] at hc
      have hu := ((isUnit_parameter_sub_one K).map y.val.appTop.hom).map
        (Scheme.ΓSpecIso (.of (L n))).hom.hom
      rw [map_sub, map_one, map_sub, map_one, hc, sub_self] at hu
      exact hu.ne_zero rfl
    rw [WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _ hn _ he, h]
    simp
  have hx : ∀ s ∈ punctures K, x.val ≠ algebraMap K (L n) s := by
    simp [punctures, h]
  let e := puncturedAffineLinePointsEquiv K (punctures K) (L n)
  let y := e.symm ⟨x.val, hx⟩
  have hv : (Scheme.ΓSpecIso (.of (L n))).hom.hom
      (y.val.appTop (parameter K)) = x.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨x.val, hx⟩)
  have he : (parameterMap K).mapFieldPoints (L n) y = gmPoint K n x := by
    apply (gmPointsEquiv K (L n)).injective
    rw [gmPoint, Equiv.apply_symm_apply]
    apply Units.ext
    rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, parameterMap, gmOfUnit_coord, hv]
  rw [← he, WeilComplex.traceFunction_derivedLowerShriek_mapFieldPoints _ _ hn,
    WeilComplex.traceFunction_toComplex, WeilSheaf.traceFunction_constantTwist,
    traceFunction_quadraticKummerPullback 2 (complementMap K) hn, gmPointsEquiv_val,
    Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    complementMap, gmOfUnit_coord, map_sub, map_one, map_sub, map_one, hv]

include hn in
theorem traceFunction_phasePower [Fintype (L n)] [DecidableEq (L n)] (d : ℕ) (z : (L n)ˣ) :
    (phasePower K ι (↑(d + 1 : ℕ))).traceFunction n (gmPoint K n z) =
      (a₀ ^ (d + 1)) ^ n * (phaseSum (quadraticChar (L n)) d z : E) := by
  have h (i : ℕ) : phaseKernel K ι (↑i) = jacobiKernel K 2 ι := by simp [phaseKernel]
  simp only [phasePower, h, Int.natAbs_natCast]
  induction d generalizing z with
  | zero =>
    rw [List.replicate_succ, List.replicate_zero, iteratedMultConv, List.foldr_cons,
      List.foldr_nil, traceFunction_multConv (k := K) _ _ hn, phaseSum_zero, zero_add, pow_one]
    simp_rw [traceFunction_unitComplex K hn, mul_ite, mul_one, mul_zero, mul_inv_eq_one]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), traceFunction_jacobiKernel K ι hn]
  | succ d ih =>
    rw [List.replicate_succ]
    change (multConv _ (iteratedMultConv _ _)).traceFunction _ _ = _
    rw [traceFunction_multConv (k := K) _ _ hn, phaseSum_succ _ (quadraticChar_isQuadratic _) d,
      Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [traceFunction_jacobiKernel K ι hn, ih, Int.cast_mul, pow_succ a₀ (d + 1), mul_pow]
    ring

end ExtensionTrace

variable {K} (ι : E →+* ℂ)

/-- Alternating dimension of the stalk at the identity. -/
def stalkEuler (C : WeilComplex K 2 (gmScheme K)) : ℤ :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank E (stalkOne C i).carrier : ℤ)

private lemma series_stalk (C : WeilComplex K 2 (gmScheme K)) :
    ∃ s : ℕ → E, Series ⊤ s ∧ s 0 = stalkEuler C ∧
      ∀ n : ℕ, s n = C.traceFunction n (gmPoint K n 1) := by
  obtain ⟨T, hT⟩ := C.exists_finset_isZero_homologySheaf
  let t (i : ℤ) (n : ℕ) := (i.negOnePow : ℤ) •
    LinearMap.trace E _ ((stalkOne C i).frobeniusEnd ^ n)
  refine ⟨_, Series.sum T t ?_, ?_, ?_⟩
  · intro i
    simp only [t, zsmul_eq_mul]
    exact (Series.trace _ (fun _ _ ↦ trivial)).scale _
  · have hz : ∀ i ∉ T, Subsingleton (stalkOne C i).carrier := fun i hi ↦
      WeilSheaf.subsingleton_stalk_of_isZero (hT i hi) _
    rw [stalkEuler, finsum_eq_sum_of_support_subset _ (s := T)]
    · simp [t, LinearMap.trace_one, zsmul_eq_mul]
    intro i hi
    by_contra hn
    have := hz i hn
    exact hi (by simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])
  intro n
  rw [WeilComplex.traceFunction, finsum_eq_sum_of_support_subset _ (s := T)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WeilSheaf.traceFunction_eq_trace, finitePoint_one, degree_one, Nat.div_one]
    rfl
  intro i hi
  by_contra hn
  exact hi (by simp only [WeilSheaf.traceFunction_eq_zero_of_isZero _ (hT i hn), smul_zero])

/-- At the identity the alternating rank of the normalized power of order `d + 1`
is exactly `(-1)^d d`. No concentration or generic rank assertion is used. -/
theorem stalkEuler_phasePower (d : ℕ) :
    stalkEuler (phasePower K ι (↑(d + 1 : ℕ))) = (-1) ^ d * d := by
  obtain ⟨s, hs, h₀, he⟩ := series_stalk (phasePower K ι (↑(d + 1 : ℕ)))
  let a := (halfTwist K 2 ι : E) ^ (d + 1)
  have ha : a ≠ 0 := pow_ne_zero _ (halfTwist K 2 ι).ne_zero
  have ht : Series ⊤ (fun n ↦ s n / a ^ n) := by
    obtain ⟨b, hb, h⟩ := hs
    refine ⟨b.map (fun x ↦ (x.1, x.2 / a)), ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact ⟨div_ne_zero (hb y hy).1 ha, trivial⟩
    intro n
    simp only [h, Multiset.map_map, Function.comp_apply, div_pow, ← mul_div_assoc]
    simp only [div_eq_mul_inv, Multiset.sum_map_mul_right]
  apply interpolate K d ht _ (by simpa using h₀)
  intro n hn _ _
  rw [he, traceFunction_phasePower K ι hn, mul_div_cancel_left₀ _ (pow_ne_zero n ha)]

/-- Vanishing outside the middle degree alone determines the rank at the identity. -/
theorem finrank_stalkOne_phasePower (d : ℕ)
    (h : ∀ r : ℤ, r ≠ d →
      Subsingleton (stalkOne (phasePower K ι (↑(d + 1 : ℕ))) r).carrier) :
    Module.finrank E (stalkOne (phasePower K ι (↑(d + 1 : ℕ))) d).carrier = d := by
  have he := stalkEuler_phasePower (K := K) ι d
  rw [stalkEuler, finsum_eq_single _ (d : ℤ), Int.coe_negOnePow_natCast] at he
  · exact Int.ofNat_injective (mul_left_cancel₀ (pow_ne_zero d (by decide : (-1 : ℤ) ≠ 0)) he)
  intro r hr
  have := h r hr
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

theorem phase_realizesAtOne_of_vanishing (d : ℕ)
    (h : ∀ r : ℤ, r ≠ d →
      Subsingleton (stalkOne (phasePower K ι (↑(d + 1 : ℕ))) r).carrier) :
    RealizesAtOne ι (trace ι (phasePower K ι (↑(d + 1 : ℕ)))) (d + 1) := by
  have hr := finrank_stalkOne_phasePower ι d h
  apply realizesAtOne_of_middle ι (mixed_phasePower ι _) (i := (d : ℤ))
  · rw [Int.natAbs_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    linarith
  exact ⟨h, hr.le.trans (Nat.le_succ _)⟩

open LegendreSheaf TameCurveBound

local notation "Y" => legendreBase K
local notation "J" => jacobiKernel K 2 ι
local notation "Q" d:max => phasePower K ι (↑(d : ℕ))

/-- An alternative to concentration of the full stalk. On the twice-punctured affine
line, model the last integrand by a lisse sheaf. Affineness handles degree zero.
Trivial geometric coinvariants handle degree two. No Betti number is assumed. -/
structure PhaseCurve (d : ℕ) where
  sheaf : WeilSheaf K 2 Y
  lisse : sheaf.IsLisse
  coinv : Subsingleton (sheaf.geometricCoinvariants lisse).carrier
  weight : (WeilSheaf.toComplex.obj sheaf).IsMixedOfWeightsAtMost ι (-2)
  compare : ∀ (n : ℕ), n ≠ 0 → ∀ y : (Y ↘ Spec (.of K)).fieldPoints (L n),
    (J).sheaf.traceFunction n y * (Q d).traceFunction n
      (gmPoint K n (gmPointsEquiv K (L n) ((parameterMap K).mapFieldPoints (L n) y))⁻¹) =
      (-1 : E) ^ (d + 1) * sheaf.traceFunction n y

omit [Fintype K] in
/-- Weight of the final integrand using the previous power in degree `d - 1`. -/
theorem mixed_tensor_inverse [Finite K] (A : WeilSheaf K 2 Y) (hl : A.IsLisse)
    (ha : A.IsPunctuallyPureOfWeight ι (-1)) (B : WeilComplex K 2 (gmScheme K))
    (d : ℕ) (hb : B.IsMixedOfWeightsAtMost ι (-((d : ℤ).natAbs : ℝ))) :
    (WeilSheaf.toComplex.obj (A.tensorObj
      ((WeilSheaf.upperStar (parameterMap K ≫ gmInv K)).obj
        ((WeilComplex.homologySheaf ((d : ℤ) - 1)).obj B)) hl)).IsMixedOfWeightsAtMost ι (-2) := by
  have hw := hb ((d : ℤ) - 1)
  rw [Int.natAbs_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_one,
    show -(d : ℝ) + (d - 1) = -1 by ring] at hw
  have ht := ha.isMixedOfWeightsAtMost.tensorObj hl (hw.upperStar (parameterMap K ≫ gmInv K))
  rw [show (-1 : ℝ) + -1 = -2 by norm_num] at ht
  exact (WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr ht

omit [Fact (ringChar K ≠ 2)] [Fintype K] in
private lemma inverse_parameter [Finite K] (n : ℕ) (y : (Y ↘ Spec (.of K)).fieldPoints (L n)) :
    (parameterMap K ≫ gmInv K).mapFieldPoints (L n) y =
      gmPoint K n (gmPointsEquiv K (L n) ((parameterMap K).mapFieldPoints (L n) y))⁻¹ := by
  apply (gmPointsEquiv K (L n)).injective
  rw [gmPoint, Equiv.apply_symm_apply]
  apply eq_inv_of_mul_eq_one_right
  apply Units.ext
  simp only [Units.val_mul, Units.val_one, gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rw [← map_mul, ← map_mul, ← map_mul, gmInv_coord, map_one, map_one, map_one]

omit [Fintype K] in
private lemma tensor_inverse_trace [Finite K] (A : WeilSheaf K 2 Y) (hl : A.IsLisse)
    (B : WeilComplex K 2 (gmScheme K)) (d : ℕ)
    (hv : ∀ i : ℤ, i ≠ (d : ℤ) - 1 → IsZero ((WeilSheaf.upperStar
      (parameterMap K ≫ gmInv K)).obj ((WeilComplex.homologySheaf i).obj B)))
    (n : ℕ) (y : (Y ↘ Spec (.of K)).fieldPoints (L n)) :
    A.traceFunction n y * B.traceFunction n
        ((parameterMap K ≫ gmInv K).mapFieldPoints (L n) y) =
      (-1 : E) ^ (d + 1) * (A.tensorObj ((WeilSheaf.upperStar
        (parameterMap K ≫ gmInv K)).obj
          ((WeilComplex.homologySheaf ((d : ℤ) - 1)).obj B)) hl).traceFunction n y := by
  rw [WeilComplex.traceFunction, finsum_eq_single _ ((d : ℤ) - 1),
    WeilSheaf.traceFunction_tensorObj, WeilSheaf.traceFunction_upperStar]
  · have hs : (((d : ℤ) - 1).negOnePow : ℤ) = (-1 : ℤ) ^ (d + 1) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Int.coe_negOnePow_natCast,
        pow_succ]
      rfl
    rw [hs, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_left_comm, mul_comm
      (A.traceFunction n y)]
  intro i hi
  have h := WeilSheaf.traceFunction_eq_zero_of_isZero _ (hv i hi) n y
  rw [WeilSheaf.traceFunction_upperStar] at h
  rw [h, smul_zero]

/-- The actual middle sheaf suffices on the punctured line. The arguments `A` and
`B` name the Jacobi line and the preceding convolution, respectively. -/
theorem nonempty_phaseCurve_of_restriction (d : ℕ)
    (A : WeilSheaf K 2 Y) (ha : A = (J).sheaf) (hl : A.IsLisse)
    (B : WeilComplex K 2 (gmScheme K)) (hb : B = Q d)
    (hv : ∀ i : ℤ, i ≠ (d : ℤ) - 1 → IsZero ((WeilSheaf.upperStar
      (parameterMap K ≫ gmInv K)).obj ((WeilComplex.homologySheaf i).obj B)))
    (hf : (A.tensorObj ((WeilSheaf.upperStar (parameterMap K ≫ gmInv K)).obj
      ((WeilComplex.homologySheaf ((d : ℤ) - 1)).obj B)) hl).IsLisse)
    (hc : Subsingleton ((A.tensorObj ((WeilSheaf.upperStar (parameterMap K ≫ gmInv K)).obj
      ((WeilComplex.homologySheaf ((d : ℤ) - 1)).obj B)) hl).geometricCoinvariants hf).carrier) :
    Nonempty (PhaseCurve (K := K) ι d) := by
  have hA : A.IsPunctuallyPureOfWeight ι (-1) := by
    rw [ha]
    exact isPure_jacobiKernel (K := K) ι
  have hB : B.IsMixedOfWeightsAtMost ι (-((d : ℤ).natAbs : ℝ)) := by
    rw [hb]
    exact mixed_phasePower (K := K) ι _
  refine ⟨⟨_, hf, hc, mixed_tensor_inverse ι A hl hA B d hB, ?_⟩⟩
  intro n _ y
  have h := tensor_inverse_trace A hl B d hv n y
  rw [inverse_parameter] at h
  rw [← hb]
  exact (congrArg (fun Z : WeilSheaf K 2 Y ↦ Z.traceFunction n y * B.traceFunction n
    (gmPoint K n (gmPointsEquiv K (L n)
      ((parameterMap K).mapFieldPoints (L n) y))⁻¹)) ha.symm).trans h

theorem phaseTrace_of_curve {d : ℕ} (H : PhaseCurve (K := K) ι d) {n : ℕ} (hn : n ≠ 0) :
    (Q (d + 1)).traceFunction n (gmPoint K n 1) = (-1 : E) ^ d *
      LinearMap.trace E _ ((H.sheaf.compactlySupportedCohomology 1).frobeniusEnd ^ n) := by
  have hp : Q (d + 1) = multConv J (Q d) := by
    have h (i : ℕ) : phaseKernel K ι (↑i) = J := by simp [phaseKernel]
    simp only [phasePower, h, Int.natAbs_natCast, List.replicate_succ, iteratedMultConv,
      List.foldr_cons]
  rw [hp, traceFunction_multConv_support _ _ hn, ← neg_neg (LinearMap.trace E _ _),
    ← sum_traceFunction_eq_neg_trace_h1 H.lisse H.coinv hn, ← neg_mul_eq_mul_neg,
    ← mul_neg_one, mul_right_comm, ← pow_succ, mul_finsum]
  refine finsum_congr fun y ↦ ?_
  simp only [one_mul]
  exact H.compare n hn y

/-- All extension degrees together determine the first Betti number. -/
theorem finrank_phaseCurve {d : ℕ} (H : PhaseCurve (K := K) ι d) :
    Module.finrank E (H.sheaf.compactlySupportedCohomology 1).carrier = d := by
  obtain ⟨s, hs, hs₀, he⟩ := series_stalk (Q (d + 1))
  have ht := (Series.trace (R := ⊤) (H.sheaf.compactlySupportedCohomology 1)
    (fun _ _ ↦ trivial)).scale ((-1 : E) ^ d)
  have h := hs.eq_zero ht (by
    intro n hn
    rw [he]
    exact phaseTrace_of_curve ι H hn)
  rw [hs₀, stalkEuler_phasePower, pow_zero, LinearMap.trace_one, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast] at h
  exact Nat.cast_injective (R := E) (mul_left_cancel₀ (pow_ne_zero d (by norm_num : (-1 : E) ≠ 0))
    h.symm)

theorem phase_realizesAtOne_of_curve {d : ℕ} (H : PhaseCurve (K := K) ι d) :
    RealizesAtOne ι (trace ι (Q (d + 1))) (d + 1) := by
  refine ⟨H.sheaf.compactlySupportedCohomology 1, ?_, ?_, ?_⟩
  · have hw := H.weight.hasWeightsAtMostOver_compactlySupportedCohomology 1
    rw [FrobeniusModule.HasWeightsAtMostOver, Int.cast_one, Nat.card_eq_fintype_card,
      show (-2 : ℝ) + 1 = -1 by norm_num] at hw
    exact hw
  · exact (finrank_phaseCurve ι H).le.trans (Nat.le_succ _)
  · rw [trace, gmBasePoint, map_one, phaseTrace_of_curve ι H one_ne_zero, pow_one, map_mul,
      map_pow, map_neg, map_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

end PhaseEuler

section Rank

/-- The integral solution of the Clebsch–Gordan rank recurrence with equality. -/
def rankBound (m n : ℕ) (j : ℤ) : ℕ :=
  (m + 1) * (n + 1) * j.natAbs + 2 * ((m + 2).choose 3 * (n + 1) +
    (n + 2).choose 3 * (m + 1))

theorem rankBound_phase (j : ℤ) : rankBound 0 0 j = j.natAbs := by
  simp [rankBound]

theorem rankBound_firstRight (j : ℤ) : rankBound 0 1 j = 2 * rankBound 0 0 j + 2 := by
  simp [rankBound]

theorem rankBound_firstLeft (n : ℕ) (j : ℤ) :
    rankBound 1 n j = 2 * rankBound 0 n j + 2 * (n + 1) := by
  simp [rankBound]
  ring

theorem rankBound_stepLeft (m n : ℕ) (j : ℤ) :
    rankBound (m + 2) n j + rankBound m n j =
      2 * rankBound (m + 1) n j + 2 * (m + 2) * (n + 1) := by
  unfold rankBound
  rw [show m + 1 + 2 = m + 2 + 1 by omega, Nat.choose_succ_succ' (m + 2 + 1) 2,
    Nat.choose_succ_succ' (m + 2) 2, Nat.choose_succ_succ' (m + 2) 1, Nat.choose_one_right]
  ring

theorem rankBound_stepRight (n : ℕ) (j : ℤ) :
    rankBound 0 (n + 2) j + rankBound 0 n j =
      2 * rankBound 0 (n + 1) j + 2 * (n + 2) := by
  have hs (a b : ℕ) : rankBound a b j = rankBound b a j := by unfold rankBound; ring
  rw [hs 0 (n + 2), hs 0 n, hs 0 (n + 1), rankBound_stepLeft, zero_add, mul_one]

end Rank

section Reduction

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)] (ι : PadicAlgCl l →+* ℂ)

local notation "q" => Fintype.card K
local notation "D" m:max n:max => ((m + 1 : ℝ) * (n + 1 : ℝ))

local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)

omit [DecidableEq K] in
/-- Translating the character by the quadratic line interchanges the two Legendre
factors and reverses the sign of the phase. This includes the exceptional characters. -/
theorem sumTrace_marginalTerms_swap (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    sumTrace ι (marginalTerms K ι m n j) 1 = sumTrace ι (marginalTerms K ι n m (-j)) 1 := by
  classical
  let := Fintype.ofFinite (MulChar K ℂ)
  apply mul_left_cancel₀
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card (MulChar K ℂ) : ℂ) ≠ 0)
  rw [← sum_mellinTransform, ← sum_mellinTransform]
  refine Fintype.sum_equiv (Equiv.mulRight χ) _ _ fun η ↦ ?_
  have hc : MulChar.IsQuadratic χ := (quadraticChar_isQuadratic K).comp _
  have he : η * χ * χ = η := by rw [mul_assoc, ← sq, hc.sq_eq_one, mul_one]
  change _ = mellinTransform (sumTrace ι (marginalTerms K ι n m (-j))) (η * χ)
  rw [mellinTransform_marginalTerms, mellinTransform_marginalTerms,
    he, mellinTransform_phasePower ι η hq, mellinTransform_phasePower ι (η * χ) hq,
    Int.natAbs_neg]
  congr 1
  · exact mul_comm _ _
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [ite_eq_left hj, ite_eq_right (by omega : ¬ -j < 0)]
  · simp
  · rw [ite_eq_right (not_lt.mpr hj.le), ite_eq_left (by omega : -j < 0), he]

omit [DecidableEq K] in
theorem sumTrace_marginalTerms_first :
    sumTrace ι (marginalTerms K ι 1 0 0) 1 = 0 := by
  classical
  change ((1 : ℤ) : ℂ) * trace ι (multConv (legendreKernel K l ι) (unitComplex K l)) 1 +
    0 = 0
  rw [trace_multConv, trace_unitComplex, conv_delta, legendreKernel, trace_fromParameter_one,
    mul_zero, add_zero]

omit [DecidableEq K] in
/-- In this range the rank bound absorbs the trivial estimate from inversion. -/
theorem realizesAtOne_large (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (h : D m n * Real.sqrt q ≤ rankBound m n j) :
    RealizesAtOne ι (sumTrace ι (marginalTerms K ι m n j)) (rankBound m n j) := by
  classical
  let L := marginalTerms K ι m n j
  let a := (L.map fun d ↦ (d.1 : PadicAlgCl l) *
    d.2.traceFunction 1 (gmBasePoint K 1)).sum
  refine realizesAtOne_of_bound ι (a := a) ?_ ?_
  · simp [a, L, map_list_sum, sumTrace, trace, Function.comp_def]
  exact (norm_one_le_of_mellinTransform
    (norm_mellinTransform_marginalTerms_le ι hq m n j)).trans
      ((le_div_iff₀ (by positivity)).mpr h)

/-- The integral rank bound satisfies all four recurrences with equality. The only remaining
input here is the identity trace of the explicit signed combination of convolutions. -/
theorem mellinConvolutionData_of_realizesAtOne (hq : q % 4 = 1)
    (h : ∀ (m n : ℕ) (j : ℤ), (m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0) →
      RealizesAtOne ι (sumTrace ι (marginalTerms K ι m n j)) (rankBound m n j)) :
    MellinConvolutionData hq ι (fun m n j ↦ rankBound m n j) where
  phase j := by rw [rankBound_phase, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  firstRight j := by rw [rankBound_firstRight]; push_cast; exact le_rfl
  stepRight n j := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (rankBound_stepRight n j)
    push_cast at he
    linarith only [he]
  firstLeft n j := by rw [rankBound_firstLeft]; push_cast; exact le_rfl
  stepLeft m n j := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (rankBound_stepLeft m n j)
    push_cast at he
    linarith only [he]
  fiber m n j hne := by
    obtain ⟨M, hw, hr, ht⟩ := h m n j hne
    refine ⟨sumTrace ι (marginalTerms K ι m n j), M, hw, Nat.cast_le.mpr hr, ht,
      fun η _ ↦ norm_mellinTransform_marginalTerms_le ι hq m n j η, ?_⟩
    intro η ha
    rw [mellinTransform_marginalTerms, mellinTransform_phasePower_of_admissible ι η hq j ha]

end Reduction

section ReductionTwo

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  (ι : PadicAlgCl 2 →+* ℂ)

local notation "q" => Fintype.card K
local notation "D" m:max n:max => ((m + 1 : ℝ) * (n + 1 : ℝ))

/-- The remaining local questions for the explicit linear combination.

For phase powers one may use concentration at the identity or a lisse model of the
final integrand on the twice-punctured affine line. Both give the same rank.
For the other powers a middle summand must account for the virtual trace at one. The two
inputs to its last curve integral have weights at most minus one. Concentration and rank
are required only at one. No character sums appear in these geometric conditions. -/
structure MiddleConvolutionInput : Prop where
  phase : ∀ d : ℕ, 4 < d + 1 → (↑(d + 1 : ℕ) : ℝ) < Real.sqrt q →
    (∀ r : ℤ, r ≠ d → Subsingleton (stalkOne (phasePower K ι (↑(d + 1 : ℕ))) r).carrier) ∨
      Nonempty (PhaseCurve (K := K) ι d)
  mixed : ∀ (m n : ℕ) (j : ℤ), 0 ≤ j → (m ≠ 0 ∨ n ≠ 0) → 1 < m + n + j.natAbs →
    (rankBound m n j : ℝ) < D m n * Real.sqrt q →
    ∃ (A : Kernel K 2) (B : WeilComplex K 2 (gmScheme K)),
      A.sheaf.IsMixedOfWeightsAtMost ι (-1) ∧ B.IsMixedOfWeightsAtMost ι (-1) ∧
      MiddleStalk (multConv A B) 1 (rankBound m n j) ∧
      ‖sumTrace ι (marginalTerms K ι m n j) 1‖ = ‖trace ι (multConv A B) 1‖

omit [DecidableEq K] in
private lemma realizes_nonneg (hq : q % 4 = 1) (h : MiddleConvolutionInput (K := K) ι)
    (m n : ℕ) (j : ℤ) (hj' : 0 ≤ j) (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0) :
    RealizesAtOne ι (sumTrace ι (marginalTerms K ι m n j)) (rankBound m n j) := by
  by_cases hb : D m n * Real.sqrt q ≤ rankBound m n j
  · exact realizesAtOne_large ι hq m n j hb
  by_cases hm : m ≠ 0 ∨ n ≠ 0
  · by_cases hd : 1 < m + n + j.natAbs
    · obtain ⟨A, B, hA, hB, hs, he⟩ := h.mixed m n j hj' hm hd (lt_of_not_ge hb)
      obtain ⟨M, hw, hr, ht⟩ := realizesAtOne_multConv ι A B hA hB hs
      exact ⟨M, hw, hr, he.trans ht⟩
    apply realizesAtOne_zero
    have he : j = 0 := by omega
    subst j
    rcases (by omega : m = 1 ∧ n = 0 ∨ m = 0 ∧ n = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sumTrace_marginalTerms_first ι
    rw [sumTrace_marginalTerms_swap ι hq, neg_zero, sumTrace_marginalTerms_first]
  push Not at hm
  obtain ⟨rfl, rfl⟩ := hm
  have hj : j ≠ 0 := by simpa using hne
  have he : sumTrace ι (marginalTerms K ι 0 0 j) = trace ι (phasePower K ι j) := by
    funext x
    simp [marginalTerms, chebyshev, sumTrace]
  rw [he, rankBound_phase]
  by_cases hd : j.natAbs ≤ 4 ∨ Real.sqrt q ≤ (j.natAbs : ℝ)
  · exact phase_realizesAtOne ι hq j hj hd
  push Not at hd
  obtain ⟨d, rfl⟩ := show ∃ d : ℕ, j = ↑(d + 1 : ℕ) from ⟨j.natAbs - 1, by omega⟩
  rw [Int.natAbs_natCast] at hd ⊢
  rcases h.phase d hd.1 hd.2 with hv | hH
  · exact phase_realizesAtOne_of_vanishing ι d hv
  exact phase_realizesAtOne_of_curve ι (Classical.choice hH)

omit [DecidableEq K] in
theorem realizesAtOne_of_input (hq : q % 4 = 1) (h : MiddleConvolutionInput (K := K) ι)
    (m n : ℕ) (j : ℤ) (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0) :
    RealizesAtOne ι (sumTrace ι (marginalTerms K ι m n j)) (rankBound m n j) := by
  rcases le_total 0 j with hj | hj
  · exact realizes_nonneg ι hq h m n j hj hne
  have hr : rankBound m n j = rankBound n m (-j) := by
    rw [rankBound, rankBound, Int.natAbs_neg]
    ring
  rw [hr]
  obtain ⟨M, hw, hd, he⟩ := realizes_nonneg ι hq h n m (-j) (neg_nonneg.mpr hj) (by omega)
  exact ⟨M, hw, hd, by rw [sumTrace_marginalTerms_swap ι hq, he]⟩

theorem mellinConvolutionData_of_middle (hq : q % 4 = 1)
    (h : MiddleConvolutionInput (K := K) ι) :
    MellinConvolutionData hq ι (fun m n j ↦ rankBound m n j) :=
  mellinConvolutionData_of_realizesAtOne ι hq (realizesAtOne_of_input ι hq h)

/-- The reduction may use the fixed coefficient prime two. -/
theorem mellin_marginal_of_middle
    (h : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      letI : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
      ∃ e : PadicAlgCl 2 →+* ℂ, MiddleConvolutionInput (K := F) e) :
    Mellin.MellinMarginalStmt := by
  apply mellin_marginal_of_convolution
  intro F _ _ _ hq
  let : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨e, he⟩ := h F hq
  exact ⟨2, inferInstance, inferInstance, e, _, mellinConvolutionData_of_middle e hq he⟩

/-- The same local hypotheses suffice for the joint polynomial law. -/
theorem pure_mellin_law_of_middle
    (h : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      letI : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
      ∃ e : PadicAlgCl 2 →+* ℂ, MiddleConvolutionInput (K := F) e) :
    ∀ (f : MvPolynomial (Fin 3) ℂ), ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
        (hq : Fintype.card K % 4 = 1),
        let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η ↦ η ^ 4 ≠ 1)
        adm.Nonempty →
        let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        ‖(adm.card : ℂ)⁻¹ *
          (∑ η ∈ adm,
            MvPolynomial.eval
              ![mellinAdjEig K hq η, mellinSignedSum K hq η,
                mellinSignedSum K hq (η * χℂ)] f) -
          ∫ x in (-1 : ℝ)..1,
            ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
              ∫ y in (-2 : ℝ)..2,
                ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ z in (-2 : ℝ)..2,
                    ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                      MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f‖ ≤
          C / Real.sqrt (Fintype.card K : ℝ) :=
  Mellin.pure_mellin_law_of_marginal (mellin_marginal_of_middle h)

end ReductionTwo

end Paley.Arithmetic.MellinMultConv

end

end
