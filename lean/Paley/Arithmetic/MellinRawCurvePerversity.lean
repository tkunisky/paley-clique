/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinCubicCharThreeAndIntegralWeights
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.LegendreIrreducibility
import all Paley.Arithmetic.MellinHigherDegree
import WeilConjectures.DeligneLaumon.AffineLine.PerverseTStructure
import WeilConjectures.DeligneLaumon.AffineLine.PunctualPart
import WeilConjectures.DeligneLaumon.Reduction.RelativeAffineLine
import WeilConjectures.WeilSheaf.ArtinSchreierNormalization
import WeilConjectures.WeilSheaf.UpperStarId

/-!
# Cohomological bounds for multiplicative convolution on the torus

Write $b = m + n + |j|$. The raw word has cohomology only in degrees $b-1$ and $b$.
The top sheaf is punctual and the other has no nonzero punctual subobject.

* For the upper bound, multiplication is quasi-finite on the pullback of a finite support.
 Truncation then reduces the new top degree to a subquotient of a degree-two direct image.
* For the lower bound, a fibre of multiplication maps étale to the second torus.
 Pullback along that map and tensoring with a lisse sheaf preserve the absence of punctual
 subobjects. This kills the degree-zero direct image. The compactly supported cohomology
 of the whole word also vanishes below $b$, which supplies the subobject condition again.
* To compute the generic rank, choose a closed point in a dense lisse open outside the top
 support and the identity. Comparison over a tower of finite fields reduces the calculation
 to the rational Euler formula. Even powers suffice and remove a normalization sign.

The resulting bound on the negative rank is independent of $j$. The last section treats
the separate trace-pair condition for the marginal spectra.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Pretriangulated WeilSheaf WeilComplex
open scoped ProEtale

namespace Paley.Arithmetic.MellinMultConv

open FiniteField QuadraticKummer MellinSheaf LegendreSymPower MellinModTwoEuler NecklaceSealing

attribute [local instance] extensionFintype extensionDecidableEq
attribute [local instance 1100] CategoryTheory.instOverClass

local notation "pt" k:max => Spec (CommRingCat.of k)
local notation "E" => PadicAlgCl 2

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

local notation "q" => Fintype.card K
local notation "L" n:max => galoisExtension K n
local notation "G" => gmScheme K
local notation "π₀" => G ↘ pt K
local notation "H" i:max => WeilComplex.homologySheaf i

/-! ## The change of coordinates $(x,y) ↦ (y,xy)$ -/

section Geometry

variable {k : Type} [Field k] {U : Scheme} [U.Over (pt k)]
  (j : U ⟶ gmScheme k)

local notation "T" => torusProduct k (gmScheme k)
local notation "pr" => fst k (gmScheme k)
local notation "out" => snd k (gmScheme k)

private def pairMul : torusProduct k U ⟶ T :=
  pullback.lift (snd k U) (mulAlong k j) (by rw [comp_over, comp_over])

private lemma pairMul_fst : pairMul j ≫ pr = snd k U := pullback.lift_fst _ _ _

private lemma pairMul_snd : pairMul j ≫ out = mulAlong k j := pullback.lift_snd _ _ _

private def ratio (k : Type) [Field k] : torusProduct k (gmScheme k) ⟶ gmScheme k :=
  gmOfUnit k _ (((gmCoord_unit k).map (snd k (gmScheme k)).appTop.hom).mul
    ((gmCoord_unit k).map (fst k (gmScheme k) ≫ gmInv k).appTop.hom))

private lemma ratio_coord {X : Scheme} (a : X ⟶ T) :
    (a ≫ ratio k).appTop (gmCoord k) * (a ≫ pr).appTop (gmCoord k) =
      (a ≫ out).appTop (gmCoord k) := by
  rw [ratio, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmOfUnit_coord, map_mul,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, ← Category.assoc, Scheme.Hom.comp_appTop (a ≫ pr) (gmInv k),
    CommRingCat.comp_apply, mul_assoc, mul_comm _ ((a ≫ pr).appTop _), ← map_mul,
    gmInv_coord, map_one, mul_one]

variable [j.IsOver (pt k)] [IsOpenImmersion j]

private lemma pairMul_open : IsOpenImmersion (pairMul j) := by
  have : (ratio k).IsOver (pt k) := by unfold ratio; infer_instance
  have e : pairMul j ≫ ratio k = fst k U ≫ j := by
    apply gm_ext k
    · rw [Category.assoc, comp_over, show T ↘ pt k = pr ≫ gmScheme k ↘ pt k from rfl,
        ← Category.assoc, pairMul_fst, comp_over, comp_over]
    apply ((gmCoord_unit k).map (snd k U).appTop.hom).mul_right_cancel
    have h := ratio_coord (pairMul j)
    rwa [pairMul_fst, pairMul_snd, mulAlong_coord] at h
  suffices IsPullback (fst k U) (pairMul j) j (ratio k) from
    MorphismProperty.of_isPullback this inferInstance
  refine IsPullback.mk' e.symm ?_ ?_
  · intro X a b hf hp
    apply pullback.hom_ext (f := U ↘ pt k) (g := gmScheme k ↘ pt k) hf
    change a ≫ snd k U = b ≫ snd k U
    simpa only [Category.assoc, pairMul_fst] using congrArg (· ≫ pr) hp
  intro X a b hab
  have hb : a ≫ U ↘ pt k = (b ≫ pr) ≫ gmScheme k ↘ pt k := by
    simpa only [Category.assoc, comp_over] using congrArg (· ≫ gmScheme k ↘ pt k) hab
  let c : X ⟶ torusProduct k U := pullback.lift a (b ≫ pr) hb
  have hf : c ≫ fst k U = a := pullback.lift_fst _ _ _
  have hs : c ≫ snd k U = b ≫ pr := pullback.lift_snd _ _ _
  refine ⟨c, hf, ?_⟩
  apply pullback.hom_ext (f := gmScheme k ↘ pt k) (g := gmScheme k ↘ pt k)
  · change (c ≫ pairMul j) ≫ pr = _
    rw [Category.assoc, pairMul_fst, hs]
    rfl
  change (c ≫ pairMul j) ≫ out = b ≫ out
  rw [Category.assoc, pairMul_snd]
  apply gm_ext k
  · rw [Category.assoc, comp_over, show torusProduct k U ↘ pt k =
      fst k U ≫ U ↘ pt k from rfl, ← Category.assoc, hf, hb, Category.assoc,
      comp_over pr, Category.assoc b out, comp_over out]
  rw [coord_mulAlong, ← Category.assoc, hf, hab, hs, ratio_coord]

private lemma qf_restrict {Z Y : Scheme} [Z.Over (pt k)] [IsFinite (Z ↘ pt k)]
    (i : Z ⟶ gmScheme k) [i.IsOver (pt k)] (u : Y ⟶ Z) (v : Y ⟶ torusProduct k U)
    (h : IsPullback u v i (snd k U)) : LocallyQuasiFinite (v ≫ mulAlong k j) := by
  let g : torusProduct k Z ⟶ T :=
    pullback.lift (fst k Z ≫ i) (snd k Z) (by rw [Category.assoc, comp_over, comp_over, comp_over])
  have hg : g ≫ out = snd k Z := pullback.lift_snd _ _ _
  have hp : IsPullback (fst k Z) g i pr := by
    have hd : IsPullback pr out (gmScheme k ↘ pt k) (gmScheme k ↘ pt k) :=
      IsPullback.of_hasPullback _ _
    apply IsPullback.of_bot _ (show fst k Z ≫ i = g ≫ pr from (pullback.lift_fst _ _ _).symm) hd
    rw [comp_over, hg]
    exact IsPullback.of_hasPullback _ _
  let t := hp.lift u (v ≫ pairMul j) (by rw [Category.assoc, pairMul_fst, h.w])
  have ht : t ≫ g = v ≫ pairMul j := hp.lift_snd _ _ _
  have ht' : IsPullback t v g (pairMul j) := by
    apply IsPullback.of_right _ ht hp
    rw [pairMul_fst, show t ≫ fst k Z = u from hp.lift_fst _ _ _]
    exact h
  have : IsOpenImmersion t := MorphismProperty.of_isPullback ht'.flip (pairMul_open j)
  have : IsFinite (snd k Z) :=
    inferInstanceAs (IsFinite (pullback.snd (Z ↘ pt k) (gmScheme k ↘ pt k)))
  rw [← pairMul_snd j, ← Category.assoc, ← ht, Category.assoc, hg]
  infer_instance

private lemma etale_restrict {Z Y : Scheme} [Z.Over (pt k)] [Etale (Z ↘ pt k)]
    (i : Z ⟶ gmScheme k) [i.IsOver (pt k)] (v : Y ⟶ torusProduct k U) (u : Y ⟶ Z)
    (h : IsPullback v u (mulAlong k j) i) : Etale (v ≫ snd k U) := by
  let g : torusProduct k Z ⟶ T :=
    pullback.lift (snd k Z) (fst k Z ≫ i) (by rw [comp_over, Category.assoc, comp_over, comp_over])
  have hg : g ≫ pr = snd k Z := pullback.lift_fst _ _ _
  have hp : IsPullback (fst k Z) g i out := by
    have hd : IsPullback out pr (gmScheme k ↘ pt k) (gmScheme k ↘ pt k) :=
      (IsPullback.of_hasPullback _ _).flip
    apply IsPullback.of_bot _ (show fst k Z ≫ i = g ≫ out from (pullback.lift_snd _ _ _).symm) hd
    rw [comp_over, hg]
    exact IsPullback.of_hasPullback _ _
  let t := hp.lift u (v ≫ pairMul j) (by rw [Category.assoc, pairMul_snd, h.w])
  have ht : t ≫ g = v ≫ pairMul j := hp.lift_snd _ _ _
  have ht' : IsPullback t v g (pairMul j) := by
    apply IsPullback.of_right _ ht hp
    rw [pairMul_snd, show t ≫ fst k Z = u from hp.lift_fst _ _ _]
    exact h.flip
  have : IsOpenImmersion t := MorphismProperty.of_isPullback ht'.flip (pairMul_open j)
  have : Etale (snd k Z) :=
    inferInstanceAs (Etale (pullback.snd (Z ↘ pt k) (gmScheme k ↘ pt k)))
  rw [← pairMul_fst j, ← Category.assoc, ← ht, Category.assoc, hg]
  infer_instance

end Geometry

/-! ## Amplitude on sheaves and on punctual sheaves -/

section Sheaves

omit [Fintype K]
variable [Finite K]

attribute [local instance] smooth_mul torus_smooth

/-- A sheaf contributes to a convolution only in degrees zero, one and two. -/
theorem isZero_multConv_sheaf_outside (A : Kernel K 2) [IsAffine A.X]
    [SmoothOfRelativeDimension 1 (A.X ↘ pt K)] (F : WeilSheaf K 2 G)
    (i : ℤ) (hi : i < 0 ∨ 2 < i) :
    IsZero ((H i).obj (multConv A (toComplex.obj F))) := by
  rw [multConv, boxTensor]
  exact pull_range (fst K A.X) (snd K A.X) _ (affine_mul A) _ A.lisse F i hi

private lemma closed_iso {X Z U : Scheme} [X.Over (pt K)] [Z.Over (pt K)] [U.Over (pt K)]
    [LocallyOfFiniteType (X ↘ pt K)] [IsSeparated (X ↘ pt K)] [QuasiCompact (X ↘ pt K)]
    (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (pt K)] [QuasiCompact j]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (pt K)]
    (hi : Set.range i.base = (Set.range j.base)ᶜ)
    (F : WeilSheaf K 2 X) (hz : IsZero ((WeilSheaf.upperStar j).obj F)) :
    Nonempty (toComplex.obj F ≅ (derivedLowerShriek K 2 i).obj
      (toComplex.obj ((WeilSheaf.upperStar i).obj F))) := by
  obtain ⟨T, hT, ⟨e⟩, ⟨a⟩, ⟨b⟩⟩ := exists_distTriang_openClosed j i
    (by rw [hi]; exact isCompl_compl) (toComplex.obj F)
  have hu := (toComplex.map_isZero hz).of_iso ((toComplexCompUpperStarIso j).app F)
  have : IsIso T.mor₂ := (Triangle.isZero₁_iff_isIso₂ _ hT).mp
    (((derivedLowerShriek K 2 j).map_isZero hu).of_iso e)
  obtain ⟨d⟩ := nonempty_derivedLowerShriekIsoDerivedLowerStar i
    ((WeilComplex.upperStar i).obj (toComplex.obj F))
  exact ⟨a.symm ≪≫ asIso T.mor₂ ≪≫ b ≪≫ d.symm ≪≫
    (derivedLowerShriek K 2 i).mapIso ((toComplexCompUpperStarIso i).app F)⟩

private lemma punctual_open {X : Scheme} [X.Over (pt K)]
    [LocallyOfFiniteType (X ↘ pt K)] [QuasiCompact (X ↘ pt K)]
    (F : WeilSheaf K 2 X) (hf : F.support.Finite) :
    ∃ U : X.Opens, ((U : Set X)ᶜ).Finite ∧ IsZero ((WeilSheaf.upperStar U.ι).obj F) := by
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType (X ↘ pt K)
  let S : Set X := ⋃ x ∈ F.support, {x.val}
  have hc : IsClosed S :=
    hf.isClosed_biUnion fun x _ ↦ X.isClosed_singleton_of_mem_finitePoints x.property
  let U : X.Opens := ⟨Sᶜ, hc.isOpen_compl⟩
  have hU : ((U : Set X)ᶜ).Finite := by
    rw [show (U : Set X) = Sᶜ from rfl, compl_compl]
    exact hf.biUnion fun _ _ ↦ Set.finite_singleton _
  have hz : IsZero ((WeilSheaf.upperStar U.ι).obj F) := by
    refine isZero_upperStar_of_forall_notMem_support U.ι F fun y hy ↦ ?_
    have hy' : U.ι.base y.val ∈ (U : Set X) := by
      exact y.val.property
    exact hy' (Set.mem_biUnion hy rfl)
  exact ⟨U, hU, hz⟩

private lemma punctual_presentation {X : Scheme} [X.Over (pt K)]
    [LocallyOfFiniteType (X ↘ pt K)] [IsSeparated (X ↘ pt K)] [QuasiCompact (X ↘ pt K)]
    (F : WeilSheaf K 2 X) (hf : F.support.Finite) :
    ∃ (Z : Scheme) (_ : Z.Over (pt K)) (i : Z ⟶ X) (_ : IsClosedImmersion i)
      (_ : i.IsOver (pt K)) (_ : IsFinite (Z ↘ pt K)),
      Nonempty (toComplex.obj F ≅ (derivedLowerShriek K 2 i).obj
        (toComplex.obj ((WeilSheaf.upperStar i).obj F))) := by
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType (X ↘ pt K)
  obtain ⟨U, hU, hz⟩ := punctual_open F hf
  obtain ⟨Z, h₀, i, h₁, h₂, hi, hZ⟩ := U.exists_isClosedImmersion_isFinite_compl (k₀ := K) hU
  refine ⟨Z, h₀, i, h₁, h₂, hZ, ?_⟩
  exact closed_iso U.ι i (by rwa [Scheme.Opens.range_ι]) F hz

private lemma punctual_vanish {X Y Z : Scheme} [X.Over (pt K)] [Y.Over (pt K)]
    [Z.Over (pt K)] [LocallyOfFiniteType (X ↘ pt K)] [QuasiCompact (X ↘ pt K)]
    [IsSeparated (X ↘ pt K)] [LocallyOfFiniteType (Y ↘ pt K)]
    (p s : X ⟶ G) [p.IsOver (pt K)] [s.IsOver (pt K)]
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (D : WeilSheaf K 2 X) (hd : D.IsLisse)
    (i : Z ⟶ G) [IsClosedImmersion i] [i.IsOver (pt K)]
    (u : Y ⟶ Z) (v : Y ⟶ X) [u.IsOver (pt K)] [v.IsOver (pt K)] [IsClosedImmersion v]
    (h : IsPullback u v i s) [LocallyQuasiFinite (v ≫ p)]
    (F : WeilSheaf K 2 G) (B : WeilSheaf K 2 Z)
    (e : toComplex.obj F ≅ (derivedLowerShriek K 2 i).obj (toComplex.obj B))
    (r : ℤ) (hr : 0 < r) :
    IsZero ((H r).obj ((derivedLowerShriek K 2 p).obj
      ((tensorLisse D hd).obj ((WeilComplex.upperStar s).obj (toComplex.obj F))))) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n := ⟨r.toNat, by omega⟩
  have hn : 0 < n := by omega
  obtain ⟨a⟩ := nonempty_upperStarDerivedLowerShriekIso_of_isPullback h (toComplex.obj B)
  obtain ⟨b⟩ := nonempty_tensorLisseDerivedLowerShriekIso v D hd
    ((WeilComplex.upperStar u).obj (toComplex.obj B))
  obtain ⟨c⟩ := nonempty_derivedLowerShriekCompIso (k₀ := K) (l := 2) v p (v ≫ p) rfl
  let d := (WeilSheaf.upperStar v).obj D
  have hd' : d.IsLisse := hd.upperStar v
  let M := (WeilSheaf.upperStar u).obj B
  let t := (tensorLisse d hd').mapIso ((toComplexCompUpperStarIso u).app B) ≪≫
    tensorLisseObjToComplexIso d hd' M
  have hz : IsZero ((H (n : ℤ)).obj ((derivedLowerShriek K 2 (v ≫ p)).obj
      (toComplex.obj (d.tensorObj M hd')))) :=
    isZero_higherLowerShriek_of_quasiFinite (v ≫ p) n hn (d.tensorObj M hd')
  let w : (derivedLowerShriek K 2 p).obj
      ((tensorLisse D hd).obj ((WeilComplex.upperStar s).obj (toComplex.obj F))) ≅
      (derivedLowerShriek K 2 (v ≫ p)).obj (toComplex.obj (d.tensorObj M hd')) :=
    (derivedLowerShriek K 2 p).mapIso
    ((tensorLisse D hd).mapIso ((WeilComplex.upperStar s).mapIso e ≪≫ a) ≪≫ b) ≪≫
    (c.app _).symm ≪≫ (derivedLowerShriek K 2 (v ≫ p)).mapIso t
  exact hz.of_iso ((H (n : ℤ)).mapIso w)

private lemma push_punctual {X : Scheme} [X.Over (pt K)]
    [LocallyOfFiniteType (X ↘ pt K)] [QuasiCompact (X ↘ pt K)] [IsSeparated (X ↘ pt K)]
    (p s : X ⟶ G) [p.IsOver (pt K)] [s.IsOver (pt K)]
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (D : WeilSheaf K 2 X) (hd : D.IsLisse)
    (hq : ∀ {Z Y : Scheme} [Z.Over (pt K)] [IsFinite (Z ↘ pt K)]
      (i : Z ⟶ G) [i.IsOver (pt K)] (u : Y ⟶ Z) (v : Y ⟶ X),
      IsPullback u v i s → LocallyQuasiFinite (v ≫ p))
    (F : WeilSheaf K 2 G) (hf : F.support.Finite) (r : ℤ) (hr : 0 < r) :
    IsZero ((H r).obj ((derivedLowerShriek K 2 p).obj
      ((tensorLisse D hd).obj ((WeilComplex.upperStar s).obj (toComplex.obj F))))) := by
  obtain ⟨Z, _, i, _, _, _, ⟨e⟩⟩ := punctual_presentation F hf
  obtain ⟨Y, u, v, h⟩ : ∃ (Y : Scheme) (u : Y ⟶ Z) (v : Y ⟶ X),
      IsPullback u v i s := ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  let _ : Y.Over (pt K) := ⟨v ≫ X ↘ pt K⟩
  have : v.IsOver (pt K) := ⟨rfl⟩
  have : u.IsOver (pt K) := ⟨by rw [← comp_over i, ← Category.assoc, h.w, Category.assoc,
    comp_over, comp_over]⟩
  have : IsClosedImmersion v := MorphismProperty.of_isPullback h inferInstance
  have : LocallyOfFiniteType (Y ↘ pt K) := by rw [← comp_over v]; infer_instance
  have := hq i u v h
  exact punctual_vanish p s D hd i u v h F ((WeilSheaf.upperStar i).obj F) e r hr

private lemma push_tensor {T X : Scheme} [T.Over (pt K)] [X.Over (pt K)]
    [LocallyOfFiniteType (T ↘ pt K)] [QuasiCompact (T ↘ pt K)] [IsSeparated (T ↘ pt K)]
    (f : T ⟶ X) (s p : T ⟶ G) [f.IsOver (pt K)] [s.IsOver (pt K)] [p.IsOver (pt K)]
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (D : WeilSheaf K 2 X) (hd : D.IsLisse)
    (hq : ∀ {Z Y : Scheme} [Z.Over (pt K)] [IsFinite (Z ↘ pt K)]
      (i : Z ⟶ G) [i.IsOver (pt K)] (u : Y ⟶ Z) (v : Y ⟶ T),
      IsPullback u v i s → LocallyQuasiFinite (v ≫ p))
    (F : WeilSheaf K 2 G) (hf : F.support.Finite) (r : ℤ) (hr : 0 < r) :
    IsZero ((H r).obj ((derivedLowerShriek K 2 p).obj
      (tensorPullbacks f s D hd (toComplex.obj F)))) :=
  push_punctual p s ((WeilSheaf.upperStar f).obj D) (hd.upperStar f) hq F hf r hr

/-- For a punctual second factor the multiplication map on the support is quasi-finite.
Consequently no positive direct image survives. -/
theorem isZero_multConv_of_support_finite (A : Kernel K 2) [IsOpenImmersion A.inc]
    (F : WeilSheaf K 2 G) (hf : F.support.Finite) (r : ℤ) (hr : 0 < r) :
    IsZero ((H r).obj (multConv A (toComplex.obj F))) := by
  rw [multConv, boxTensor]
  exact push_tensor (fst K A.X) (snd K A.X) (mulAlong K A.inc) A.sheaf A.lisse
    (fun i _ u v h ↦ qf_restrict A.inc i u v h) F hf r hr

end Sheaves

/-! ## Upper bounds by truncation -/

section Devissage

omit [Fintype K]
variable [Finite K]

private lemma abelian_balanced {A : Type*} [Category* A] [Abelian A] :
    CategoryTheory.Balanced A := inferInstance

private lemma cut (C : WeilComplex K 2 G) (b : ℤ) (h : C.obj.IsLE b) :
    ∃ (X Z : WeilComplex K 2 G) (f : X ⟶ C) (g : C ⟶ Z) (t : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g t ∈ distTriang _ ∧ X.obj.IsLE (b - 1) ∧
        (∀ a : ℤ, C.obj.IsGE a → X.obj.IsGE a) ∧
        (∀ a : ℤ, a < b → Nonempty ((H a).obj X ≅ (H a).obj C)) ∧
        Nonempty (Z ≅ (toComplex.obj ((H b).obj C))⟦-b⟧) := by
  have := abelian_balanced (A := WeilSheaf K 2 G)
  obtain ⟨X, Z, f, g, t, ht, hx, hz, ha, hb⟩ := exists_distTriang_truncLT C b
  let T := Triangle.mk f g t
  refine ⟨X, Z, f, g, t, ht, hx, ha, ?_, ?_⟩
  · intro a hlt
    have h₁ := (isGE_iff_isZero_homologySheaf Z b).mp hz
    have : Mono ((H a).map f) := (homologySheaf_exact₁ T (a - 1) a ht (by omega)).mono_g
      ((h₁ _ (by omega)).eq_of_src _ _)
    have : Epi ((H a).map f) :=
      (homologySheaf_exact₂ T a ht).epi_f ((h₁ _ hlt).eq_of_tgt _ _)
    have := isIso_of_mono_of_epi ((H a).map f)
    exact ⟨asIso ((H a).map f)⟩
  have h₁ := (isLE_iff_isZero_homologySheaf X (b - 1)).mp hx
  have : Mono ((H b).map g) :=
    (homologySheaf_exact₂ T b ht).mono_g ((h₁ _ (by omega)).eq_of_src _ _)
  have : Epi ((H b).map g) :=
    (homologySheaf_exact₃ T b (b + 1) ht rfl).epi_f ((h₁ _ (by omega)).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi ((H b).map g)
  have := hb b h
  obtain ⟨F, ⟨e⟩, ⟨d⟩⟩ := exists_iso_singleComplex Z b
  let u := asIso ((H b).map g) ≪≫ (ObjectProperty.isoMk _ d : (H b).obj Z ≅ F)
  exact ⟨e ≪≫ singleComplexIsoShift b F ≪≫ (shiftFunctor _ (-b)).mapIso
    (toComplex.mapIso u.symm)⟩

private lemma map_shift_at (Φ : WeilComplex K 2 G ⥤ WeilComplex K 2 G) [Φ.CommShift ℤ]
    {Z : WeilComplex K 2 G} {F : WeilSheaf K 2 G} {b : ℤ}
    (e : Z ≅ (toComplex.obj F)⟦-b⟧) (i j : ℤ) (he : -b + i = j) :
    Nonempty ((H i).obj (Φ.obj Z) ≅ (H j).obj (Φ.obj (toComplex.obj F))) :=
  ⟨(H i).mapIso (Φ.mapIso e ≪≫ (Φ.commShiftIso (-b)).app _) ≪≫
    homologySheafShiftIso _ (-b) i j he⟩

private lemma map_middle (Φ : WeilComplex K 2 G ⥤ WeilComplex K 2 G)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] {X Y Z : WeilComplex K 2 G}
    {f : X ⟶ Y} {g : Y ⟶ Z} {t : Z ⟶ X⟦(1 : ℤ)⟧}
    (h : Triangle.mk f g t ∈ distTriang _) (i : ℤ)
    (hx : IsZero ((H i).obj (Φ.obj X))) (hz : IsZero ((H i).obj (Φ.obj Z))) :
    IsZero ((H i).obj (Φ.obj Y)) := by
  let T := Φ.mapTriangle.obj (Triangle.mk f g t)
  have he := homologySheaf_exact₂ T i (Φ.map_distinguished _ h)
  exact he.isZero_X₂ (hx.eq_of_src _ _) (hz.eq_of_tgt _ _)

private lemma map_finite (Φ : WeilComplex K 2 G ⥤ WeilComplex K 2 G)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] {X Y Z : WeilComplex K 2 G}
    {f : X ⟶ Y} {g : Y ⟶ Z} {t : Z ⟶ X⟦(1 : ℤ)⟧}
    (h : Triangle.mk f g t ∈ distTriang _) (i : ℤ)
    (hx : Punctual ((H i).obj (Φ.obj X))) (hz : Punctual ((H i).obj (Φ.obj Z))) :
    Punctual ((H i).obj (Φ.obj Y)) := by
  let T := Φ.mapTriangle.obj (Triangle.mk f g t)
  have he := support_exact (homologySheaf_exact₂ T i (Φ.map_distinguished _ h))
  dsimp only [T, Functor.mapTriangle_obj] at he
  exact he hx hz

private lemma map_upper (Φ : WeilComplex K 2 G ⥤ WeilComplex K 2 G)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] (C : WeilComplex K 2 G) (b : ℤ)
    (h : C.IsCurvePerverseLE b)
    (hr : ∀ (F : WeilSheaf K 2 G) (i : ℤ), 2 < i →
      IsZero ((H i).obj (Φ.obj (toComplex.obj F))))
    (hp : ∀ (F : WeilSheaf K 2 G), F.support.Finite → ∀ i : ℤ, 0 < i →
      IsZero ((H i).obj (Φ.obj (toComplex.obj F))))
    (ht : ((H 2).obj (Φ.obj (toComplex.obj ((H (b - 1)).obj C)))).support.Finite) :
    (Φ.obj C).IsCurvePerverseLE (b + 1) := by
  have aux (X : WeilComplex K 2 G) (c : ℤ) (hx : X.obj.IsLE c) (r : ℤ) (hr' : c + 2 < r) :
      IsZero ((H r).obj (Φ.obj X)) := by
    obtain ⟨⟨a, ha⟩, -⟩ := X.property.1
    suffices ∀ (n : ℕ) (Y : WeilComplex K 2 G) (d : ℤ), Y.obj.IsGE a → Y.obj.IsLE d →
        d + 2 < r → d < a + n → IsZero ((H r).obj (Φ.obj Y)) from
      this (c - a + 1).toNat X c ha hx hr' (by omega)
    intro n
    induction n with
    | zero =>
      intro Y d h₁ h₂ _ hd
      have hz : IsZero Y := IsZero.of_full_of_faithful_of_isZero
        (WeilComplex.objectProperty K 2 G).ι _ (DerivedCategory.TStructure.t.isZero Y.obj d a
          (by omega))
      exact (H r).map_isZero (Φ.map_isZero hz)
    | succ n ih =>
      intro Y d h₁ h₂ hd hn
      obtain ⟨A, Z, f, g, t, hT, hA, hA', -, ⟨e⟩⟩ := cut Y d h₂
      obtain ⟨u⟩ := map_shift_at Φ e r (-d + r) rfl
      have hl := ih A (d - 1) (hA' a h₁) hA (by omega) (by omega)
      have hu := (hr ((H d).obj Y) (-d + r) (by omega)).of_iso u
      exact map_middle Φ hT r hl hu
  obtain ⟨A, Z, f, g, t, hT, hA, _, hA', ⟨e⟩⟩ :=
    cut C b ((isLE_iff_isZero_homologySheaf C b).mpr h.1)
  have hz (r : ℤ) (hr : b < r) : IsZero ((H r).obj (Φ.obj Z)) := by
    obtain ⟨u⟩ := map_shift_at Φ e r (-b + r) rfl
    exact (hp _ h.2 (-b + r) (by omega)).of_iso u
  constructor
  · intro i hi
    exact map_middle Φ hT i (aux A _ hA i (by omega)) (hz i (by omega))
  obtain ⟨B, W, f', g', t', hT', hB, _, _, ⟨w⟩⟩ := cut A _ hA
  obtain ⟨u⟩ := map_shift_at Φ w (b + 1) 2 (by omega)
  obtain ⟨v⟩ := hA' (b - 1) (by omega)
  have hw : ((H (b + 1)).obj (Φ.obj W)).support.Finite := by
    rw [support_congr (u ≪≫ (H 2).mapIso (Φ.mapIso (toComplex.mapIso v)))]
    exact ht
  have zero_fin {F : WeilSheaf K 2 G} (hF : IsZero F) : Punctual F := by
    unfold Punctual
    rw [support_eq_empty_of_isZero hF]
    exact Set.finite_empty
  exact map_finite Φ hT (b + 1)
    (map_finite Φ hT' (b + 1) (zero_fin (aux B _ hB (b + 1) (by omega))) hw)
    (zero_fin (hz (b + 1) (by omega)))

private lemma upper_comp {X : Scheme} [X.Over (pt K)]
    [LocallyOfFiniteType (X ↘ pt K)]
    (U : WeilComplex K 2 G ⥤ WeilComplex K 2 X)
    (T : WeilComplex K 2 X ⥤ WeilComplex K 2 X)
    (D : WeilComplex K 2 X ⥤ WeilComplex K 2 G)
    [U.CommShift ℤ] [U.IsTriangulated] [T.CommShift ℤ] [T.IsTriangulated]
    [D.CommShift ℤ] [D.IsTriangulated]
    (C : WeilComplex K 2 G) (b : ℤ) (h : C.IsCurvePerverseLE b)
    (hr : ∀ (F : WeilSheaf K 2 G) (i : ℤ), 2 < i →
      IsZero ((H i).obj (D.obj (T.obj (U.obj (toComplex.obj F))))))
    (hp : ∀ (F : WeilSheaf K 2 G), F.support.Finite → ∀ i : ℤ, 0 < i →
      IsZero ((H i).obj (D.obj (T.obj (U.obj (toComplex.obj F))))))
    (ht : ((H 2).obj (D.obj (T.obj (U.obj
      (toComplex.obj ((H (b - 1)).obj C)))))).support.Finite) :
    (D.obj (T.obj (U.obj C))).IsCurvePerverseLE (b + 1) :=
  map_upper (U ⋙ T ⋙ D) C b h hr hp ht

private lemma upper_pull {X : Scheme} [X.Over (pt K)] [LocallyOfFiniteType (X ↘ pt K)]
    (s p : X ⟶ G) [s.IsOver (pt K)] [p.IsOver (pt K)]
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (D : WeilSheaf K 2 X) (hd : D.IsLisse)
    (Φ : WeilComplex K 2 G → WeilComplex K 2 G)
    (e : Φ = fun B ↦ (derivedLowerShriek K 2 p).obj
      ((tensorLisse D hd).obj ((WeilComplex.upperStar s).obj B)))
    (C : WeilComplex K 2 G) (b : ℤ) (h : C.IsCurvePerverseLE b)
    (hr : ∀ (F : WeilSheaf K 2 G) (i : ℤ), 2 < i →
      IsZero ((H i).obj (Φ (toComplex.obj F))))
    (hp : ∀ (F : WeilSheaf K 2 G), F.support.Finite → ∀ i : ℤ, 0 < i →
      IsZero ((H i).obj (Φ (toComplex.obj F))))
    (ht : ((H 2).obj (Φ (toComplex.obj ((H (b - 1)).obj C)))).support.Finite) :
    (Φ C).IsCurvePerverseLE (b + 1) := by
  subst Φ
  exact upper_comp (WeilComplex.upperStar s) (tensorLisse D hd)
    (derivedLowerShriek K 2 p) C b h hr hp ht

private lemma upper_tensor {T X : Scheme} [T.Over (pt K)] [X.Over (pt K)]
    [LocallyOfFiniteType (T ↘ pt K)] (f : T ⟶ X) (s p : T ⟶ G)
    [f.IsOver (pt K)] [s.IsOver (pt K)] [p.IsOver (pt K)]
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (D : WeilSheaf K 2 X) (hd : D.IsLisse)
    (Φ : WeilComplex K 2 G → WeilComplex K 2 G)
    (e : Φ = fun B ↦ (derivedLowerShriek K 2 p).obj (tensorPullbacks f s D hd B))
    (C : WeilComplex K 2 G) (b : ℤ) (h : C.IsCurvePerverseLE b)
    (hr : ∀ (F : WeilSheaf K 2 G) (i : ℤ), 2 < i →
      IsZero ((H i).obj (Φ (toComplex.obj F))))
    (hp : ∀ (F : WeilSheaf K 2 G), F.support.Finite → ∀ i : ℤ, 0 < i →
      IsZero ((H i).obj (Φ (toComplex.obj F))))
    (ht : ((H 2).obj (Φ (toComplex.obj ((H (b - 1)).obj C)))).support.Finite) :
    (Φ C).IsCurvePerverseLE (b + 1) :=
  upper_pull s p _ (hd.upperStar f) Φ e C b h hr hp ht

end Devissage

/-! ## Induction on the raw word -/

section Products

private lemma point_support (k : Type) [Field k] [Fintype k] [Fact (ringChar k ≠ 2)] :
    ((H 0).obj (unitComplex k 2)).support.Finite := by
  let f := gmOne k
  have h : (Set.range f.base).Finite := Set.finite_range _
  refine (h.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset fun y hy ↦ ?_
  by_contra hn
  let F := adicConstant k 2 (pt k)
  obtain ⟨s, hs, hp⟩ := exists_charpolyRev_stalk_higherLowerShriek_zero f F y
  have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun x hx ↦ hn ⟨x.val, (hs x).mp hx⟩
  rw [he, Finset.prod_empty] at hp
  let M := ((higherLowerShriek k 2 f 0).obj F).stalk y
  have hM : 0 < Module.finrank E M.carrier := Module.finrank_pos_iff.mpr hy
  rw [← M.natDegree_localPolynomial] at hM
  change 0 < M.frobeniusEnd.charpolyRev.natDegree at hM
  exact hM.ne' ((congrArg Polynomial.natDegree hp).trans Polynomial.natDegree_one)

private lemma unit_upper (k : Type) [Field k] [Fintype k] [Fact (ringChar k ≠ 2)] :
    (unitComplex k 2).IsCurvePerverseLE 0 := by
  refine ⟨fun i hi ↦ ?_, point_support k⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by omega⟩
  exact isZero_higherLowerShriek_of_quasiFinite (gmOne k) n (by omega)
    (adicConstant k 2 (pt k))

private def Letter (A : Kernel K 2) : Prop :=
  IsOpenImmersion A.inc ∧ IsAffine A.X ∧ SmoothOfRelativeDimension 1 (A.X ↘ pt K) ∧
    A.sheaf.IsPunctuallyPureOfWeight ι (-1) ∧ BoundedMultiplier ι A

private lemma Letter.twist {A : Kernel K 2} (h : Letter ι A) :
    Letter ι (quadTwist A) :=
  ⟨h.1, h.2.1, h.2.2.1, KatzMC.isPunctuallyPureOfWeight_kummerTwist A.inc h.2.2.2.1,
    h.2.2.2.2.twist ι⟩

private lemma legendre_letter (hq : q % 4 = 1) : Letter ι (legendreKernel K 2 ι) :=
  ⟨parameter_open K, inferInstanceAs (IsAffine (LegendreSheaf.legendreBase K)),
    inferInstanceAs (SmoothOfRelativeDimension 1 (LegendreSheaf.legendreBase K ↘ pt K)),
    isPure_legendreKernel ι, legendre_multiplier ι hq⟩

private lemma phase_letter (hq : q % 4 = 1) (j : ℤ) : Letter ι (phaseKernel K ι j) := by
  have h : Letter ι (jacobiKernel K 2 ι) :=
    ⟨parameter_open K, inferInstanceAs (IsAffine (LegendreSheaf.legendreBase K)),
      inferInstanceAs (SmoothOfRelativeDimension 1 (LegendreSheaf.legendreBase K ↘ pt K)),
      isPure_jacobiKernel ι, jacobi_multiplier ι hq⟩
  unfold phaseKernel
  split
  · exact h.twist ι
  exact h

private lemma raw_induct (hq : q % 4 = 1)
    (P : WeilComplex K 2 G → ℤ → Prop) (hu : P (unitComplex K 2) 0)
    (step : ∀ (A : Kernel K 2), Letter ι A → ∀ (m n : ℕ) (j : ℤ),
      P (rawProduct K ι m n j) (m + n + j.natAbs : ℕ) →
      P (multConv A (rawProduct K ι m n j)) ((m + n + j.natAbs : ℕ) + 1 : ℤ))
    (m n : ℕ) (j : ℤ) : P (rawProduct K ι m n j) (m + n + j.natAbs : ℕ) := by
  induction m with
  | succ m ih =>
    rw [show m + 1 + n + j.natAbs = m + n + j.natAbs + 1 by omega, Nat.cast_add_one]
    exact step _ (legendre_letter ι hq) m n j ih
  | zero =>
    induction n with
    | succ n ih =>
      rw [show 0 + (n + 1) + j.natAbs = 0 + n + j.natAbs + 1 by omega, Nat.cast_add_one]
      exact step _ ((legendre_letter ι hq).twist ι) 0 n j ih
    | zero =>
      induction j using Int.induction_on with
      | zero => exact hu
      | succ i ih =>
        have e : phaseKernel K ι (↑i + 1) = phaseKernel K ι i := by
          simp only [phaseKernel, ite_eq_right (show ¬(i : ℤ) + 1 < 0 by omega),
            ite_eq_right (show ¬(i : ℤ) < 0 by omega)]
        have h := step _ (phase_letter ι hq i) 0 0 i ih
        simp only [rawProduct, phasePower, e, show ((i : ℤ) + 1).natAbs = i + 1 by omega,
          Int.natAbs_natCast,
          Nat.zero_add, Nat.cast_add_one, List.replicate_succ] at h ⊢
        exact h
      | pred i ih =>
        have h := step _ (phase_letter ι hq (-↑i - 1)) 0 0 (-↑i) ih
        have e : List.replicate i (phaseKernel K ι (-↑i - 1)) =
            List.replicate i (phaseKernel K ι (-↑i)) := by
          by_cases hi : i = 0
          · simp [hi]
          rw [phaseKernel, phaseKernel, ite_eq_left (by omega), ite_eq_left (by omega)]
        rw [show (-↑i - 1 : ℤ).natAbs = i + 1 by omega, rawProduct, phasePower,
          show (-↑i - 1 : ℤ).natAbs = i + 1 by omega, List.replicate_succ, e]
        simp only [rawProduct, phasePower, Int.natAbs_neg, Int.natAbs_natCast, Nat.zero_add] at h
        rw [Nat.zero_add, Nat.cast_add_one]
        exact h

/-- The top degree of every raw word has finite support and all higher degrees vanish. -/
theorem isCurvePerverseLE_rawProduct (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    (rawProduct K ι m n j).IsCurvePerverseLE (m + n + j.natAbs : ℕ) := by
  refine raw_induct ι hq (fun C d ↦ C.IsCurvePerverseLE d) (unit_upper K) ?_ m n j
  intro A ha a b k ih
  obtain ⟨_, _, _, hw, hm⟩ := ha
  exact upper_tensor (fst K A.X) (snd K A.X) (mulAlong K A.inc) A.sheaf A.lisse
    (multConv A) rfl _ _ ih (fun F i hi ↦ isZero_multConv_sheaf_outside A F i (.inr hi))
    (isZero_multConv_of_support_finite A)
    (finite_support_top_multConv ι A hw hm _ (rawProduct_integral_weights_unconditional ι a b k _))

end Products

/-! ## Trace functions over towers of finite fields -/

section Tower

variable {d r : ℕ}

local notation "M" d:max r:max => galoisExtension (galoisExtension K d) r

private lemma char_equiv {A B : Type} [Field A] [Field B] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃+* B) (a : A) :
    quadraticChar B (e a) = quadraticChar A a := by
  have h : IsSquare (e a) ↔ IsSquare a :=
    ⟨fun h ↦ by simpa using h.map e.symm, IsSquare.map e⟩
  simp only [quadraticChar_apply, quadraticCharFun, map_eq_zero_iff e e.injective, h]

private lemma signed_equiv {A B : Type} [Field A] [Field B] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃+* B) (a : A) :
    signed (e a) = signed a := by
  have h : LegendreIrred.cubic (e a) = LegendreIrred.cubic a := by
    symm
    refine Fintype.sum_equiv e.toEquiv _ _ fun t ↦ ?_
    change _ = quadraticChar B (e t * (e t - 1) * (e t - e a))
    rw [← e.map_one, ← map_sub, ← map_sub, ← map_mul, ← map_mul, char_equiv]
  rw [signed, signed, h, ← e.map_one, ← map_sub, char_equiv]

omit [Fact (ringChar K ≠ 2)] in
private lemma half_tower (hd : d ≠ 0) :
    (halfTwist (L d) 2 ι : E) = (halfTwist K 2 ι : E) ^ d := by
  apply ι.injective
  have hs : Real.sqrt ((q : ℝ) ^ d) = Real.sqrt q ^ d := by
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt q ^ d by positivity), ← pow_mul,
      mul_comm d, pow_mul, Real.sq_sqrt (by positivity)]
  rw [map_pow, map_halfTwist, map_halfTwist, ext_card hd, Nat.cast_pow,
    hs, Complex.ofReal_pow, inv_pow]

local notation "liftE" e:max => Units.mapEquiv (RingEquiv.toMulEquiv e)

omit [Fact (ringChar K ≠ 2)] in
omit [Fintype K] in
private lemma gm_point_tower [Finite K] (x : (L d)ˣ) (e : L(d * r) ≃+* M d r)
    (he : ∀ t : K, e (algebraMap K _ t) = algebraMap (L d) _ (algebraMap K (L d) t)) :
    finitePointOfFieldPoint (gmPoint K (d * r) ((liftE e).symm (liftUnit r x))) =
      finitePointOfFieldPoint (gmPoint K d x) := by
  let φ := e.symm.toRingHom.comp (algebraMap (L d) (M d r))
  let p := gmPoint K d x
  let a := Spec.map (CommRingCat.ofHom φ)
  have hφ : φ.comp (algebraMap K (L d)) = algebraMap K (L(d * r)) := by
    ext t
    exact e.symm_apply_eq.mpr (he t).symm
  let y : (π₀).fieldPoints (L(d * r)) :=
    ⟨a ≫ p.val, by
      rw [Category.assoc, p.property]
      unfold a
      rw [← Spec.map_comp]
      exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) hφ⟩
  have hy : gmPointsEquiv K _ y = (liftE e).symm (liftUnit r x) := by
    apply Units.ext
    change _ = φ x.val
    have hp : (gmPointsEquiv K (L d) p).val = x.val :=
      congrArg Units.val ((gmPointsEquiv K (L d)).apply_symm_apply x)
    rw [← hp, gmPointsEquiv_val, gmPointsEquiv_val]
    change (Scheme.ΓSpecIso _).hom.hom ((a ≫ p.val).appTop _) = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    unfold a
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
    rfl
  rw [← hy, gmPoint, Equiv.symm_apply_apply]
  exact Subtype.ext (congrArg p.val.base (Subsingleton.elim (a.base _) _))

variable [Fact (ringChar (galoisExtension K d) ≠ 2)]

private lemma power_transfer (hd : d ≠ 0) (hr : r ≠ 0) (e : L(d * r) ≃+* M d r)
    (A : Kernel K 2) (A' : Kernel (L d) 2)
    (B : WeilComplex K 2 G) (B' : WeilComplex (L d) 2 (gmScheme (L d)))
    (ha : ∀ x, extFn A.extend (d * r) x = extFn A'.extend r ((liftE e) x))
    (hb : ∀ x, extFn B (d * r) x = extFn B' r ((liftE e) x))
    (m : ℕ) (x : (L(d * r))ˣ) :
    extFn (iteratedMultConv (List.replicate m A) B) (d * r) x =
      extFn (iteratedMultConv (List.replicate m A') B') r ((liftE e) x) := by
  induction m generalizing x with
  | zero => exact hb x
  | succ m ih =>
    rw [List.replicate_succ, List.replicate_succ]
    simp only [iteratedMultConv, List.foldr_cons, extFn,
      traceFunction_multConv _ _ (mul_ne_zero hd hr), traceFunction_multConv _ _ hr]
    refine Fintype.sum_equiv (liftE e).toEquiv _ _ fun y ↦ ?_
    simp only [extFn, iteratedMultConv] at ha ih
    rw [ha, ih, map_mul, map_inv]
    rfl

private lemma tower_raw (hd : d ≠ 0) (hr : r ≠ 0) (hr' : Even r)
    (e : L(d * r) ≃+* M d r) (m n : ℕ) (j : ℤ) (x : (L(d * r))ˣ) :
    extFn (rawProduct K ι m n j) (d * r) x =
      extFn (rawProduct (L d) ι m n j) r ((liftE e) x) := by
  have hn := mul_ne_zero hd hr
  have ht (A : Kernel K 2) (A' : Kernel (L d) 2)
      (ha : ∀ z, extFn A.extend (d * r) z = extFn A'.extend r ((liftE e) z)) (z) :
      extFn (quadTwist A).extend (d * r) z = extFn (quadTwist A').extend r ((liftE e) z) := by
    rw [trace_extension_twist _ hn, trace_extension_twist _ hr, ha]
    exact congrArg (fun c : ℤ ↦ (c : E) * extFn A'.extend r ((liftE e) z))
      (char_equiv e z.val).symm
  have hA (z) : extFn (legendreKernel K 2 ι).extend (d * r) z =
      extFn (legendreKernel (L d) 2 ι).extend r ((liftE e) z) := by
    rw [extFn, extFn, trace_signed_extension ι hn, trace_signed_extension ι hr,
      hr'.neg_pow, (hr'.mul_left d).neg_pow, half_tower ι hd, pow_mul,
      ← pow_mul _ 2 d, mul_comm 2 d, pow_mul _ d 2]
    exact congrArg (_ * ·) (signed_equiv e z.val).symm
  have hB (z) : extFn (jacobiKernel K 2 ι).extend (d * r) z =
      extFn (jacobiKernel (L d) 2 ι).extend r ((liftE e) z) := by
    rw [extFn, extFn, traceFunction_jacobiKernel K ι hn,
      traceFunction_jacobiKernel (L d) ι hr, half_tower ι hd, pow_mul]
    have h := char_equiv e (1 - z.val)
    rw [map_sub, map_one] at h
    exact congrArg (fun c : ℤ ↦ ((halfTwist K 2 ι : E) ^ d) ^ r * (c : E)) h.symm
  have hP (z) : extFn (phaseKernel K ι j).extend (d * r) z =
      extFn (phaseKernel (L d) ι j).extend r ((liftE e) z) := by
    unfold phaseKernel
    split
    · exact ht _ _ hB z
    exact hB z
  unfold rawProduct phasePower
  refine power_transfer hd hr e _ _ _ _ hA
    (power_transfer hd hr e _ _ _ _ (ht _ _ hA)
      (power_transfer hd hr e _ _ _ _ hP ?_ _) _) _ x
  intro z
  rw [extFn, extFn, traceFunction_unitComplex K hn, traceFunction_unitComplex (L d) hr]
  simp only [map_eq_one_iff _ (liftE e).injective]

end Tower

/-! ## Generic rank from a closed point -/

section GenericRank

local notation "b₀" m:max n:max j:max => ((m + n + Int.natAbs j : ℕ) : ℤ)
local notation "one₀" => finitePointOfFieldPoint (gmBasePoint K 1)

-- Both sequences are finite sums of powers of nonzero eigenvalues. Agreement on
-- positive even powers determines the value at zero, including the multiplicity.
private lemma rank_closed_aux (m n : ℕ) (j : ℤ) (y : (G).finitePoints) (hy : y ≠ one₀)
    (a : ℤ) (hz : ∀ i : ℤ, i ≠ a →
      Subsingleton ((((H i).obj (rawProduct K ι m n j)).stalk y).carrier)) :
    (a.negOnePow : ℤ) *
        (Module.finrank E (((H a).obj (rawProduct K ι m n j)).stalk y).carrier : ℤ) =
      (-1 : ℤ) ^ (m + n + j.natAbs + 1) * 2 ^ (m + n) * (m + n + j.natAbs : ℤ) := by
  let d := (π₀).degreeOver y.val
  have hd : d ≠ 0 := (π₀).degreeOver_ne_zero y.property
  obtain ⟨z, hz'⟩ := (π₀).exists_fieldPoints_base_eq_of_degreeOver_dvd hd y.property dvd_rfl
  let x := gmPointsEquiv K (L d) z
  have hx : finitePointOfFieldPoint (gmPoint K d x) = y := by
    rw [show gmPoint K d x = z from (gmPointsEquiv K _).symm_apply_apply _]
    exact Subtype.ext hz'
  have hx' : x ≠ 1 := by
    intro he
    apply hy
    rw [← hx, he, ← finitePoint_lift (1 : Kˣ) d]
    simp [liftUnit]
  have : Fact (ringChar (L d) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  let F := ((H a).obj (rawProduct K ι m n j)).stalk y
  have hs := ((Series.trace F (R := ⊤) (fun _ _ ↦ trivial)).scale
    ((a.negOnePow : ℤ) : E)).dilate 2
  obtain ⟨ht, h₀⟩ := series_at (rawProduct (L d) ι m n j) x
  have h := hs.eq_zero (ht.dilate 2) <| by
    intro i hi
    let r := 2 * i
    have hr : r ≠ 0 := mul_ne_zero (by decide) hi
    obtain ⟨e, he⟩ := extension_equiv (k := K) hd r hr
    let v := (Units.mapEquiv e.toMulEquiv).symm (liftUnit r x)
    have hv := gm_point_tower x e he
    rw [hx] at hv
    have hp := tower_raw ι hd hr (even_two_mul i) e m n j v
    rw [show Units.mapEquiv e.toMulEquiv v = liftUnit r x from
      (Units.mapEquiv e.toMulEquiv).apply_symm_apply _] at hp
    rw [← hp, extFn, WeilComplex.traceFunction, finsum_eq_single _ a]
    · rw [WeilSheaf.traceFunction_eq_trace, hv,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd), zsmul_eq_mul]
    intro t hne
    have := hz t hne
    rw [WeilSheaf.traceFunction_eq_trace, hv, Subsingleton.elim (_ ^ _) (0 : Module.End E
      (((H t).obj (rawProduct K ι m n j)).stalk y).carrier), map_zero, smul_zero]
  rw [mul_zero, h₀, stalkEulerAt_rawProduct_of_ne_one ι m n j hx', pow_zero,
    LinearMap.trace_one] at h
  exact_mod_cast h

private lemma rank_closed (m n : ℕ) (j : ℤ) (y : (G).finitePoints) (hy : y ≠ one₀)
    (hz : ∀ i : ℤ, i ≠ b₀ m n j - 1 →
      Subsingleton ((((H i).obj (rawProduct K ι m n j)).stalk y).carrier)) :
    Module.finrank E (((H (b₀ m n j - 1)).obj
      (rawProduct K ι m n j)).stalk y).carrier = 2 ^ (m + n) * (m + n + j.natAbs) := by
  have h := rank_closed_aux ι m n j y hy _ hz
  have hs : (b₀ m n j - 1).negOnePow = ((m + n + j.natAbs + 1 : ℕ) : ℤ).negOnePow := by
    rw [Nat.cast_add_one, Int.negOnePow_succ]
    have t := Int.negOnePow_succ (b₀ m n j - 1)
    rw [sub_add_cancel] at t
    rw [t, neg_neg]
  rw [hs, Int.coe_negOnePow_natCast, mul_assoc] at h
  exact_mod_cast mul_left_cancel₀ (by simp : (-1 : ℤ) ^ (m + n + j.natAbs + 1) ≠ 0) h

attribute [local instance] gm_dense torus_smooth

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma away [Finite K] (U : (G).Opens) (hd : Dense (U : Set G))
    (S : Set (G).finitePoints) (hs : S.Finite) :
    ∃ a : U.toScheme.finitePoints, U.ι.mapFinitePoints a ∉ S := by
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  let s := U.ι ≫ (gmOpen K).ι
  obtain ⟨V, hV, hn⟩ := affineLine.exists_opens_dense_compl_finite _
    (hs.image (gmOpen K).ι.mapFinitePoints)
  let W := s ⁻¹ᵁ V
  obtain ⟨_, hv, x, rfl⟩ := s.denseRange.inter_open_nonempty _ V.isOpen hV.nonempty
  have : Nonempty W.toScheme := ⟨⟨x, hv⟩⟩
  obtain ⟨z, hz⟩ := (W.ι ≫ U.ι ≫ π₀).exists_mem_finitePoints
  refine ⟨W.ι.mapFinitePoints ⟨z, hz⟩, fun h ↦ hn _ (Set.mem_image_of_mem _ h) ?_⟩
  change s.base (W.ι.base z) ∈ (V : Set (affineLine K))
  exact z.property

/-- The lower perverse bound suffices. A closed point in any dense lisse open
outside the top support computes the generic rank, even over a small field. -/
theorem rawNegativeRank_le_of_lower (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (h : (rawProduct K ι m n j).IsCurvePerverseGE (b₀ m n j)) :
    rawNegativeRank K ι m n j ≤ 2 ^ (m + n) := by
  have ht := isCurvePerverseLE_rawProduct ι hq m n j
  have hz (i : ℤ) (hi : i ≠ b₀ m n j - 1) (hi' : i ≠ b₀ m n j) :
      IsZero ((H i).obj (rawProduct K ι m n j)) := by
    rcases lt_or_gt_of_ne hi with hl | hl
    · exact h.1 i hl
    exact ht.1 i (by omega)
  refine rawNegativeRank_le_of_two_degrees ι m n j
    (fun i hi hi' ↦ subsingleton_stalk_of_isZero (hz i hi hi') _) ?_
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  obtain ⟨U, hd, hl⟩ := exists_dense_isLisse_upperStar
    ((H (b₀ m n j - 1)).obj (rawProduct K ι m n j))
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  obtain ⟨a, ha⟩ := away U hd _ (ht.2.insert one₀)
  rw [Set.mem_insert_iff, not_or] at ha
  refine (rank_at_open U.ι _ h.2 hl a one₀).trans_eq (rank_closed ι m n j _ ha.1 ?_)
  intro i hi
  by_cases hi' : i = b₀ m n j
  · subst i
    exact not_nontrivial_iff_subsingleton.mp ha.2
  exact subsingleton_stalk_of_isZero (hz i hi hi') _

end GenericRank

/-! ## Compactly supported cohomology of a convolution -/

section Compact

omit [Fintype K]
variable [Finite K]

local notation "π!" => derivedLowerShriek K 2 π₀

private lemma zero_point (F : WeilSheaf K 2 (pt K))
    (h : Subsingleton F.globalSections.carrier) : IsZero F := by
  by_contra hn
  obtain ⟨y, hy⟩ := F.exists_nontrivial_stalk_of_not_isZero hn
  let p := pt K ↘ pt K
  have hd : p.degreeOver y.val = 1 :=
    Scheme.Hom.degreeOver_eq_one_of_comp_eq_id _ (𝟙 _) (Category.id_comp _) _
  let s := p.geometricFiberPointOfFinitePoint y
  have hs : s ≫ (p.geometricGaloisFrobenius ^ 1).asIso.hom =
      (specGeometricFrobenius K ^ 1).asIso.hom ≫ s :=
    hd ▸ Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow p y
  have : IsIso s := by
    have hfst : IsIso (pullback.snd p (Scheme.specAlgebraicClosure K).hom) := by
      change IsIso (pullback.snd (𝟙 _) _)
      infer_instance
    have ht : s ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
    have hsnd : IsIso (s ≫ pullback.snd p (Scheme.specAlgebraicClosure K).hom) := by
      rw [ht]
      exact IsIso.id _
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ s _ hfst hsnd
  obtain ⟨a⟩ := F.nonempty_equiv_stalkAt_of_eq s hd
    (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow p y) hs
  obtain ⟨b⟩ := F.nonempty_equiv_globalSections_stalkAt s hs
  exact not_nontrivial_iff_subsingleton.mpr
    (a.toLinearEquiv.trans b.toLinearEquiv.symm).toEquiv.subsingleton hy

private lemma compact_letter {X : Scheme} [X.Over (pt K)] [IsAffine X]
    [LocallyOfFiniteType (X ↘ pt K)] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
    (D : WeilSheaf K 2 X) (hd : D.IsLisse) (F : WeilSheaf K 2 (pt K)) :
    ((derivedLowerShriek K 2 (X ↘ pt K)).obj ((tensorLisse D hd).obj
      ((WeilComplex.upperStar (X ↘ pt K)).obj (toComplex.obj F)))).obj.IsGE 1 := by
  let p := X ↘ pt K
  let B := (WeilSheaf.upperStar p).obj F
  let e := (derivedLowerShriek K 2 p).mapIso
    ((tensorLisse D hd).mapIso ((toComplexCompUpperStarIso p).app F) ≪≫
      tensorLisseObjToComplexIso D hd B)
  refine (isGE_iff_isZero_homologySheaf _ 1).mpr fun i hi ↦
    IsZero.of_iso ?_ ((H i).mapIso e)
  by_cases h : i = 0
  · subst i
    have hB : B.IsLisse := (isLisse_of_isFinite_of_isReduced F).upperStar p
    exact zero_point _ (subsingleton_compactlySupportedCohomology_zero_of_isAffine _
      (hd.tensorObj hB))
  exact isZero_homologySheaf_derivedLowerShriek_of_neg _ (by omega)

private lemma compact_step {X : Scheme} [X.Over (pt K)] [IsAffine X]
    [LocallyOfFiniteType (X ↘ pt K)] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
    (D : WeilSheaf K 2 X) (hd : D.IsLisse) {C : WeilComplex K 2 (pt K)} {a : ℤ}
    (h : C.obj.IsGE a) :
    ((derivedLowerShriek K 2 (X ↘ pt K)).obj ((tensorLisse D hd).obj
      ((WeilComplex.upperStar (X ↘ pt K)).obj C))).obj.IsGE (a + 1) := by
  let Φ := WeilComplex.upperStar (X ↘ pt K) ⋙ tensorLisse D hd ⋙
    derivedLowerShriek K 2 (X ↘ pt K)
  exact isGE_map_of_isGE Φ 1 (compact_letter D hd) h

-- Integrate over the second factor first, using base change and the projection formula.
private lemma compact_tensor {T X : Scheme} [T.Over (pt K)] [X.Over (pt K)]
    [LocallyOfFiniteType (T ↘ pt K)] [QuasiCompact (T ↘ pt K)] [IsSeparated (T ↘ pt K)]
    [IsAffine X] [LocallyOfFiniteType (X ↘ pt K)] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
    (f : T ⟶ X) (s m : T ⟶ G) [f.IsOver (pt K)] [s.IsOver (pt K)] [m.IsOver (pt K)]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m]
    (hp : IsPullback s f π₀ (X ↘ pt K)) (D : WeilSheaf K 2 X) (hd : D.IsLisse)
    (C : WeilComplex K 2 G) {a : ℤ} (h : ((π!).obj C).obj.IsGE a) :
    ((π!).obj ((derivedLowerShriek K 2 m).obj (tensorPullbacks f s D hd C))).obj.IsGE
      (a + 1) := by
  let p := X ↘ pt K
  obtain ⟨u⟩ := nonempty_upperStarDerivedLowerShriekIso_of_isPullback hp C
  obtain ⟨v⟩ := nonempty_tensorLisseDerivedLowerShriekIso f D hd ((WeilComplex.upperStar s).obj C)
  obtain ⟨w⟩ := nonempty_derivedLowerShriekCompIso (k₀ := K) (l := 2) f p (T ↘ pt K)
    (comp_over _ _)
  obtain ⟨z⟩ := nonempty_derivedLowerShriekCompIso (k₀ := K) (l := 2) m π₀ (T ↘ pt K)
    (comp_over _ _)
  have hh := compact_step D hd h
  let e := (derivedLowerShriek K 2 p).mapIso ((tensorLisse D hd).mapIso u ≪≫ v) ≪≫
    (w.app (tensorPullbacks f s D hd C)).symm ≪≫ z.app (tensorPullbacks f s D hd C)
  refine (isGE_iff_isZero_homologySheaf _ (a + 1)).mpr fun i hi ↦ ?_
  exact ((isGE_iff_isZero_homologySheaf _ _).mp hh i hi).of_iso ((H i).mapIso e.symm)

private lemma compact_mult (A : Kernel K 2) [IsAffine A.X]
    [SmoothOfRelativeDimension 1 (A.X ↘ pt K)] (C : WeilComplex K 2 G)
    {a : ℤ} (h : ((π!).obj C).obj.IsGE a) :
    ((π!).obj (multConv A C)).obj.IsGE (a + 1) := by
  rw [multConv, boxTensor]
  exact compact_tensor (fst K A.X) (snd K A.X) (mulAlong K A.inc)
    (IsPullback.of_hasPullback _ _).flip A.sheaf A.lisse C h

end Compact

/-! ## Detection of punctual subobjects by compact support -/

section Detection

omit [Fintype K]
variable [Finite K]

local notation "π!" => derivedLowerShriek K 2 π₀

-- A nonzero stalk gives a factor of positive degree in the local polynomial at the point.
private lemma finite_detect {Z : Scheme} [Z.Over (pt K)] [IsFinite (Z ↘ pt K)]
    (F : WeilSheaf K 2 Z) (h : IsZero ((higherLowerShriek K 2 (Z ↘ pt K) 0).obj F)) :
    IsZero F := by
  by_contra hn
  obtain ⟨x, hx⟩ := F.exists_nontrivial_stalk_of_not_isZero hn
  let y : (pt K).finitePoints := ⟨_, Scheme.Hom.mem_finitePoints_of_comp_eq_id
    (pt K ↘ pt K) (𝟙 _) (Category.id_comp _) ((Z ↘ pt K).base x.val)⟩
  obtain ⟨s, hs, hp⟩ := exists_charpolyRev_stalk_higherLowerShriek_zero (Z ↘ pt K) F y
  have hd : (pt K ↘ pt K).degreeOver y.val = 1 :=
    Scheme.Hom.degreeOver_eq_one_of_comp_eq_id _ (𝟙 _) (Category.id_comp _) _
  let M := ((higherLowerShriek K 2 (Z ↘ pt K) 0).obj F).stalk y
  have : Subsingleton M.carrier := subsingleton_stalk_of_isZero h _
  have hM : M.frobeniusEnd.charpolyRev = 1 := by
    change M.localPolynomial = 1
    rw [Polynomial.eq_C_of_natDegree_eq_zero (M.natDegree_localPolynomial.trans
      Module.finrank_zero_of_subsingleton), M.coeff_zero_localPolynomial, map_one]
  rw [hM] at hp
  simp only [hd, Nat.div_one] at hp
  have h₁ := Finset.dvd_prod_of_mem (fun z : Z.finitePoints ↦
    Polynomial.expand E ((Z ↘ pt K).degreeOver z.val) (F.stalk z).frobeniusEnd.charpolyRev)
    ((hs x).mpr rfl)
  rw [← hp] at h₁
  have h₂ := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h₁)
  rw [Polynomial.natDegree_expand, mul_eq_zero] at h₂
  have h₃ := h₂.resolve_right ((Z ↘ pt K).degreeOver_ne_zero x.property)
  have hpos : 0 < Module.finrank E (F.stalk x).carrier := Module.finrank_pos_iff.mpr hx
  exact hpos.ne' ((F.stalk x).natDegree_localPolynomial.symm.trans h₃)

private lemma punctual_detect (F : WeilSheaf K 2 G) (hf : F.support.Finite)
    (h : IsZero ((H 0).obj ((π!).obj (toComplex.obj F)))) : IsZero F := by
  obtain ⟨Z, _, i, _, _, _, ⟨e⟩⟩ := punctual_presentation F hf
  let B := (WeilSheaf.upperStar i).obj F
  obtain ⟨c⟩ := nonempty_derivedLowerShriekCompIso (k₀ := K) (l := 2) i π₀ (Z ↘ pt K)
    (comp_over _ _)
  have hz := finite_detect B (h.of_iso ((H 0).mapIso
    (c.app (toComplex.obj B) ≪≫ (π!).mapIso e.symm)))
  have hm := ((derivedLowerShriek K 2 i).map_isZero (toComplex.map_isZero hz)).of_iso e
  exact IsZero.of_full_of_faithful_of_isZero toComplex F hm

private lemma clean_of_compact (F : WeilSheaf K 2 G)
    (h : IsZero ((H 0).obj ((π!).obj (toComplex.obj F))))
    (D : WeilSheaf K 2 G) (f : D ⟶ F) [Mono f] (hd : D.support.Finite) : IsZero D := by
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f)
    inferInstance inferInstance
  have he := homologySheaf_exact₁ _ (-1) 0
    ((π!).map_distinguished _ (singleTriangle_distinguished hs)) (by decide)
  have hz := isZero_homologySheaf_derivedLowerShriek_of_neg (f := π₀)
    (cokernel f) (show (-1 : ℤ) < 0 by decide)
  exact punctual_detect D hd (he.isZero_X₂ (hz.eq_of_src _ _) (h.eq_of_tgt _ _))

end Detection

/-! ## The bottom cohomology sheaf of a bounded complex -/

section Lower

omit [Fintype K]
variable [Finite K]

local notation "π!" => derivedLowerShriek K 2 π₀

private lemma bottom_cut (C : WeilComplex K 2 G) (b : ℤ) (h : C.obj.IsGE (b - 1)) :
    ∃ (X Z : WeilComplex K 2 G) (f : X ⟶ C) (g : C ⟶ Z) (t : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g t ∈ distTriang _ ∧ Z.obj.IsGE b ∧
        Nonempty (X ≅ (toComplex.obj ((H (b - 1)).obj C))⟦-(b - 1)⟧) := by
  have := abelian_balanced (A := WeilSheaf K 2 G)
  obtain ⟨X, Z, f, g, t, ht, hx, hz, ha, -⟩ := exists_distTriang_truncLT C b
  let T := Triangle.mk f g t
  have h₁ := (isGE_iff_isZero_homologySheaf Z b).mp hz
  have : Mono ((H (b - 1)).map f) :=
    (homologySheaf_exact₁ T (b - 2) (b - 1) ht (by omega)).mono_g
      ((h₁ _ (by omega)).eq_of_src _ _)
  have : Epi ((H (b - 1)).map f) :=
    (homologySheaf_exact₂ T (b - 1) ht).epi_f ((h₁ _ (by omega)).eq_of_tgt _ _)
  have hIso := isIso_of_mono_of_epi ((H (b - 1)).map f)
  have := ha _ h
  obtain ⟨F, ⟨e⟩, ⟨d⟩⟩ := exists_iso_singleComplex X (b - 1)
  let u := (ObjectProperty.isoMk _ d : (H (b - 1)).obj X ≅ F).symm ≪≫
    @asIso _ _ _ _ ((H (b - 1)).map f) hIso
  exact ⟨X, Z, f, g, t, ht, hz, ⟨e ≪≫ singleComplexIsoShift _ F ≪≫
    (shiftFunctor _ _).mapIso (toComplex.mapIso u)⟩⟩

private lemma bottom_iso {Y : Scheme} [Y.Over (pt K)] [LocallyOfFiniteType (Y ↘ pt K)]
    (Φ : WeilComplex K 2 G ⥤ WeilComplex K 2 Y)
    [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hΦ : ∀ (X : WeilComplex K 2 G) (a : ℤ), X.obj.IsGE a → (Φ.obj X).obj.IsGE a)
    (C : WeilComplex K 2 G) (b : ℤ) (h : C.obj.IsGE (b - 1)) :
    Nonempty ((H (b - 1)).obj (Φ.obj C) ≅
      (H 0).obj (Φ.obj (toComplex.obj ((H (b - 1)).obj C)))) := by
  have := abelian_balanced (A := WeilSheaf K 2 Y)
  obtain ⟨X, Z, f, g, t, ht, hz, ⟨e⟩⟩ := bottom_cut C b h
  let T := Φ.mapTriangle.obj (Triangle.mk f g t)
  have hT := Φ.map_distinguished _ ht
  have h₁ := (isGE_iff_isZero_homologySheaf _ b).mp (hΦ Z b hz)
  have : Mono ((H (b - 1)).map (Φ.map f)) :=
    (homologySheaf_exact₁ T (b - 2) (b - 1) hT (by omega)).mono_g
      ((h₁ _ (by omega)).eq_of_src _ _)
  have : Epi ((H (b - 1)).map (Φ.map f)) :=
    (homologySheaf_exact₂ T (b - 1) hT).epi_f ((h₁ _ (by omega)).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi ((H (b - 1)).map (Φ.map f))
  exact ⟨(asIso ((H (b - 1)).map (Φ.map f))).symm ≪≫
    (H (b - 1)).mapIso (Φ.mapIso e ≪≫ (Φ.commShiftIso (-(b - 1))).app _) ≪≫
    homologySheafShiftIso _ _ _ 0 (by omega)⟩

private lemma clean_bottom (C : WeilComplex K 2 G) (b : ℤ) (h : C.obj.IsGE (b - 1))
    (hc : ((π!).obj C).obj.IsGE b) :
    IsZero ((H 0).obj ((π!).obj (toComplex.obj ((H (b - 1)).obj C)))) := by
  obtain ⟨e⟩ := bottom_iso (π!) (fun _ _ hh ↦ isGE_derivedLowerShriek_obj π₀ hh) C b h
  exact ((isGE_iff_isZero_homologySheaf _ b).mp hc _ (by omega)).of_iso e.symm

end Lower

/-! ## Étale pullback and tensor product with a lisse sheaf -/

section Etale

omit [Fintype K]
variable [Finite K]

private lemma no_map {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] {L₁ : C ⥤ D} {R : D ⥤ C} (h : L₁ ⊣ R)
    {A : C} (ha : IsZero (L₁.obj A)) {B : D} (i : A ⟶ R.obj B) [Mono i] :
    IsZero A := by
  refine IsZero.of_mono_eq_zero i ((h.homEquiv A B).symm.injective ?_)
  exact ha.eq_of_src _ _

-- Étale base change and the projection formula put the target inside a direct image
-- from the open on which the source vanishes. Adjunction then kills the map.
open ProEtale in
private lemma no_map_adic {Y X V U : Scheme} {s : Y ⟶ X} {j : U ⟶ X} {t : V ⟶ U} {v : V ⟶ Y}
    [WeaklyEtale s] [WeaklyEtale t] (h : IsPullback v t s j)
    (D A B : AdicSheaf 2 Y) (M : AdicSheaf 2 U)
    (i : A ⟶ (AdicSheaf.ihom D).obj B) (_ : Mono i)
    (f : B ⟶ (s)^*ᵃ[2].obj ((j)_*ᵃ[2].obj M)) (_ : Mono f)
    (ha : IsZero ((v)^*ᵃ[2].obj A)) : IsZero A := by
  have := isIso_adicBaseChangeMap_of_isPullback 2 h
  let e := asIso ((adicBaseChangeMap 2 h.toCommSq).app M)
  let u := (adicLowerStarCompIhomUpperStarIso 2 v D).app ((t)^*ᵃ[2].obj M)
  have : (AdicSheaf.ihom D).IsRightAdjoint := (Mod.ihomAdjunction D).isRightAdjoint
  have hf := (AdicSheaf.ihom D).map_mono f
  let w := (AdicSheaf.ihom D).mapIso e ≪≫ u
  exact no_map (adicUpperStarLowerStarAdjunction 2 v) ha
    (i ≫ (AdicSheaf.ihom D).map f ≫ w.hom)

private lemma no_map_tensor {Y U V : Scheme}
    [Y.Over (pt K)] [U.Over (pt K)] [V.Over (pt K)]
    [LocallyOfFiniteType (Y ↘ pt K)] [LocallyOfFiniteType (U ↘ pt K)]
    [LocallyOfFiniteType (V ↘ pt K)]
    {s : Y ⟶ G} {j : U ⟶ G} {t : V ⟶ U} {v : V ⟶ Y}
    [s.IsOver (pt K)] [j.IsOver (pt K)] [t.IsOver (pt K)] [v.IsOver (pt K)]
    [Etale s] [Etale t] [IsOpenImmersion j] [QuasiCompact j]
    (h : IsPullback v t s j) (D : WeilSheaf K 2 Y) (hd : D.IsLisse)
    (F : WeilSheaf K 2 G) (M : WeilSheaf K 2 U) (f : F ⟶ (lowerStar j).obj M) [Mono f]
    (A : WeilSheaf K 2 Y) (i : A ⟶ D.tensorObj ((WeilSheaf.upperStar s).obj F) hd)
    [Mono i] (ha : IsZero ((WeilSheaf.upperStar v).obj A)) : IsZero A := by
  have hsq := Scheme.Hom.isPullback_geometricFiberMap_of_isPullback h
    (comp_over v (pt K)) (comp_over t (pt K)) (comp_over s (pt K)) (comp_over j (pt K))
  have : Etale (Scheme.Hom.geometricFiberMap s (comp_over s (pt K))) :=
    MorphismProperty.of_isPullback (Scheme.Hom.isPullback_geometricFiberMap _ _).flip
      inferInstance
  have : Etale (Scheme.Hom.geometricFiberMap t (comp_over t (pt K))) :=
    MorphismProperty.of_isPullback (Scheme.Hom.isPullback_geometricFiberMap _ _).flip
      inferInstance
  have hi : Mono i.hom.hom.f := (WeilSheaf.carrierFunctor K 2 Y).map_mono i
  have hf : Mono ((WeilSheaf.upperStar s).map f).hom.hom.f :=
    (WeilSheaf.carrierFunctor K 2 Y).map_mono ((WeilSheaf.upperStar s).map f)
  rw [isZero_iff_isZero_carrier] at ha ⊢
  exact no_map_adic hsq (D.dual hd).obj.carrier A.obj.carrier
    ((WeilSheaf.upperStar s).obj F).obj.carrier M.obj.carrier
    i.hom.hom.f hi ((WeilSheaf.upperStar s).map f).hom.hom.f hf ha

private def Clean {Y : Scheme} [Y.Over (pt K)] (F : WeilSheaf K 2 Y) : Prop :=
  ∀ (A : WeilSheaf K 2 Y) (i : A ⟶ F), Mono i → A.support.Finite → IsZero A

-- Remove the image of the finite support of a proposed subobject. The unit into the
-- direct image from the complement is monic because its kernel has finite support.
private lemma clean_unit (F : WeilSheaf K 2 G) (hf : Clean F) (U : (G).Opens)
    (hs : ((U : Set G)ᶜ).Finite) [QuasiCompact U.ι] :
    ∃ f : F ⟶ (lowerStar U.ι).obj ((WeilSheaf.upperStar U.ι).obj F), Mono f := by
  let adj := upperStarLowerStarAdjunction (k₀ := K) (l := 2) U.ι
  let f := adj.unit.app F
  have : Mono ((WeilSheaf.upperStar U.ι).map f) := mono_unit_map adj F
  have h₁ := (isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (WeilSheaf.upperStar U.ι) f)
  have h₂ : (kernel f).support.Finite := by
    refine (hs.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset fun x hx ↦ ?_
    by_contra hn
    let y : U.toScheme := ⟨x.val, not_not.mp hn⟩
    have hy : U.ι.base y = x.val := rfl
    have hy' : y ∈ U.toScheme.finitePoints :=
      Scheme.Hom.mem_finitePoints_of_isOpenImmersion U.ι (hy ▸ x.property)
    have hmem := (mem_support_upperStar_iff U.ι (kernel f) ⟨y, hy'⟩).mpr hx
    rw [support_eq_empty_of_isZero h₁] at hmem
    exact hmem
  exact ⟨f, Preadditive.mono_of_isZero_kernel _ (hf _ (kernel.ι f) inferInstance h₂)⟩

private lemma clean_on_open {Y : Scheme} [Y.Over (pt K)] [LocallyOfFiniteType (Y ↘ pt K)]
    (s : Y ⟶ G) [s.IsOver (pt K)] [Etale s] (D : WeilSheaf K 2 Y) (hd : D.IsLisse)
    (F : WeilSheaf K 2 G) (hf : Clean F) (U : (G).Opens) (hs : ((U : Set G)ᶜ).Finite)
    (A : WeilSheaf K 2 Y) (i : A ⟶ D.tensorObj ((WeilSheaf.upperStar s).obj F) hd)
    [Mono i] (ha : IsZero ((WeilSheaf.upperStar (s ⁻¹ᵁ U).ι).obj A)) : IsZero A := by
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  obtain ⟨f, hm⟩ := clean_unit F hf U hs
  have : (s ∣_ U).IsOver (pt K) := ⟨by
    rw [← comp_over U.ι, morphismRestrict_ι_assoc, comp_over s, comp_over (s ⁻¹ᵁ U).ι]⟩
  exact no_map_tensor (isPullback_morphismRestrict s U).flip D hd F
    ((WeilSheaf.upperStar U.ι).obj F) f A i ha

private lemma clean_tensor {Y : Scheme} [Y.Over (pt K)] [LocallyOfFiniteType (Y ↘ pt K)]
    (s : Y ⟶ G) [s.IsOver (pt K)] [Etale s] (D : WeilSheaf K 2 Y) (hd : D.IsLisse)
    (F : WeilSheaf K 2 G) (hf : Clean F) :
    Clean (D.tensorObj ((WeilSheaf.upperStar s).obj F) hd) := by
  intro A i _ ha
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π₀
  let S : Set G := ⋃ y ∈ A.support, {s.base y.val}
  have hc : IsClosed S := ha.isClosed_biUnion fun y _ ↦
    (G).isClosed_singleton_of_mem_finitePoints (s.map_mem_finitePoints y.property)
  have hs : S.Finite := ha.biUnion fun _ _ ↦ Set.finite_singleton _
  let U : (G).Opens := ⟨Sᶜ, hc.isOpen_compl⟩
  refine clean_on_open s D hd F hf U (by simpa [U] using hs) A i ?_
  refine isZero_upperStar_of_forall_notMem_support _ _ fun y hy ↦ ?_
  have h : s.base ((s ⁻¹ᵁ U).ι.base y.val) ∈ (U : Set G) := y.val.property
  exact h (Set.mem_biUnion hy rfl)

end Etale

/-! ## Degree-zero vanishing by finite projection to the affine line -/

section FinitePush

omit [Fintype K]
variable [Finite K]

private lemma clean_push {Y X : Scheme} [Y.Over (pt K)] [X.Over (pt K)]
    [LocallyOfFiniteType (X ↘ pt K)] [LocallyOfFiniteType (Y ↘ pt K)]
    (p : Y ⟶ X) [IsFinite p] [p.IsOver (pt K)] (F : WeilSheaf K 2 Y) (h : Clean F) :
    Clean ((lowerStar p).obj F) := by
  intro A f _ ha
  have hp : ((WeilSheaf.upperStar p).obj A).support.Finite := by
    have h₁ := ha.biUnion fun x _ ↦ p.finite_preimage_singleton x.val
    refine (h₁.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset fun x hx ↦ ?_
    exact Set.mem_biUnion ((mem_support_upperStar_iff p A x).mp hx) rfl
  let adj := upperStarLowerStarAdjunction (k₀ := K) (l := 2) p
  let g := (adj.homEquiv A F).symm f
  have hz := h _ (image.ι g) inferInstance (hp.subset (support_subset_of_epi (factorThruImage g)))
  have h₀ : g = 0 := by rw [← image.fac g, hz.eq_of_src (image.ι g) 0, comp_zero]
  refine IsZero.of_mono_eq_zero f ((adj.homEquiv A F).symm.injective ?_)
  change g = _
  rw [h₀, Adjunction.homEquiv_symm_apply, Functor.map_zero, zero_comp]

local notation "𝔸₀" => affineLine K
local notation "π₁" => 𝔸₀ ↘ pt K

private lemma hc_mono {A B : WeilSheaf K 2 𝔸₀} (f : A ⟶ B) [Mono f]
    (h : Subsingleton (B.compactlySupportedCohomology 0).carrier) :
    Subsingleton (A.compactlySupportedCohomology 0).carrier := by
  have hz := zero_point ((H 0).obj ((derivedLowerShriek K 2 π₁).obj (toComplex.obj B))) h
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f)
    inferInstance inferInstance
  have he := homologySheaf_exact₁ _ (-1) 0
    ((derivedLowerShriek K 2 π₁).map_distinguished _ (singleTriangle_distinguished hs)) (by decide)
  have hn := isZero_homologySheaf_derivedLowerShriek_of_neg (f := π₁)
    (cokernel f) (show (-1 : ℤ) < 0 by decide)
  exact subsingleton_globalSections_of_isZero
    (he.isZero_X₂ (hn.eq_of_src _ _) (hz.eq_of_tgt _ _))

private lemma clean_line_unit (F : WeilSheaf K 2 𝔸₀) (hf : Clean F)
    (U : (𝔸₀).Opens) [IsDominant U.ι] :
    ∃ f : F ⟶ (directImage U.ι).obj ((WeilSheaf.upperStar U.ι).obj F), Mono f := by
  let adj := upperStarLowerStarAdjunction (k₀ := K) (l := 2) U.ι
  let f := adj.unit.app F
  have : Mono ((WeilSheaf.upperStar U.ι).map f) := mono_unit_map adj F
  have : Mono f := Preadditive.mono_of_isZero_kernel _ (hf _ (kernel.ι f) inferInstance
    (support_finite_of_isZero_upperStar_of_dense U.ι U.ι.denseRange _
      ((isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (WeilSheaf.upperStar U.ι) f))))
  exact ⟨f, inferInstance⟩

private lemma hc_affineLine (F : WeilSheaf K 2 𝔸₀) (hf : Clean F) :
    Subsingleton (F.compactlySupportedCohomology 0).carrier := by
  obtain ⟨U, hd, hl⟩ := exists_dense_isLisse_upperStar F
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  obtain ⟨f, hm⟩ := clean_line_unit F hf U
  have hz := subsingleton_compactlySupportedCohomology_directImage_zero U.ι _ hl
  exact hc_mono f hz

private lemma hc_clean {Y : Scheme} [Y.Over (pt K)] [IsAffine Y]
    [LocallyOfFiniteType (Y ↘ pt K)] [SmoothOfRelativeDimension 1 (Y ↘ pt K)]
    (F : WeilSheaf K 2 Y) (hf : Clean F) :
    Subsingleton (F.compactlySupportedCohomology 0).carrier := by
  obtain ⟨p, hp, hpo⟩ := AffineSpace.exists_isFinite_of_ringKrullDim_le_one (k := K) Y
    (ringKrullDim_le_of_smoothOfRelativeDimension (Y ↘ pt K) 1)
  have : p.IsOver (pt K) := ⟨hpo⟩
  obtain ⟨e⟩ := nonempty_equiv_compactlySupportedCohomology_higherLowerShriek_zero p F 0
  obtain ⟨u⟩ := nonempty_equiv_compactlySupportedCohomology_of_iso
    (higherLowerShriekZeroObjIsoLowerStar p F) 0
  have := hc_affineLine _ (clean_push p F hf)
  exact (e.toLinearEquiv.trans u.toLinearEquiv).toEquiv.subsingleton

end FinitePush

/-! ## Vanishing on the fibres of multiplication -/

section Fibres

omit [Fintype K]
variable [Finite K]

private lemma clean_congr {Y : Scheme} [Y.Over (pt K)] {F B : WeilSheaf K 2 Y}
    (e : F ≅ B) (hb : Clean B) : Clean F :=
  fun A i _ ha ↦ hb A (i ≫ e.hom) inferInstance ha

private lemma clean_fibre {Y X : Scheme} [Y.Over (pt K)] [X.Over (pt K)]
    [LocallyOfFiniteType (Y ↘ pt K)] [LocallyOfFiniteType (X ↘ pt K)]
    (v : Y ⟶ X) (s : X ⟶ G) [v.IsOver (pt K)] [s.IsOver (pt K)] [Etale (v ≫ s)]
    (D : WeilSheaf K 2 X) (hd : D.IsLisse) (F : WeilSheaf K 2 G) (hf : Clean F) :
    Clean ((WeilSheaf.upperStar v).obj (D.tensorObj ((WeilSheaf.upperStar s).obj F) hd)) := by
  let B := (WeilSheaf.upperStar v).obj D
  have hb : B.IsLisse := hd.upperStar v
  obtain ⟨e⟩ := nonempty_iso_upperStar_obj_upperStar_obj v s (v ≫ s) rfl F
  let u := tensorObjIsoOfIso (Iso.refl B) e hb hb
  have h := clean_tensor (v ≫ s) B hb F hf
  exact clean_congr (upperStarTensorObjIso v D _ hd) (clean_congr u h)

private lemma fibre_zero {Z X Y : Scheme} [Z.Over (pt K)] [X.Over (pt K)] [Y.Over (pt K)]
    [IsFinite (Z ↘ pt K)] [LocallyOfFiniteType (X ↘ pt K)]
    [IsAffine Y] [LocallyOfFiniteType (Y ↘ pt K)] [SmoothOfRelativeDimension 1 (Y ↘ pt K)]
    {v : Y ⟶ X} {u : Y ⟶ Z} {p : X ⟶ G} {i : Z ⟶ G}
    [v.IsOver (pt K)] [u.IsOver (pt K)] [p.IsOver (pt K)] [i.IsOver (pt K)]
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (h : IsPullback v u p i) (B : WeilSheaf K 2 X) (hb : Clean ((WeilSheaf.upperStar v).obj B)) :
    IsZero ((WeilSheaf.upperStar i).obj ((higherLowerShriek K 2 p 0).obj B)) := by
  have : IsSeparated u := MorphismProperty.of_isPullback h inferInstance
  have : LocallyOfFiniteType u := MorphismProperty.of_isPullback h inferInstance
  have : QuasiCompact u := MorphismProperty.of_isPullback h inferInstance
  obtain ⟨e⟩ := nonempty_equiv_compactlySupportedCohomology_fiber h B 0
  have := hc_clean _ hb
  exact finite_detect _ (zero_point _ e.toLinearEquiv.toEquiv.subsingleton)

private def EtaleOnFibres {X : Scheme} (p s : X ⟶ G) : Prop :=
  ∀ {Z Y : Scheme} [Z.Over (pt K)] [Etale (Z ↘ pt K)]
    (i : Z ⟶ G) [i.IsOver (pt K)] (v : Y ⟶ X) (u : Y ⟶ Z),
    IsPullback v u p i → Etale (v ≫ s)

private lemma zero_push {X : Scheme} [X.Over (pt K)] [LocallyOfFiniteType (X ↘ pt K)]
    (p s : X ⟶ G) [p.IsOver (pt K)] [s.IsOver (pt K)]
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p] [SmoothOfRelativeDimension 1 p]
    (he : EtaleOnFibres p s) (ha : ∀ y, IsAffine (p.fiber y))
    (D : WeilSheaf K 2 X) (hd : D.IsLisse) (F : WeilSheaf K 2 G) (hf : Clean F) :
    IsZero ((higherLowerShriek K 2 p 0).obj
      (D.tensorObj ((WeilSheaf.upperStar s).obj F) hd)) := by
  refine isZero_of_support_eq_empty (Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_)
  let Z := Spec ((G).residueField y.val)
  let i : Z ⟶ G := (G).fromSpecResidueField y.val
  let _ : Z.Over (pt K) := ⟨i ≫ π₀⟩
  have : i.IsOver (pt K) := ⟨rfl⟩
  have : Finite ((G).residueField y.val) := y.property
  have hz : IsFinite (i ≫ π₀) := by
    rw [← Scheme.Hom.specMap_residueFieldAlgebraMap, IsFinite.SpecMap_iff]
    let := ((π₀).residueFieldAlgebraMap y.val).toAlgebra
    exact Module.Finite.of_finite
  have : IsFinite (Z ↘ pt K) := hz
  have : Etale (Z ↘ pt K) := Scheme.etale_fromSpecResidueField_comp π₀ y.val y.property
  obtain ⟨Y, v, u, h, hY⟩ : ∃ (Y : Scheme) (v : Y ⟶ X) (u : Y ⟶ Z),
      IsPullback v u p i ∧ IsAffine Y := ⟨_, _, _, IsPullback.of_hasPullback _ _, ha y.val⟩
  let instY : Y.Over (pt K) := ⟨v ≫ X ↘ pt K⟩
  have : v.IsOver (pt K) := ⟨rfl⟩
  have : u.IsOver (pt K) := ⟨by
    rw [← comp_over i, ← Category.assoc, ← h.w, Category.assoc, comp_over, comp_over]⟩
  have : SmoothOfRelativeDimension 1 u :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback h inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ pt K) := by
    rw [← comp_over u]
    exact inferInstanceAs (SmoothOfRelativeDimension (1 + 0) _)
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ pt K)
  have := he i v u h
  have h₀ := fibre_zero h _ (clean_fibre v s D hd F hf)
  obtain ⟨z, hz'⟩ := (Z ↘ pt K).exists_mem_finitePoints
  have hi : i.base z = y.val := Scheme.fromSpecResidueField_apply _ _
  have hy' := (mem_support_upperStar_iff i
    ((higherLowerShriek K 2 p 0).obj (D.tensorObj ((WeilSheaf.upperStar s).obj F) hd))
    ⟨z, hz'⟩).mpr (by convert hy using 1; exact Subtype.ext hi)
  rw [support_eq_empty_of_isZero h₀] at hy'
  exact hy'

private lemma zero_tensor {T X : Scheme} [T.Over (pt K)] [X.Over (pt K)]
    [LocallyOfFiniteType (T ↘ pt K)] (f : T ⟶ X) (s p : T ⟶ G)
    [f.IsOver (pt K)] [s.IsOver (pt K)] [p.IsOver (pt K)]
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p] [SmoothOfRelativeDimension 1 p]
    (he : EtaleOnFibres p s) (ha : ∀ y, IsAffine (p.fiber y))
    (D : WeilSheaf K 2 X) (hd : D.IsLisse) (F : WeilSheaf K 2 G) (hf : Clean F) :
    IsZero ((H 0).obj ((derivedLowerShriek K 2 p).obj
      (tensorPullbacks f s D hd (toComplex.obj F)))) := by
  obtain ⟨e⟩ := single_pull f s D hd F
  have h := zero_push p s he ha _ (hd.upperStar f) F hf
  exact h.of_iso ((H 0).mapIso ((derivedLowerShriek K 2 p).mapIso e))

attribute [local instance] smooth_mul

/-- Convolution with a lisse kernel on an open subcurve kills degree zero
when the other sheaf has no punctual subobject. -/
theorem isZero_multConv_zero_of_no_punctual (A : Kernel K 2) [IsOpenImmersion A.inc]
    [IsAffine A.X] [SmoothOfRelativeDimension 1 (A.X ↘ pt K)] (F : WeilSheaf K 2 G)
    (hf : ∀ (B : WeilSheaf K 2 G) (i : B ⟶ F), Mono i → B.support.Finite → IsZero B) :
    IsZero ((H 0).obj (multConv A (toComplex.obj F))) := by
  rw [multConv, boxTensor]
  exact zero_tensor (fst K A.X) (snd K A.X) (mulAlong K A.inc)
    (fun i _ v u h ↦ etale_restrict A.inc i v u h) (affine_mul A) A.sheaf A.lisse F hf

end Fibres

/-! ## Lower bounds under convolution -/

section LowerStep

omit [Fintype K]
variable [Finite K]

private lemma lower_map (Φ : WeilComplex K 2 G ⥤ WeilComplex K 2 G)
    [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hΦ : ∀ (X : WeilComplex K 2 G) (a : ℤ), X.obj.IsGE a → (Φ.obj X).obj.IsGE a)
    (C : WeilComplex K 2 G) (b : ℤ) (h : C.obj.IsGE (b - 1))
    (hz : IsZero ((H 0).obj (Φ.obj (toComplex.obj ((H (b - 1)).obj C))))) :
    (Φ.obj C).obj.IsGE b := by
  obtain ⟨e⟩ := bottom_iso Φ hΦ C b h
  refine (isGE_iff_isZero_homologySheaf _ _).mpr fun i hi ↦ ?_
  by_cases he : i = b - 1
  · subst i
    exact hz.of_iso e
  exact (isGE_iff_isZero_homologySheaf _ _).mp (hΦ C _ h) i (by omega)

private lemma lower_comp {X : Scheme} [X.Over (pt K)] [LocallyOfFiniteType (X ↘ pt K)]
    (U : WeilComplex K 2 G ⥤ WeilComplex K 2 X)
    (T : WeilComplex K 2 X ⥤ WeilComplex K 2 X)
    (D : WeilComplex K 2 X ⥤ WeilComplex K 2 G)
    [U.CommShift ℤ] [U.IsTriangulated] [T.CommShift ℤ] [T.IsTriangulated]
    [D.CommShift ℤ] [D.IsTriangulated]
    (hU : ∀ (C : WeilComplex K 2 G) (a : ℤ), C.obj.IsGE a → (U.obj C).obj.IsGE a)
    (hT : ∀ (C : WeilComplex K 2 X) (a : ℤ), C.obj.IsGE a → (T.obj C).obj.IsGE a)
    (hD : ∀ (C : WeilComplex K 2 X) (a : ℤ), C.obj.IsGE a → (D.obj C).obj.IsGE a)
    (C : WeilComplex K 2 G) (b : ℤ) (h : C.obj.IsGE (b - 1))
    (hz : IsZero ((H 0).obj (D.obj (T.obj (U.obj (toComplex.obj ((H (b - 1)).obj C))))))) :
    (D.obj (T.obj (U.obj C))).obj.IsGE b :=
  lower_map (U ⋙ T ⋙ D) (fun B a hh ↦ hD _ a (hT _ a (hU B a hh))) C b h hz

private lemma lower_pull {X : Scheme} [X.Over (pt K)] [LocallyOfFiniteType (X ↘ pt K)]
    (s p : X ⟶ G) [s.IsOver (pt K)] [p.IsOver (pt K)]
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (D : WeilSheaf K 2 X) (hd : D.IsLisse)
    (Φ : WeilComplex K 2 G → WeilComplex K 2 G)
    (e : Φ = fun B ↦ (derivedLowerShriek K 2 p).obj
      ((tensorLisse D hd).obj ((WeilComplex.upperStar s).obj B)))
    (C : WeilComplex K 2 G) (b : ℤ) (h : C.obj.IsGE (b - 1))
    (hz : IsZero ((H 0).obj (Φ (toComplex.obj ((H (b - 1)).obj C))))) :
    (Φ C).obj.IsGE b := by
  subst Φ
  exact lower_comp (WeilComplex.upperStar s) (tensorLisse D hd) (derivedLowerShriek K 2 p)
    (fun _ _ hh ↦ isGE_upperStar_obj s hh) (fun _ _ hh ↦ isGE_tensorLisse_obj D hd hh)
    (fun _ _ hh ↦ isGE_derivedLowerShriek_obj p hh) C b h hz

private lemma lower_tensor {T X : Scheme} [T.Over (pt K)] [X.Over (pt K)]
    [LocallyOfFiniteType (T ↘ pt K)] (f : T ⟶ X) (s p : T ⟶ G)
    [f.IsOver (pt K)] [s.IsOver (pt K)] [p.IsOver (pt K)]
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (D : WeilSheaf K 2 X) (hd : D.IsLisse)
    (C : WeilComplex K 2 G) (b : ℤ) (h : C.obj.IsGE (b - 1))
    (hz : IsZero ((H 0).obj ((derivedLowerShriek K 2 p).obj
      (tensorPullbacks f s D hd (toComplex.obj ((H (b - 1)).obj C)))))) :
    ((derivedLowerShriek K 2 p).obj (tensorPullbacks f s D hd C)).obj.IsGE b := by
  exact lower_pull s p _ (hd.upperStar f)
    (fun B ↦ (derivedLowerShriek K 2 p).obj (tensorPullbacks f s D hd B)) rfl C b h hz

/-- The ordinary lower bound advances one degree when the bottom sheaf
of the input has no punctual subsheaf. -/
theorem isGE_multConv_of_perverse (A : Kernel K 2) [IsOpenImmersion A.inc]
    [IsAffine A.X] [SmoothOfRelativeDimension 1 (A.X ↘ pt K)]
    (C : WeilComplex K 2 G) (b : ℤ) (h : C.IsCurvePerverseGE b) :
    (multConv A C).obj.IsGE b := by
  have hz := isZero_multConv_zero_of_no_punctual A _ h.2
  rw [multConv, boxTensor] at hz ⊢
  exact lower_tensor (fst K A.X) (snd K A.X) (mulAlong K A.inc) A.sheaf A.lisse C b
    ((isGE_iff_isZero_homologySheaf _ _).mpr h.1) hz

private lemma perverse_of_compact (C : WeilComplex K 2 G) (b : ℤ)
    (h : C.obj.IsGE (b - 1)) (hc : ((derivedLowerShriek K 2 π₀).obj C).obj.IsGE b) :
    C.IsCurvePerverseGE b := by
  refine ⟨(isGE_iff_isZero_homologySheaf _ _).mp h, ?_⟩
  intro B f _ hb
  exact clean_of_compact _ (clean_bottom C b h hc) B f hb

end LowerStep

/-! ## Perversity and uniform bounds -/

section Bounds

local notation "b₀" m:max n:max j:max => ((m + n + Int.natAbs j : ℕ) : ℤ)
local notation "π!" => derivedLowerShriek K 2 π₀

/-- The lower perverse bound for arbitrary words, together with the compactly
supported vanishing that rules out punctual subobjects at each step. -/
theorem rawProduct_lower_and_compact (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    (rawProduct K ι m n j).IsCurvePerverseGE (b₀ m n j) ∧
      ((π!).obj (rawProduct K ι m n j)).obj.IsGE (b₀ m n j) := by
  refine raw_induct ι hq (fun C d ↦ C.IsCurvePerverseGE d ∧ ((π!).obj C).obj.IsGE d) ?_ ?_ m n j
  · have hu : (unitComplex K 2).obj.IsGE 0 :=
      isGE_derivedLowerShriek_obj (gmOne K) (isGE_toComplex_obj (adicConstant K 2 (pt K)))
    have hc := isGE_derivedLowerShriek_obj π₀ hu
    exact ⟨perverse_of_compact _ 0
      (DerivedCategory.TStructure.t.isGE_of_ge _ _ 0 (by decide)) hc, hc⟩
  intro A ha a b k ih
  obtain ⟨_, _, _, -, -⟩ := ha
  have hc := compact_mult A _ ih.2
  refine ⟨perverse_of_compact _ _ ?_ hc, hc⟩
  rw [add_sub_cancel_right]
  exact isGE_multConv_of_perverse A _ _ ih.1

/-- The negative rank bound is uniform in the phase exponent. -/
theorem rawNegativeRank_le_unconditional (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    rawNegativeRank K ι m n j ≤ 2 ^ (m + n) :=
  rawNegativeRank_le_of_lower ι hq m n j (rawProduct_lower_and_compact ι hq m n j).1

/-- The total Betti bound for every bidegree and phase. -/
theorem rawBetti_le_unconditional (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    rawBetti K ι m n j ≤ 2 ^ (m + n) * (m + n + j.natAbs + 1) :=
  (rawNegativeRank_le_iff_betti ι m n j).mp (rawNegativeRank_le_unconditional ι hq m n j)

/-- Quartic words have negative rank at most sixteen. -/
theorem rawNegativeRank_quartic_le_unconditional (hq : q % 4 = 1)
    (m n : ℕ) (j : ℤ) (hd : m + n = 4) : rawNegativeRank K ι m n j ≤ 16 := by
  simpa [hd] using rawNegativeRank_le_unconditional ι hq m n j

/-- The cubic Betti bound includes both mixed bidegrees. -/
theorem rawBetti_cubic_le_unconditional (hq : q % 4 = 1)
    (m n : ℕ) (j : ℤ) (hd : m + n = 3) :
    rawBetti K ι m n j ≤ 8 * (j.natAbs + 4) := by
  have ht := rawBetti_le_unconditional ι hq m n j
  rw [hd] at ht
  omega

/-- Uniform cubic marginal estimate for all four bidegrees and all phases. -/
theorem norm_marginal_cubic_le_unconditional (hq : q % 4 = 1)
    (m n : ℕ) (j : ℤ) (hd : m + n = 3) :
    ‖sumTrace ι (marginalTerms K ι m n j) 1‖ ≤ (32 + 12 * |(j : ℝ)|) / Real.sqrt q :=
  norm_marginal_cubic_le_of_betti ι hq m n j hd
    (rawBetti_cubic_le_unconditional ι hq _ _ _ (by omega))

end Bounds

/-! ## The remaining trace-pair condition in higher degrees -/

section TracePairs

local notation "spec" => marginalSpectrum K ι

private lemma list_powers (S : Finset ℂ) (w : ℂ → ℕ) :
    ∃ u : Fin (∑ z ∈ S, w z) → ℂ, ∀ i : ℕ,
      ∑ x, u x ^ i = ∑ z ∈ S, (w z : ℂ) * z ^ i := by
  classical
  let A := (z : S) × Fin (w z.val)
  have h : Fintype.card A = ∑ z ∈ S, w z := by
    simp [A, Fintype.card_sigma, Finset.sum_attach]
  let e := Fintype.equivFinOfCardEq h
  refine ⟨fun x ↦ (e.symm x).1.val, fun i ↦ ?_⟩
  rw [← Equiv.sum_comp e]
  simpa [A, Fintype.sum_sigma] using Finset.sum_attach S (fun z ↦ (w z : ℂ) * z ^ i)

/-- A trace pair with positive length at most the Katz rank polynomial exists
exactly when the total negative multiplicity is at most the character dimension. -/
theorem marginalTracePair_iff_negative_mass (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) :
    MarginalTracePair K ι m n j (rankBound m n j) ↔
      ∑ z ∈ (spec m n j).support, max 0 (-(spec m n j z : ℝ)) ≤
        (m + 1 : ℝ) * (n + 1 : ℝ) := by
  refine ⟨fun h ↦ negative_mass_le_of_positive_mass ι m n j (h.positive_mass ι hq), ?_⟩
  intro h
  let c := spec m n j
  obtain ⟨u, hu⟩ := list_powers c.support fun z ↦ (c z).toNat
  obtain ⟨v, hv⟩ := list_powers c.support fun z ↦ (-c z).toNat
  refine ⟨_, _, u, v, ?_, fun i ↦ ?_⟩
  · have he : ((∑ z ∈ c.support, (c z).toNat : ℕ) : ℝ) =
        (∑ z ∈ c.support, (c z : ℝ)) + ∑ z ∈ c.support, max 0 (-(c z : ℝ)) := by
      rw [Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rcases le_total 0 (c z) with ht | ht
      · rw [max_eq_left (neg_nonpos.mpr (by exact_mod_cast ht)), add_zero]
        exact_mod_cast Int.toNat_of_nonneg ht
      rw [max_eq_right (neg_nonneg.mpr (by exact_mod_cast ht)), add_neg_cancel,
        Int.toNat_eq_zero.mpr ht, Nat.cast_zero]
    rw [he]
    have hm := congrArg (Int.cast : ℤ → ℝ) (marginalSpectrum_mass (K := K) ι m n j)
    push_cast at hm
    unfold c
    linarith only [hm, h]
  rw [marginalSpectrum_powers, hu, hv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← sub_mul]
  exact congrArg (· * z ^ (i + 1)) (by exact_mod_cast (Int.toNat_sub_toNat_neg (c z)).symm)

/-- The polynomial rank bound itself realizes the numerical Katz recurrences. -/
theorem exists_katz_rankBound :
    ∃ R : MellinFusionRanks, R.Katz ∧ ∀ m n j, R.r m n j = (rankBound m n j : ℝ) := by
  let R : MellinFusionRanks := {
    r := fun m n j ↦ rankBound m n j
    left := fun m n j ↦ 2 * ((m + 1 : ℝ) * (n + 1 : ℝ)) + 2 * rankBound m n j
    right := fun n j ↦ 2 * (n + 1 : ℝ) + 2 * rankBound 0 n j
    phase := fun j k ↦ rankBound 0 0 (j + k)
    unit := by simp [rankBound_cast_eq]
    phase_eq := fun _ _ _ ↦ rfl
    left_zero := by intros; simp only [rankBound_cast_eq, Nat.cast_zero, Nat.cast_one]; ring
    right_zero := by intros; simp only [rankBound_cast_eq, Nat.cast_zero, Nat.cast_one]; ring
    left_succ := by intros; simp only [rankBound_cast_eq]; push_cast; ring
    right_succ := by intros; simp only [rankBound_cast_eq]; push_cast; ring }
  refine ⟨R, ⟨?_, fun _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩, fun _ _ _ ↦ rfl⟩
  intro j k hk
  change (rankBound 0 0 (j + k) : ℝ) ≤ 1 + (rankBound 0 0 j : ℝ)
  have h := abs_add_le (j : ℝ) k
  rcases hk with rfl | rfl <;> norm_num [rankBound_cast_eq] at h ⊢ <;> linarith

/-- The higher-degree trace hypothesis for a whole family of indices can be tested
on the total negative multiplicities of the marginal spectra. -/
theorem exists_katz_tracePair_iff (hq : q % 4 = 1) (P : ℕ → ℕ → ℤ → Prop) :
    (∃ R : MellinFusionRanks, R.Katz ∧ ∀ m n j, P m n j →
      MarginalTracePair K ι m n j (R.r m n j)) ↔
    ∀ m n j, P m n j → ∑ z ∈ (spec m n j).support, max 0 (-(spec m n j z : ℝ)) ≤
      (m + 1 : ℝ) * (n + 1 : ℝ) := by
  constructor
  · rintro ⟨R, h, ht⟩ m n j hp
    exact negative_mass_le_of_positive_mass ι m n j
      (((ht m n j hp).positive_mass ι hq).trans (h.rank_bound m n j))
  intro h
  obtain ⟨R, hr, he⟩ := exists_katz_rankBound
  refine ⟨R, hr, fun m n j hp ↦ ?_⟩
  rw [he]
  exact (marginalTracePair_iff_negative_mass ι hq m n j).mpr (h m n j hp)

/-- The cubic hypothesis in the high-degree reduction follows from perversity. -/
theorem remainingMixedHigh_of_even_sign_and_katz (hq : q % 4 = 1)
    (ha : ∀ m n : ℕ, n ≤ m → 4 ≤ m + n →
      24 * (1 + (3 + 1)) * marginalCost m n 0 < Real.sqrt q →
      ∀ r : ℕ, 2 ≤ r → r ≤ max 8 (m + n + 1) →
        ∀ z ∈ (spec (2 * r) 0 0).support, ‖z‖ < 1)
    (hs : 24 * (1 + (3 + 1)) * 12 < Real.sqrt q → 0 ≤ spec 2 2 0 1)
    {R : MellinFusionRanks} (h : R.Katz)
    (ht : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 4 ≤ m + n →
      24 * (1 + (3 + 1)) * marginalCost m n j < Real.sqrt q →
        MarginalTracePair K ι m n j (R.r m n j)) :
    RemainingMixedHigh K ι 4 :=
  remainingMixedHigh_of_even_sign_betti_and_katz ι hq ha hs
    (fun m n j _ _ hd _ _ ↦ rawBetti_cubic_le_unconditional ι hq m n j hd) h ht

end TracePairs

end Paley.Arithmetic.MellinMultConv
