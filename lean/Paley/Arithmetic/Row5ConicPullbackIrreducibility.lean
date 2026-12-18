/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5WitnessConicClosure
public import Paley.Arithmetic.MellinConvSquareLocalMonodromySeal
import all Paley.Arithmetic.Row5SalieMaskedHyperbolaClosure
import all Paley.Arithmetic.Row5KloostermanHyperbolaClosure
import all Paley.Arithmetic.Row5ArbitraryDegreeMobiusClosure
import all Paley.Arithmetic.Row5TwoPermMellinClosure
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Row5UnifiedClosureAndResidual
import all Paley.Arithmetic.Row5EvenInversionAndPureCovariantClosure
import all Paley.Arithmetic.Row5TwoUShiftedLegendre
import all Paley.Arithmetic.Row5PureCovariantMarginalClosure
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Arithmetic.Row5MaskedInverseArbitraryClosure
import all Paley.Arithmetic.Row5WitnessConicClosure
import all Paley.Arithmetic.Row5ThreeMellinClosure
import all Paley.Arithmetic.MellinConvSquareWeightDropSeal
import all Paley.Arithmetic.MellinConvSquareLocalMonodromySeal
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.TameEulerChar
import WeilConjectures.WeilSheaf.IhomLisse.SwapWeil
import WeilConjectures.WeilSheaf.StalkUpperStarCharpoly
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.SheafCoinvariants
import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

/-!
# The inverted quadratic pair on a conic

At $z=2$ the map $v$ is étale above $1$, while $u=wz^2/v$ extends into the lisse locus.
The stalk of the convolution square above $1$ contains at least three copies of $q^{-2}$.
These survive in the direct image from any dense open in the chart.

A pairing with a large twist would remove at least one dimension of weight $-1$.
In its kernel the ranks in weights $-1,-2,-4$ are then at most $3,2,2$.
The strict bound on weight drop at a puncture allows only the last group to reach $-4$.
The image contributes no copies of $q^{-2}$, since it embeds in a lisse sheaf across $2$.
This bounds the multiplicity by two, a contradiction.

The argument controls the large eigenvalues of geometric coinvariants.
It allows lower weights to survive.
-/

noncomputable section

namespace Paley.Arithmetic.Row5ConicPullbackIrreducibilityPush

open Row5WitnessConicClosurePush Row5ThreeMellinClosurePush Row5MaskedInverseArbitraryClosurePush

section Geometry

open AlgebraicGeometry CategoryTheory Limits WeilSheaf FiniteField QuadraticKummer
open MellinMultConv MellinModTwoEuler NecklaceSealing WeilQuadraticPolyBound Polynomial
open MellinSheaf LegendreSymPower

attribute [local instance] gm_dense torus_smooth extensionFintype extensionDecidableEq

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
local notation "E" => PadicAlgCl 2
local notation "pt" k:max => Spec (CommRingCat.of k)
local notation "G" => gmScheme K
local notation "q" => Fintype.card K
local notation "idPt" => finitePointOfFieldPoint (gmBasePoint K 1)

variable (ι : E →+* ℂ)

omit [Fintype K] in
/-- The reciprocal coordinate is regular at the puncture, including when it equals minus one. -/
theorem puncture_separation {w : K} (hw : w ≠ 0) (he : 4 * w ≠ 1) :
    conicV w 2 = 1 ∧ conicV w (1 / (2 * w)) = (4 * w)⁻¹ ∧
      (4 * w)⁻¹ ≠ 0 ∧ (4 * w)⁻¹ ≠ 1 ∧ (4 * w ≠ -1 → (4 * w)⁻¹ ≠ -1) := by
  have h₂ : (2 : K) ≠ 0 := Ring.two_ne_zero Fact.out
  refine ⟨by unfold conicV; ring, ?_, inv_ne_zero (mul_ne_zero (four_ne h₂) hw),
    inv_ne_one.mpr he, ?_⟩
  · unfold conicV
    rw [show (4 : K) = 2 ^ 2 by ring]
    field_simp
    ring
  intro h e
  exact h (by simpa using congrArg Inv.inv e)

section Lisse

variable {Y : Scheme.{0}} [Y.Over (Spec (.of K))] [LocallyOfFiniteType (Y ↘ (pt K))]

abbrev imagePt (f : Y ⟶ G) (y : Y.finitePoints) : (G).finitePoints :=
  ⟨f.base y.val, f.map_mem_finitePoints y.property⟩

omit [Fintype K] in
private lemma iso_full [Finite K] {A F : WeilSheaf K 2 Y} (i : A ⟶ F) [Mono i]
    (h : ∀ y, F.finrankStalk y ≤ A.finrankStalk y) : IsIso i := by
  have hz : IsZero (cokernel i) := by
    refine isZero_of_support_eq_empty (Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_)
    have : Nontrivial ((cokernel i).stalk y).carrier := hy
    have hp : 0 < Module.finrank E ((cokernel i).stalk y).carrier := Module.finrank_pos
    have he := TameEulerChar.rank_mono y i
    have hh := h y
    unfold finrankStalk at hh
    omega
  have := Preadditive.epi_of_isZero_cokernel i hz
  have := abelian_balanced (A := WeilSheaf K 2 Y)
  exact isIso_of_mono_of_epi i

omit [Fintype K] [LocallyOfFiniteType (Y ↘ (pt K))] in
private lemma lisse_on_range [Finite K] (P : LisseOnDenseOpen K 2) (g : Y ⟶ affineLine K)
    [g.IsOver (Spec (.of K))] (h : Set.range g.base ⊆ Set.range P.j.base) :
    ((upperStar g).obj P.directImage).IsLisse := by
  let k := IsOpenImmersion.lift P.j g h
  have e : k ≫ P.j = g := IsOpenImmersion.lift_fac _ _ _
  have : k.IsOver (pt K) := ⟨by rw [← comp_over P.j (pt K), ← Category.assoc, e, comp_over]⟩
  obtain ⟨a⟩ := P.nonempty_upperStar_directImage_iso
  obtain ⟨b⟩ := nonempty_iso_upperStar_obj_upperStar_obj k P.j g e P.directImage
  have h₁ := IsLisse.of_iso a.symm P.lisse
  exact IsLisse.of_iso b (h₁.upperStar k)

section Presentation

variable (j : gmScheme K ⟶ affineLine K) [IsOpenImmersion j] [QuasiCompact j]
  [IsDominant j] [j.IsOver (pt K)]

omit [Fintype K] [LocallyOfFiniteType (Y ↘ (pt K))] [IsDominant j] in
private lemma lisse_restrict [Finite K] (f : Y ⟶ G) [f.IsOver (pt K)]
    (M : WeilSheaf K 2 G) (P : LisseOnDenseOpen K 2)
    (hs : Set.range (f ≫ j).base ⊆ Set.range P.j.base)
    (u : P.directImage ≅ (directImage j).obj M) :
    ((upperStar f).obj M).IsLisse := by
  have h₁ := IsLisse.of_iso ((upperStar (f ≫ j)).mapIso u) (lisse_on_range P (f ≫ j) hs)
  obtain ⟨s⟩ := nonempty_iso_upperStar_obj_upperStar_obj f j (f ≫ j) rfl ((directImage j).obj M)
  obtain ⟨t⟩ := nonempty_upperStar_directImage_iso j M
  have h₂ := IsLisse.of_iso s.symm h₁
  exact IsLisse.of_iso ((upperStar f).mapIso t) h₂

omit [Fintype K] [IsDominant j] in
private lemma compose_image [Finite K] (V : (G).Opens) [QuasiCompact V.ι]
    (M : WeilSheaf K 2 V) :
    Nonempty ((directImage j).obj ((directImage V.ι).obj M) ≅
      (directImage (V.ι ≫ j)).obj M) :=
  ⟨lowerStarCompObjIso V.ι j M⟩

private lemma square_clean (hq : q % 4 = 1) :
    Clean (squareSheaf K ι) := (rawProduct_lower_and_compact ι hq 2 0 0).1.2

private lemma square_rank (hq : q % 4 = 1) (x : (G).finitePoints) (hx : x ≠ idPt) :
    (squareSheaf K ι).finrankStalk x = 8 := (convSquare_stalk_off_one ι hq x hx).1

omit [Fintype K] in
private lemma dense_eight [Finite K] (F : WeilSheaf K 2 G) (hc : Clean F)
    (hr : ∀ x, x ≠ idPt → F.finrankStalk x = 8) :
    ∃ (V : (G).Opens) (_ : QuasiCompact V.ι) (_ : IsDominant V.ι)
      (_ : ((upperStar V.ι).obj F).IsLisse) (a : V.toScheme.finitePoints),
      (∃ i : F ⟶ (directImage V.ι).obj ((upperStar V.ι).obj F), Mono i) ∧
      ((upperStar V.ι).obj F).finrankStalk a = 8 := by
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType (G ↘ pt K)
  obtain ⟨V, hd, hl⟩ := exists_dense_isLisse_upperStar F
  have : IsDominant V.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  obtain ⟨a, ha⟩ := away V hd {idPt} (Set.finite_singleton _)
  exact ⟨V, inferInstance, inferInstance, hl, a, clean_dense_mono F hc hd,
    (finrank_stalk_upperStar V.ι F a).trans (hr _ ha)⟩

omit [Fintype K]
variable [Finite K]

omit [IsDominant j] in
private lemma on_line [CompactSpace Y] (F : WeilSheaf K 2 G)
    (rank8 : ∀ x, x ≠ idPt → F.finrankStalk x = 8)
    (f : Y ⟶ G) [f.IsOver (pt K)] (hf : ∀ y, imagePt f y ≠ idPt)
    (D : LisseOnDenseOpen K 2) (a : D.U.finitePoints) (hr : D.sheaf.finrankStalk a = 8)
    (M : WeilSheaf K 2 G) (i : F ⟶ M) [hi : Mono i]
    (e : (directImage j).obj M ≅ D.directImage) :
    (∀ y, M.finrankStalk (imagePt f y) = F.finrankStalk (imagePt f y)) ∧
      ∃ P : LisseOnDenseOpen K 2, Set.range (f ≫ j).base ⊆ Set.range P.j.base ∧
        Nonempty (P.directImage ≅ (directImage j).obj M) := by
  have rank (y : (G).finitePoints) (hy : y ≠ idPt) :
      D.directImage.finrankStalk (j.mapFinitePoints y) = D.sheaf.finrankStalk a ∧
        M.finrankStalk y = F.finrankStalk y := by
    obtain ⟨u⟩ := nonempty_equiv_stalk_directImage j M y (j.mapFinitePoints y) rfl
    obtain ⟨v⟩ := nonempty_equiv_stalk_of_iso e (j.mapFinitePoints y)
    have h : D.directImage.finrankStalk (j.mapFinitePoints y) = M.finrankStalk y :=
      v.toLinearEquiv.finrank_eq.symm.trans u.toLinearEquiv.finrank_eq
    have h₁ : D.directImage.finrankStalk (j.mapFinitePoints y) ≤ D.sheaf.finrankStalk a :=
      NecklaceMC.finrank_stalk_directImage_le D a _
    have h₂ : F.finrankStalk y ≤ M.finrankStalk y :=
      (Nat.le_add_right _ _).trans_eq (TameEulerChar.rank_mono y i).symm
    have h₃ : F.finrankStalk y = 8 := rank8 _ hy
    omega
  obtain ⟨P, hs, ⟨u⟩⟩ := NecklaceLocalFourier.exists_presentation_of_full_rank D
    (Set.range (f ≫ j).base) a (by
      intro x hx
      have hc := ((affineLine K).isClosed_singleton_of_mem_finitePoints x.property).preimage
        (f ≫ j).continuous
      obtain ⟨y, hy, hy'⟩ := hc.exists_closed_singleton hx
      have hfin : y ∈ Y.finitePoints := by
        rw [(Y ↘ (pt K)).finitePoints_eq_closedPoints]
        exact hy'
      rw [← show j.mapFinitePoints (imagePt f ⟨y, hfin⟩) = x from Subtype.ext hy]
      exact (rank _ (hf _)).1)
  exact ⟨fun y ↦ (rank _ (hf y)).2, P, hs, ⟨u ≪≫ e.symm⟩⟩

private lemma via_open [CompactSpace Y] (F : WeilSheaf K 2 G)
    (rank8 : ∀ x, x ≠ idPt → F.finrankStalk x = 8)
    (f : Y ⟶ G) [f.IsOver (pt K)] (hf : ∀ y, imagePt f y ≠ idPt)
    (V : (G).Opens) [IsDominant V.ι] [QuasiCompact V.ι] (B : WeilSheaf K 2 V)
    (hl : B.IsLisse) (a : V.toScheme.finitePoints) (hr : B.finrankStalk a = 8)
    (h : ∃ i : F ⟶ (directImage V.ι).obj B, Mono i) :
    ∃ (M : WeilSheaf K 2 G) (i : F ⟶ M), Mono i ∧
      (∀ y, M.finrankStalk (imagePt f y) = F.finrankStalk (imagePt f y)) ∧
      ∃ P : LisseOnDenseOpen K 2, Set.range (f ≫ j).base ⊆ Set.range P.j.base ∧
        Nonempty (P.directImage ≅ (directImage j).obj M) := by
  let D : LisseOnDenseOpen K 2 := ⟨V, V.ι ≫ j, B, hl⟩
  let M := (directImage V.ι).obj B
  obtain ⟨i, hi⟩ := h
  obtain ⟨e⟩ : Nonempty ((directImage j).obj M ≅ D.directImage) := compose_image j V B
  exact ⟨M, i, hi, on_line j F rank8 f hf D a hr M i e⟩

private lemma presentation [CompactSpace Y] (F : WeilSheaf K 2 G)
    (rank8 : ∀ x, x ≠ idPt → F.finrankStalk x = 8) (hc : Clean F)
    (f : Y ⟶ G) [f.IsOver (pt K)] (hf : ∀ y, imagePt f y ≠ idPt) :
    ∃ (M : WeilSheaf K 2 G) (i : F ⟶ M), Mono i ∧
      (∀ y, M.finrankStalk (imagePt f y) = F.finrankStalk (imagePt f y)) ∧
      ∃ P : LisseOnDenseOpen K 2, Set.range (f ≫ j).base ⊆ Set.range P.j.base ∧
        Nonempty (P.directImage ≅ (directImage j).obj M) := by
  obtain ⟨V, hqv, hd, hl, a, h, hr⟩ :=
    dense_eight F hc rank8
  exact via_open j F rank8 f hf V _ hl a hr h

end Presentation

omit [Fintype K] in
private lemma lisse_via_mono [Finite K] (f : Y ⟶ G) [f.IsOver (pt K)]
    (S : WeilSheaf K 2 G) (j : G ⟶ affineLine K) [j.IsOver (pt K)]
    [IsOpenImmersion j] [QuasiCompact j] (h :
    ∃ (M : WeilSheaf K 2 G) (i : S ⟶ M), Mono i ∧
      (∀ y, M.finrankStalk (imagePt f y) = S.finrankStalk (imagePt f y)) ∧
      ∃ P : LisseOnDenseOpen K 2, Set.range (f ≫ j).base ⊆ Set.range P.j.base ∧
        Nonempty (P.directImage ≅ (directImage j).obj M)) :
    ((upperStar f).obj S).IsLisse := by
  obtain ⟨M, i, hi, rank, P, hs, ⟨u⟩⟩ := h
  have he : IsIso ((upperStar f).map i) := by
    apply iso_full
    intro y
    unfold finrankStalk
    rw [finrank_stalk_upperStar, finrank_stalk_upperStar]
    exact (rank y).le
  exact IsLisse.of_iso (asIso ((upperStar f).map i)).symm
    (lisse_restrict j f M P hs u)

omit [Fintype K] in
private lemma lisse_generic [Finite K] [CompactSpace Y] (F : WeilSheaf K 2 G)
    (hc : Clean F) (hr : ∀ x, x ≠ idPt → F.finrankStalk x = 8)
    (f : Y ⟶ G) [f.IsOver (pt K)] (hf : ∀ y, imagePt f y ≠ idPt) :
    ((upperStar f).obj F).IsLisse :=
  lisse_via_mono f F (gmOpen K).ι (presentation (gmOpen K).ι F hr hc f hf)

omit [Fintype K] [LocallyOfFiniteType (Y ↘ (pt K))] in
private lemma lisse_functor [Finite K] [CompactSpace Y] (F : WeilSheaf K 2 G)
    (hc : Clean F) (hr : ∀ x, x ≠ idPt → F.finrankStalk x = 8)
    (f : Y ⟶ G) [f.IsOver (pt K)] (hf : ∀ y, imagePt f y ≠ idPt)
    (T : WeilSheaf K 2 G ⥤ WeilSheaf K 2 Y) (e : upperStar f = T)
    [LocallyOfFiniteType (Y ↘ pt K)] : (T.obj F).IsLisse := by
  subst T
  exact lisse_generic F hc hr f hf

/-- A constant rank on the image upgrades the dense lisse presentation to the whole pullback. -/
theorem squareSheaf_lisse_pullback [CompactSpace Y] (hq : q % 4 = 1)
    (f : Y ⟶ G) [f.IsOver (Spec (.of K))] (hf : ∀ y, imagePt f y ≠ idPt) :
    ((upperStar f).obj (squareSheaf K ι)).IsLisse := by
  refine lisse_functor (squareSheaf K ι) (square_clean ι hq) (square_rank ι hq) f hf _ ?_
  rfl

omit [Fintype K] [LocallyOfFiniteType (Y ↘ (pt K))] in
private lemma avoid [Finite K] (f : Y ⟶ G) [f.IsOver (Spec (.of K))]
    (h : ∀ n : ℕ, n ≠ 0 → ∀ x : (Y ↘ (pt K)).fieldPoints (galoisExtension K n),
      gmPointsEquiv K _ (f.mapFieldPoints _ x) ≠ 1) (y : Y.finitePoints) :
    imagePt f y ≠ idPt := by
  let n := (Y ↘ (pt K)).degreeOver y.val
  have hn : n ≠ 0 := (Y ↘ (pt K)).degreeOver_ne_zero y.property
  obtain ⟨x, hx⟩ := (Y ↘ (pt K)).exists_fieldPoints_base_eq_of_degreeOver_dvd hn y.property dvd_rfl
  have e : finitePointOfFieldPoint (f.mapFieldPoints _ x) = imagePt f y :=
    Subtype.ext (congrArg f.base hx)
  have he := point_ne_one (K := K) hn _ (h n hn x)
  rw [gmPoint, Equiv.symm_apply_apply, e] at he
  exact he

variable (w : K)
local notation "D" => polyOpen (curveP w)

omit [Fintype K] in
private lemma avoids_one [Finite K] (hw : w ≠ 0) (y : (D).toScheme.finitePoints) :
    imagePt (curveU w hw) y ≠ idPt ∧ imagePt (curveV w) y ≠ idPt := by
  classical
  let := Fintype.ofFinite K
  have h (n : ℕ) (x : ((D).toScheme ↘ pt K).fieldPoints (galoisExtension K n)) :
      gmPointsEquiv K _ ((curveU w hw).mapFieldPoints _ x) ≠ 1 ∧
      gmPointsEquiv K _ ((curveV w).mapFieldPoints _ x) ≠ 1 := by
    let t := lineValue (D) x
    let a := algebraMap K (galoisExtension K n) w
    have ha : a ≠ 0 := (_root_.map_ne_zero _).mpr hw
    have ht := (param_mem w t).mp (polyOpenPointsEquiv (curveP w) _ x).property
    obtain ⟨u, v, hu, hv, hu', hv'⟩ := at_interior ha ht
    obtain ⟨e, e'⟩ := curve_coords w hw x
    have ev : gmPointsEquiv K _ ((curveV w).mapFieldPoints _ x) = v :=
      Units.ext (e'.trans hv.symm)
    rw [ev] at e ⊢
    refine ⟨?_, hv'⟩
    have eu : gmPointsEquiv K _ ((curveU w hw).mapFieldPoints _ x) = u := by
      apply Units.ext
      rw [hu, ← hv]
      exact (eq_div_iff v.ne_zero).mpr e
    rwa [eu]
  exact ⟨avoid _ (fun n _ x ↦ (h n x).1) y, avoid _ (fun n _ x ↦ (h n x).2) y⟩

/-- No extra punctures are required, even over extensions of the base field. -/
theorem pullbacks_lisse (hq : q % 4 = 1) (hw : w ≠ 0) :
    (leftFactor w ι hw).IsLisse ∧ (rightFactor w ι).IsLisse :=
  ⟨squareSheaf_lisse_pullback ι hq _ (fun y ↦ (avoids_one w hw y).1),
    squareSheaf_lisse_pullback ι hq _ (fun y ↦ (avoids_one w hw y).2)⟩

end Lisse

/-! ## Weight multiplicities under extension of residue fields -/

section Multiplicity

local notation "rs" M:max =>
  Polynomial.roots (LinearMap.charpoly (FrobeniusModule.frobeniusEnd M))
local notation "N" => stalkWeightMultiplicity ι

private lemma roots_power {M T : FrobeniusModule.{1} E} {r : ℕ}
    (h : T.frobeniusEnd.charpoly = (M.frobeniusEnd ^ r).charpoly) :
    rs T = (rs M).map (· ^ r) := by
  apply power_unique (roots_nz T)
  · rintro h₀
    obtain ⟨a, ha, he⟩ := Multiset.mem_map.mp h₀
    exact pow_ne_zero r (fun hz ↦ roots_nz M (hz ▸ ha)) he
  intro n _
  rw [h]
  have he := LinearMap.trace_pow_eq_sum_pow_roots_charpoly (M.frobeniusEnd ^ r) n
  rw [← pow_mul, LinearMap.trace_pow_eq_sum_pow_roots_charpoly] at he
  simpa only [LegendreIrred.powers, Multiset.map_map, Function.comp_def, pow_mul] using he.symm

variable {Y Z : Scheme.{0}} [Y.Over (pt K)] [Z.Over (pt K)]

omit [Fintype K] in
private lemma count_pull [Finite K] (f : Y ⟶ Z) [f.IsOver (pt K)]
    (F : WeilSheaf K 2 Z) (y : Y.finitePoints) (v : ℝ) :
    N ((upperStar f).obj F) y v =
      N F ⟨f.base y.val, f.map_mem_finitePoints y.property⟩ v := by
  obtain ⟨hr, he⟩ := residueCard_eq_pow_of_upperStar (k₀ := K) f y
  unfold stalkWeightMultiplicity
  rw [roots_power (M := F.stalk ⟨_, f.map_mem_finitePoints y.property⟩)
    (T := ((upperStar f).obj F).stalk y) (charpoly_frobeniusEnd_stalk_upperStar f F y),
    Multiset.filter_map, Multiset.card_map]
  congr 1
  apply Multiset.filter_congr
  intro a _
  simp only [Function.comp_def, map_pow, norm_pow, he, Nat.cast_pow]
  rw [← Real.rpow_natCast_mul (by positivity), mul_comm _ (v / 2),
    Real.rpow_mul_natCast (by positivity)]
  exact pow_left_inj₀ (norm_nonneg _) (by positivity) hr.ne'

private lemma right_counts (hq : q % 4 = 1) (w : K) (hw : w ≠ 0)
    (y : (polyOpen (curveP w)).toScheme.finitePoints) (v : ℝ) :
    N (rightFactor w ι) y v ≤ convSquareWeightRank v := by
  rw [rightFactor, count_pull]
  exact (convSquare_generic_weights ι hq _ _ (avoids_one w hw y).2
    (point_ne_one (K := K) one_ne_zero _ (lift_ne (-1) neg_unit_ne 1)) v).le.trans
      (convSquare_stalk_weight_le ι hq v)

end Multiplicity

/-! ## Bounding the multiplicity of the boundary eigenvalue in a filtered sheaf -/

section Boundary

open Classical in
private lemma quota {v : ℝ} {r : ℕ} (hr : r ≤ convSquareWeightRank v)
    (ht : v = -1 → r < 4) {i : ℕ} (hi : i < r) (he : v - i = -4) : v = -4 := by
  unfold convSquareWeightRank at hr
  split at hr
  · rename_i h
    have : i = 3 := by exact_mod_cast (show (i : ℝ) = 3 by linarith)
    have := ht h
    omega
  split at hr
  · rcases ‹v = -2 ∨ v = -4› with h | h
    · have : i = 2 := by exact_mod_cast (show (i : ℝ) = 2 by linarith)
      omega
    exact h
  omega

variable {Y Z : Scheme.{0}} [Y.Over (pt K)] [Z.Over (pt K)]
  [LocallyOfFiniteType (Y ↘ pt K)] [LocallyOfFiniteType (Z ↘ pt K)]
  [SmoothOfRelativeDimension 1 (Z ↘ pt K)] [GeometricallyConnected (Z ↘ pt K)]
  [IsSeparated (Z ↘ pt K)] [QuasiCompact (Z ↘ pt K)]
  (j : Y ⟶ Z) [j.IsOver (pt K)] [IsOpenImmersion j] [QuasiCompact j]

local notation "N" => stalkWeightMultiplicity ι
local notation "rs" F:max x:max =>
  Polynomial.roots (LinearMap.charpoly (FrobeniusModule.frobeniusEnd (WeilSheaf.stalk F x)))
local notation "Bd" F:max => Functor.obj (directImage (k₀ := K) (l := 2) j) F
local notation "a₀" => (q : E)⁻¹ ^ 2

open Classical in
private lemma boundary_limit (hd : Dense (Set.range j.base)) (x : Z.finitePoints)
    (hx : x.val ∉ Set.range j.base) (hx₁ : (Z ↘ pt K).degreeOver x.val = 1)
    (y : Y.finitePoints) {F : WeilSheaf K 2 Y}
    (hf : (isLissePunctuallyPure ι).filtrationClosure F)
    (hb : ∀ v, N F y v ≤ convSquareWeightRank v) (ht : N F y (-1) < 4) :
    (rs (Bd F) x).count a₀ ≤ N F y (-4) := by
  induction hf with
  | of_isZero hz =>
    have hz' := (directImage (k₀ := K) (l := 2) j).map_isZero hz
    have := subsingleton_stalk_of_isZero hz' x
    refine (Multiset.count_le_card _ _).trans ?_
    rw [LinearMap.card_roots_charpoly, Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  | @of_mono T F i hm _ hi ih =>
    obtain ⟨hl, v, hp⟩ := hi
    simp only [stalkWeightMultiplicity, roots_add y i, Multiset.filter_add,
      Multiset.card_add] at hb ht ⊢
    have ha := Multiset.le_iff_count.mp (boundary_stalk_roots_le_add j x i) a₀
    rw [Multiset.count_add] at ha
    refine ha.trans (Nat.add_le_add (ih (fun t ↦ (Nat.le_add_right _ _).trans (hb t))
      (lt_of_le_of_lt (Nat.le_add_right _ _) ht)) ?_)
    by_cases h : a₀ ∈ rs (Bd (cokernel i)) x
    · obtain ⟨d, hd', hd'', he⟩ := boundary_stalk_weight_drop_lt_rank ι j hd hl hp x hx a₀
        ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
          (Polynomial.isRoot_of_mem_roots h)) y
      rw [Scheme.Hom.residueCard, hx₁, pow_one, Nat.card_eq_fintype_card, map_pow, map_inv₀,
        map_natCast, norm_pow, norm_inv, Complex.norm_natCast] at he
      have hq : (1 : ℝ) < q := by exact_mod_cast Fintype.one_lt_card
      have hdv : v - d = -4 := by
        apply (Real.strictMono_rpow_of_base_gt_one hq).injective
        dsimp only
        rw [← he, Real.rpow_neg (by positivity), Real.rpow_ofNat]
        ring
      have hr : N (cokernel i) y v = (cokernel i).finrankStalk y := by
        unfold stalkWeightMultiplicity
        rw [Multiset.filter_eq_self.mpr, LinearMap.card_roots_charpoly]
        exact fun b h' ↦ hp y b ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
          (Polynomial.isRoot_of_mem_roots h'))
      have hv : v = -4 := quota (r := (cokernel i).finrankStalk y)
        (hr.ge.trans ((Nat.le_add_left _ _).trans (hb v))) (fun hv ↦
          hr.ge.trans_lt (hv.symm ▸ lt_of_le_of_lt (Nat.le_add_left _ _) ht)) hd' hdv
      subst v
      refine (Multiset.count_le_card _ _).trans ?_
      rw [LinearMap.card_roots_charpoly]
      exact ((Nat.le_add_left _ _).trans hd'').trans_eq hr.symm
    rw [Multiset.count_eq_zero.mpr h]
    exact Nat.zero_le _

end Boundary

/-! ## From an eigenvalue of the coinvariants to a twisted morphism -/

section Pairing

omit [Fintype K]
variable [Finite K] {Y : Scheme.{0}} [Y.Over (pt K)] [LocallyOfFiniteType (Y ↘ pt K)]

omit [LocallyOfFiniteType (Y ↘ pt K)] in
open ProEtaleWeilSheaf in
private lemma pairing_iso (A F : WeilSheaf K 2 Y) (ha : A.IsLisse) (hf : F.IsLisse) :
    Nonempty (((A.tensorObj F ha).dual (ha.tensorObj hf)).obj ≅
      ProEtaleWeilSheaf.ihom K 2 Y F.obj (A.dual ha).obj) := by
  let I := ProEtaleWeilSheaf.adicConstant K 2 Y
  let e := (ihomFunctorIsoIhomFunctorCompIhomFunctor A.obj I F.obj ha).app I
  let d := ihomMapIsoLeft (ihomAdicConstantIso F.obj).symm I
  exact ⟨e ≪≫ ihomMapIsoRight A.obj d ≪≫ (ihomFunctorCompIhomFunctorIso A.obj F.obj).app I⟩

private lemma pairing_of_eigen [QuasiCompact (Y ↘ pt K)]
    (A F : WeilSheaf K 2 Y) (ha : A.IsLisse) (hf : F.IsLisse)
    (b : E)
    (hb : ((A.tensorObj F ha).geometricCoinvariants (ha.tensorObj hf)).frobeniusEnd.HasEigenvalue
      b) :
    ∃ c : Eˣ, (c : E) = b ∧ ∃ f : F ⟶ (A.dual ha).constantTwist c, f ≠ 0 := by
  let T := (A.tensorObj F ha).dual (ha.tensorObj hf)
  have he := FrobeniusModule.hasEigenvalue_inv_of_hasEigenvalue_dual
    (M := T.globalSections) hb
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
  let c := Units.mk0 _ (FrobeniusModule.ne_zero_of_hasEigenvalue he)
  let g := homOfGlobalSection T c v hv.1
  have hg : g ≠ 0 := homOfGlobalSection_ne_zero T c v hv.1 hv.2
  obtain ⟨e⟩ := pairing_iso A F ha hf
  have hn : g.hom ≫ e.hom ≠ 0 := fun hz ↦ hg (ObjectProperty.hom_ext _
    ((cancel_mono e.hom).mp (hz.trans zero_comp.symm)))
  exact ⟨c⁻¹, inv_inv b, twisted_hom F (A.dual ha) c _ hn⟩

omit [LocallyOfFiniteType (Y ↘ pt K)] in
private lemma twist_lower {A : WeilSheaf K 2 Y} (ha : A.IsLisse)
    (hw : A.HasWeightsAtMost ι (-1)) (c : Eˣ)
    (hc : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖ι c‖)
    (x : Y.finitePoints) {b : E}
    (hb : (((A.dual ha).constantTwist c).stalk x).frobeniusEnd.HasEigenvalue b) :
    (((Y ↘ pt K).residueCard x.val : ℝ) ^ (-1 : ℝ)) < ‖ι b‖ := by
  let d := (Y ↘ pt K).degreeOver x.val
  have hd : 0 < d := Nat.pos_of_ne_zero ((Y ↘ pt K).degreeOver_ne_zero x.property)
  let Q := ((Y ↘ pt K).residueCard x.val : ℝ)
  have hp : 1 < Q := by
    unfold Q
    exact_mod_cast one_lt_residueCard (k₀ := K) x
  obtain ⟨e⟩ := (A.dual ha).nonempty_equiv_stalk_constantTwist c x
  obtain ⟨u⟩ := nonempty_equiv_stalk_dual ha x
  have hn : (c : E) ^ d ≠ 0 := pow_ne_zero _ c.ne_zero
  let a := b / (c : E) ^ d
  have he : (c : E) ^ d * a = b := mul_div_cancel₀ _ hn
  have hv := (FrobeniusModule.hasEigenvalue_frobeniusEnd_rescale_iff hn a).mp
    (he.symm ▸ e.hasEigenvalue hb)
  have h := hw x _ (FrobeniusModule.hasEigenvalue_inv_of_hasEigenvalue_dual (u.hasEigenvalue hv))
  change ‖ι a⁻¹‖ ≤ Q ^ ((-1 : ℝ) / 2) at h
  rw [map_inv₀, norm_inv, neg_div, Real.rpow_neg (by positivity)] at h
  have hn' : 0 < ‖ι a‖ :=
    norm_pos_iff.mpr ((_root_.map_ne_zero _).mpr (FrobeniusModule.ne_zero_of_hasEigenvalue hv))
  have h' := (inv_le_inv₀ hn' (by positivity)).mp h
  have hu : Q ^ ((-3 : ℝ) / 2) < ‖ι c‖ ^ d := by
    have hQ : Q = (Nat.card K : ℝ) ^ d := by simp [Q, Scheme.Hom.residueCard, d]
    rw [hQ, ← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast
      (by positivity)]
    exact pow_lt_pow_left₀ hc (by positivity) hd.ne'
  change Q ^ (-1 : ℝ) < _
  rw [← he, map_mul, map_pow, norm_mul, norm_pow]
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hu h'
    (by positivity) (by positivity))
  rw [← Real.rpow_add (by positivity)]
  norm_num

private lemma pull_dual {Z : Scheme.{0}} [Z.Over (pt K)] [LocallyOfFiniteType (Z ↘ pt K)]
    (j : Y ⟶ Z) [j.IsOver (pt K)]
    (A : WeilSheaf K 2 Z) (ha : A.IsLisse) (F : WeilSheaf K 2 Y) (hf : F.IsLisse)
    (e : (upperStar j).obj A ≅ F) :
    Nonempty ((upperStar j).obj (A.dual ha) ≅ F.dual hf) :=
  ⟨(upperStarDualIso j A ha).symm ≪≫ dualIsoOfIso e (ha.upperStar j) hf⟩

omit [LocallyOfFiniteType (Y ↘ pt K)] in
private lemma twist_iso {A F : WeilSheaf K 2 Y} (e : A ≅ F) (c : Eˣ) :
    Nonempty (A.constantTwist c ≅ F.constantTwist c) :=
  ⟨constantTwistIsoConstantTwistEquivalenceObj _ c ≪≫
    (constantTwistEquivalence c).functor.mapIso e ≪≫
    (constantTwistIsoConstantTwistEquivalenceObj _ c).symm⟩

omit [LocallyOfFiniteType (Y ↘ pt K)] in
private lemma pull_twist {Z : Scheme.{0}} [Z.Over (pt K)] [LocallyOfFiniteType (Z ↘ pt K)]
    (j : Y ⟶ Z) [j.IsOver (pt K)] (M : WeilSheaf K 2 Z) (c : Eˣ) :
    Nonempty ((upperStar j).obj (M.constantTwist c) ≅
      ((upperStar j).obj M).constantTwist c) := by
  exact ⟨ObjectProperty.isoMk _ ((ProEtaleWeilSheaf.upperStar K 2 j).mapIso
    (constantTwistObjIso M c) ≪≫
    (ProEtaleWeilSheaf.constantTwistCompUpperStarIso K 2 j c).app M.obj ≪≫
    (constantTwistObjIso ((upperStar j).obj M) c).symm)⟩

end Pairing

private lemma coimage_mono {C : Type*} [Category* C] [Abelian C] {X Y : C} (f : X ⟶ Y) :
    Mono (Abelian.factorThruCoimage f) := inferInstance

/-! ## The kernel loses a dimension of weight $-1$ -/

section Kernel

local notation "N" => stalkWeightMultiplicity ι
local notation "rs" F:max x:max =>
  Polynomial.roots (LinearMap.charpoly (FrobeniusModule.frobeniusEnd (WeilSheaf.stalk F x)))
local notation "a₀" => (q : E)⁻¹ ^ 2

variable {Y Z : Scheme.{0}} [Y.Over (pt K)] [Z.Over (pt K)]
  [LocallyOfFiniteType (Y ↘ pt K)] [LocallyOfFiniteType (Z ↘ pt K)]

omit [Fintype K] in
private lemma lose_one [Finite K] [IrreducibleSpace (Y ↘ pt K).geometricFiber]
    {A F : WeilSheaf K 2 Y} (ha : A.IsLisse) (hf : F.IsLisse)
    (hw : A.HasWeightsAtMost ι (-1)) {c : Eˣ}
    (hc : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖ι c‖)
    (f : F ⟶ (A.dual ha).constantTwist c) (hn : f ≠ 0) (y : Y.finitePoints)
    (hb : ∀ v, N F y v ≤ convSquareWeightRank v) :
    (∀ v, N (kernel f) y v ≤ convSquareWeightRank v) ∧ N (kernel f) y (-1) < 4 := by
  have hl := hf.kernel (isLisse_constantTwist.mpr ha.dual) f
  have hz : ¬ IsZero (Abelian.coimage f) := by
    intro h
    apply hn
    rw [← Abelian.coimage.fac f, h.eq_of_src (Abelian.factorThruCoimage f) 0, Limits.comp_zero]
  have := (hl.cokernel hf (kernel.ι f)).nontrivial_stalk hz y
  obtain ⟨b, he⟩ := Module.End.exists_eigenvalue ((Abelian.coimage f).stalk y).frobeniusEnd
  have hm : b ∈ rs (Abelian.coimage f) y :=
    (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp he)
  have : Mono (Abelian.factorThruCoimage f) := coimage_mono f
  have ht := Multiset.mem_of_le (roots_mono y (Abelian.factorThruCoimage f)) hm
  have hu := twist_lower ι ha hw c hc y
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr (Polynomial.isRoot_of_mem_roots ht))
  have add (v : ℝ) : N F y v = N (kernel f) y v + N (Abelian.coimage f) y v := by
    simp only [stalkWeightMultiplicity, roots_add y (kernel.ι f), Multiset.filter_add,
      Multiset.card_add]
  simp only [add] at hb
  refine ⟨fun v ↦ (Nat.le_add_right _ _).trans (hb v), ?_⟩
  let Q := ((Y ↘ pt K).residueCard y.val : ℝ)
  have hp : 1 < Q := by
    unfold Q
    exact_mod_cast one_lt_residueCard (k₀ := K) y
  let v := 2 * Real.log (‖ι b‖) / Real.log Q
  have hv : ‖ι b‖ = Q ^ (v / 2) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < Q)]
    have hl' := Real.log_pos hp
    rw [show Real.log Q * (v / 2) = Real.log ‖ι b‖ by unfold v; field_simp,
      Real.exp_log (lt_trans (by positivity) hu)]
  have hv' : -1 < v / 2 := (Real.strictMono_rpow_of_base_gt_one hp).lt_iff_lt.mp
    (hu.trans_eq hv)
  have hpos : 0 < N (Abelian.coimage f) y v :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨b, Multiset.mem_filter.mpr ⟨hm, hv⟩⟩
  have h := hb v
  unfold convSquareWeightRank at h
  split at h
  · rw [‹v = -1›] at h hpos
    omega
  split at h
  · rcases ‹v = -2 ∨ v = -4› with h | h <;> linarith
  omega

variable [SmoothOfRelativeDimension 1 (Z ↘ pt K)] [QuasiCompact (Z ↘ pt K)]
  (j : Y ⟶ Z) [j.IsOver (pt K)] [IsOpenImmersion j] [QuasiCompact j]

local notation "Bd" F:max => Functor.obj (directImage (k₀ := K) (l := 2) j) F

omit [Fintype K] [LocallyOfFiniteType (Y ↘ pt K)] in
private lemma boundary_inclusion [Finite K] (hd : Dense (Set.range j.base))
    (A : WeilSheaf K 2 Z) (hc : Clean A) (x : Z.finitePoints)
    {F : WeilSheaf K 2 Y} (e : (upperStar j).obj A ≅ F) :
    rs A x ≤ rs (Bd F) x := by
  let adj := upperStarLowerStarAdjunction (k₀ := K) (l := 2) j
  let f := adj.unit.app A
  have : Mono ((upperStar j).map f) := mono_unit_map adj A
  have : Mono f := Preadditive.mono_of_isZero_kernel _ (hc _ (kernel.ι f) inferInstance
    (support_finite_of_isZero_upperStar_of_dense j hd _
      ((isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (upperStar j) f))))
  have h : rs A x ≤ rs (Bd F) x :=
    roots_mono x (f ≫ ((directImage j).mapIso e).hom)
  exact h

omit [LocallyOfFiniteType (Y ↘ pt K)] [QuasiCompact (Z ↘ pt K)]
  [SmoothOfRelativeDimension 1 (Z ↘ pt K)] [Fintype K] in
private lemma clean_pull [Finite K] (s : Z ⟶ G) [s.IsOver (pt K)] [Etale s]
    (M : WeilSheaf K 2 G) (hu : Clean M) : Clean ((upperStar s).obj M) := by
  let A := (upperStar s).obj M
  exact clean_congr (adicConstantTensorObjIso A).symm
    (clean_tensor s _ (isLisse_adicConstant K 2 Z) _ hu)

omit [Fintype K] [LocallyOfFiniteType (Y ↘ pt K)] [QuasiCompact (Z ↘ pt K)]
  [SmoothOfRelativeDimension 1 (Z ↘ pt K)] [LocallyOfFiniteType (Z ↘ pt K)] in
private lemma roots_pull [Finite K] (s : Z ⟶ G) [s.IsOver (pt K)] (x : Z.finitePoints)
    (hx : imagePt s x = idPt) (hx₁ : (Z ↘ pt K).degreeOver x.val = 1)
    (M : WeilSheaf K 2 G) : rs ((upperStar s).obj M) x = rs M idPt := by
  obtain ⟨u⟩ := nonempty_equiv_stalk_upperStar s M x idPt
    (congrArg Subtype.val hx) (hx₁.trans degree_one.symm)
  rw [← u.charpoly_frobeniusEnd]

omit [LocallyOfFiniteType (Y ↘ pt K)] in
open Classical in
private lemma boundary_source (M : WeilSheaf K 2 G) (hu : Clean M)
    (h₃ : 3 ≤ (rs M idPt).count a₀) (hd : Dense (Set.range j.base))
    (s : Z ⟶ G) [s.IsOver (pt K)] [Etale s] (x : Z.finitePoints)
    (hx : imagePt s x = idPt) (hx₁ : (Z ↘ pt K).degreeOver x.val = 1)
    {F : WeilSheaf K 2 Y} (e : (upperStar j).obj ((upperStar s).obj M) ≅ F) :
    3 ≤ (rs (Bd F) x).count a₀ := by
  have h := boundary_inclusion j hd _ (clean_pull s _ hu) x e
  rw [roots_pull s x hx hx₁] at h
  refine le_trans ?_ (Multiset.le_iff_count.mp h _)
  exact h₃

omit [LocallyOfFiniteType (Y ↘ pt K)] [QuasiCompact (Z ↘ pt K)] in
open Classical in
private lemma boundary_target (hd : Dense (Set.range j.base)) (x : Z.finitePoints)
    (hx₁ : (Z ↘ pt K).degreeOver x.val = 1)
    {A : WeilSheaf K 2 Z} (ha : A.IsLisse) (hw : A.HasWeightsAtMost ι (-1))
    {c : Eˣ} (hc : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖ι c‖)
    {T : WeilSheaf K 2 Y} (m : T ⟶ (upperStar j).obj ((A.dual ha).constantTwist c))
    [Mono m] : (rs (Bd T) x).count a₀ = 0 := by
  have hl : ((A.dual ha).constantTwist c).IsLisse := isLisse_constantTwist.mpr ha.dual
  obtain ⟨e⟩ := hl.nonempty_iso_directImage_upperStar j hd
  have : (lowerStar (k₀ := K) (l := 2) j).IsRightAdjoint :=
    (upperStarLowerStarAdjunction j).isRightAdjoint
  have h := roots_mono x ((lowerStar j).map m ≫ e.inv)
  apply Multiset.count_eq_zero.mpr
  intro hm
  have hi := twist_lower ι ha hw c hc x (b := a₀)
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      (Polynomial.isRoot_of_mem_roots (Multiset.mem_of_le h hm)))
  rw [Scheme.Hom.residueCard, hx₁, pow_one, Nat.card_eq_fintype_card, Real.rpow_neg_one,
    map_pow, map_inv₀, map_natCast, norm_pow, norm_inv, Complex.norm_natCast] at hi
  have hq : (1 : ℝ) < q := by exact_mod_cast Fintype.one_lt_card
  exact hi.not_ge (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hq.le) (by decide))

variable {X₀ : Scheme.{0}} [X₀.Over (pt K)] [LocallyOfFiniteType (X₀ ↘ pt K)]
  (k : Y ⟶ X₀) [k.IsOver (pt K)]

omit [Fintype K] [IsOpenImmersion j] [QuasiCompact j] [SmoothOfRelativeDimension 1 (Z ↘ pt K)]
  [QuasiCompact (Z ↘ pt K)] in
private lemma target_map [Finite K] {L : WeilSheaf K 2 Z} (hl : L.IsLisse)
    {A F : WeilSheaf K 2 X₀} (ha : A.IsLisse) (c : Eˣ)
    (e : (upperStar j).obj L ≅ (upperStar k).obj A)
    (f : F ⟶ (A.dual ha).constantTwist c) :
    ∃ m : cokernel ((upperStar k).map (kernel.ι f)) ⟶
      (upperStar j).obj ((L.dual hl).constantTwist c), Mono m := by
  obtain ⟨d₁⟩ := pull_dual j L hl _ (ha.upperStar k) e
  obtain ⟨d₂⟩ := pull_dual k A ha _ (ha.upperStar k) (Iso.refl _)
  obtain ⟨t⟩ := twist_iso (d₂ ≪≫ d₁.symm) c
  obtain ⟨a⟩ := pull_twist k (A.dual ha) c
  obtain ⟨b⟩ := pull_twist j (L.dual hl) c
  have : Mono (Abelian.factorThruCoimage f) := coimage_mono f
  refine ⟨(PreservesCokernel.iso (upperStar k) (kernel.ι f)).inv ≫
    (upperStar k).map (Abelian.factorThruCoimage f) ≫ a.hom ≫ t.hom ≫ b.inv, ?_⟩
  infer_instance

variable [GeometricallyConnected (Z ↘ pt K)] [IsSeparated (Z ↘ pt K)]

open Classical in
private lemma no_pairing [IrreducibleSpace (X₀ ↘ pt K).geometricFiber]
    (M : WeilSheaf K 2 G) (hM : Clean M) (h₃M : 3 ≤ (rs M idPt).count a₀)
    (hd : Dense (Set.range j.base)) (s : Z ⟶ G) [s.IsOver (pt K)]
    [Etale s] (x : Z.finitePoints) (hx : imagePt s x = idPt)
    (hx₁ : (Z ↘ pt K).degreeOver x.val = 1) (hx' : x.val ∉ Set.range j.base)
    {L : WeilSheaf K 2 Z} (hl : L.IsLisse) (hwl : L.HasWeightsAtMost ι (-1))
    {A F : WeilSheaf K 2 X₀} (ha : A.IsLisse) (hf : F.IsLisse)
    (hw : A.HasWeightsAtMost ι (-1)) (hb : ∀ y v, N F y v ≤ convSquareWeightRank v)
    (e : (upperStar j).obj L ≅ (upperStar k).obj A)
    (u : (upperStar j).obj ((upperStar s).obj M) ≅ (upperStar k).obj F)
    {c : Eˣ} (hc : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖ι c‖)
    (f : F ⟶ (A.dual ha).constantTwist c) (hn : f ≠ 0)
    (y : Y.finitePoints) (hfil : (isLissePunctuallyPure ι).filtrationClosure
      ((upperStar k).obj (kernel f))) : False := by
  obtain ⟨h₁, h₂⟩ := lose_one ι ha hf hw hc f hn
    ⟨k.base y.val, k.map_mem_finitePoints y.property⟩ (hb _)
  have h₃ := boundary_limit ι j hd x hx' hx₁ y hfil (by
    intro v
    rw [count_pull]
    exact h₁ v) (by rw [count_pull]; exact h₂)
  rw [count_pull] at h₃
  have h₄ : (rs (Bd ((upperStar k).obj (kernel f))) x).count a₀ ≤ 2 :=
    h₃.trans ((h₁ (-4)).trans (by norm_num [convSquareWeightRank]))
  obtain ⟨m, hm⟩ := target_map j k hl ha c e f
  have ht := boundary_target ι j hd x hx₁ hl hwl hc m
  have hs := boundary_source j M hM h₃M hd s x hx hx₁ u
  have h := Multiset.le_iff_count.mp
    (boundary_stalk_roots_le_add j x ((upperStar k).map (kernel.ι f))) a₀
  rw [Multiset.count_add, ht, add_zero] at h
  exact (by decide : ¬ 3 ≤ 2) (hs.trans (h.trans h₄))

end Kernel

/-! ## Extending one factor across the puncture at two -/

section Chart

variable (w : K)

-- The original curve stays unchanged. This auxiliary chart contains two and omits
-- the critical point of v, the zeros of v and the points where u is zero or one.
private def chartP := X * conicV (C w) X * (2 * C w * X - 1) * (X - 1)
local notation "W" => polyOpen (chartP w)
local notation "D" => polyOpen (curveP w)
local notation "v₀" => conicV (C w) X

omit [Fintype K] [Fact (ringChar K ≠ 2)]

private lemma chart_units :
    IsUnit ((W).ι.appTop (polySection (X : K[X]))) ∧
    IsUnit ((W).ι.appTop (polySection v₀)) ∧
    IsUnit ((W).ι.appTop (polySection (X - 1 : K[X]))) := by
  have h := isUnit_polySection (W) (chartP w) le_rfl
  unfold chartP polySection at *
  rw [eval₂_mul, eval₂_mul, eval₂_mul, map_mul, map_mul, map_mul] at h
  have h' := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)
  exact ⟨isUnit_of_mul_isUnit_left h', isUnit_of_mul_isUnit_right h',
    isUnit_of_mul_isUnit_right h⟩

private def Vmap : (W).toScheme ⟶ G :=
  gmOfUnitPoly (W) _ (chart_units w).2.1

private def Umap (hw : w ≠ 0) : (W).toScheme ⟶ G :=
  gmOfUnit K (((W).ι.appTop (polySection (C w * X ^ 2))) *
    ↑(chart_units w).2.1.unit⁻¹) (by
      apply IsUnit.mul _ (Units.isUnit _)
      have hc := (isUnit_iff_ne_zero.mpr hw).map
        (((affineLine K ↘ pt K).appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom))
      rw [polySection, eval₂_mul, eval₂_C, eval₂_pow, map_mul, map_pow]
      exact (hc.map (W).ι.appTop.hom).mul ((chart_units w).1.pow 2))

private instance : (Vmap w).IsOver (pt K) := by unfold Vmap; infer_instance
private instance (hw : w ≠ 0) : (Umap w hw).IsOver (pt K) := by unfold Umap; infer_instance

private lemma Umap_off [Finite K] [Fact (ringChar K ≠ 2)] (hw : w ≠ 0)
    (y : (W).toScheme.finitePoints) : imagePt (Umap w hw) y ≠ idPt := by
  apply avoid
  intro n _ x h
  let t := lineValue (W) x
  let a := algebraMap K (galoisExtension K n) w
  have ht : t * conicV a t * (2 * a * t - 1) * (t - 1) ≠ 0 := by
    simpa [chartP, conicV, t, lineValue_eq, a, map_ofNat] using
      (polyOpenPointsEquiv (chartP w) (galoisExtension K n) x).property
  have hc : (gmPointsEquiv K _ ((Umap w hw).mapFieldPoints _ x)).val *
      (gmPointsEquiv K _ ((Vmap w).mapFieldPoints _ x)).val = a * t ^ 2 := by
    rw [gmPointsEquiv_val, gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe,
      Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, CommRingCat.comp_apply, Umap, Vmap, gmOfUnitPoly,
      gmOfUnit_coord, gmOfUnit_coord, ← map_mul, ← map_mul, mul_assoc,
      IsUnit.val_inv_mul, mul_one]
    exact (eval_polySection (C w * X ^ 2) (galoisExtension K n) ((W).ι.mapFieldPoints _ x)).trans
      (by simp [t, a, lineValue])
  unfold Vmap at hc
  rw [gmOfUnitPoly_value, h, Units.val_one, one_mul] at hc
  have he : conicV a t = a * t ^ 2 := by simpa [a, t, conicV, map_ofNat] using hc
  exact ht (by rw [show 2 * a * t - 1 = 0 by unfold conicV at he; linear_combination -he,
    mul_zero, zero_mul])

private lemma Vmap_etale [Fact (ringChar K ≠ 2)] (hw : w ≠ 0) : Etale (Vmap w) := by
  let s := gmOfUnitPoly (W) _ (chart_units w).2.2
  have h : s ≫ (gmOpen K).ι = (W).ι ≫ affineLine.translation K (-1) := by
    refine AffineSpace.hom_ext (by simp only [comp_over]) fun _ ↦ ?_
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply]
    change s.appTop (gmCoord K) = _
    rw [affineLine.translation, AffineSpace.translation_appTop_coord]
    unfold s gmOfUnitPoly
    rw [gmOfUnit_coord, polySection, eval₂_sub, eval₂_X, eval₂_one,
      map_neg, map_one, map_neg, map_one, sub_eq_add_neg]
  have ht (c : K) : IsIso (affineLine.translation K c) :=
    inferInstanceAs (IsIso (affineLine.translationIso K c).hom)
  have : IsOpenImmersion (s ≫ (gmOpen K).ι) := by rw [h]; infer_instance
  have : IsOpenImmersion s := IsOpenImmersion.of_comp s (gmOpen K).ι
  have : IsIso (affineLine.smul K w) :=
    ⟨affineLine.smul K w⁻¹, by rw [← affineLine.smul_mul, mul_inv_cancel₀ hw,
      affineLine.smul_one], by rw [← affineLine.smul_mul, inv_mul_cancel₀ hw,
      affineLine.smul_one]⟩
  let p := gmSq K ≫ (gmOpen K).ι ≫ affineLine.smul K w ≫ affineLine.translation K (1 - w)
  have he : Vmap w ≫ (gmOpen K).ι = s ≫ p := by
    refine AffineSpace.hom_ext (by simp only [p, comp_over]) fun _ ↦ ?_
    have hc :
        p.appTop (AffineSpace.coord (pt K) PUnit.unit) =
          (gmScheme K ↘ pt K).appTop ((Scheme.ΓSpecIso (.of K)).inv.hom w) *
            gmCoord K ^ 2 +
          (gmScheme K ↘ pt K).appTop ((Scheme.ΓSpecIso (.of K)).inv.hom (1 - w)) := by
      unfold p affineLine.smul affineLine.translation
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.translation_appTop_coord, AffineSpace.smul_appTop_coord, map_add, map_mul]
      rw [← CommRingCat.comp_apply (𝔸(PUnit; pt K) ↘ pt K).appTop
        (AffineSpace.smul PUnit (pt K) ((Scheme.ΓSpecIso (.of K)).inv.hom w)).appTop,
        ← Scheme.Hom.comp_appTop, AffineSpace.smul_over]
      have hbase (u : Γ(pt K, ⊤)) :
          (gmSq K).appTop ((gmOpen K).ι.appTop ((affineLine K ↘ pt K).appTop u)) =
            (gmScheme K ↘ pt K).appTop u := by
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
          ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
          comp_over, comp_over]
      rw [hbase, hbase]
      change _ * (gmSq K).appTop (gmCoord K) + _ = _
      rw [gmSq_coord]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, hc, map_add, map_mul, map_pow]
    change (Vmap w).appTop (gmCoord K) = _
    simp only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, comp_over]
    simp only [s, Vmap, gmOfUnitPoly, gmOfUnit_coord, polySection, conicV, eval₂_sub,
      eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_ofNat, eval₂_one,
      RingHom.comp_apply, map_add, map_sub, map_one, map_mul, map_ofNat, map_pow]
    rw [← comp_over (W).ι (pt K), Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    ring
  have : Etale (Vmap w ≫ (gmOpen K).ι) := by rw [he]; unfold p; infer_instance
  exact Etale.of_comp _ (gmOpen K).ι

private lemma chart_point [Finite K] [Fact (ringChar K ≠ 2)] (he : 4 * w ≠ 1) :
    ∃ x : (W).toScheme.finitePoints, imagePt (Vmap w) x = idPt ∧
      ((W).toScheme ↘ pt K).degreeOver x.val = 1 := by
  let L := galoisExtension K 1
  let e := polyOpenPointsEquiv (chartP w) L
  have h₂ : (2 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap K L) 2]
    exact (_root_.map_ne_zero _).mpr (Ring.two_ne_zero Fact.out)
  have hv : conicV (algebraMap K L w) 2 = 1 := by unfold conicV; ring
  have hm : aeval (2 : L) (chartP w) ≠ 0 := by
    have hn := (_root_.map_ne_zero (algebraMap K L)).mpr (sub_ne_zero.mpr he)
    rw [map_sub, map_mul, map_ofNat, map_one] at hn
    simp only [chartP, conicV, map_mul, map_sub, map_add, aeval_X, map_one, map_ofNat,
      aeval_C, map_pow]
    unfold conicV at hv
    rw [hv, show (2 : L) * algebraMap K L w * 2 = 4 * algebraMap K L w by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ one_ne_zero) hn) (by norm_num)
  let z := e.symm ⟨2, hm⟩
  have ht : lineValue (W) z = 2 := congrArg Subtype.val (e.apply_symm_apply _)
  have h : (Vmap w).mapFieldPoints L z = gmBasePoint K 1 := by
    apply (gmPointsEquiv K L).injective
    apply Units.ext
    unfold Vmap
    rw [gmOfUnitPoly_value, ht, gmBasePoint, gmPoint, Equiv.apply_symm_apply, map_one,
      Units.val_one]
    simpa [conicV, map_ofNat] using hv
  exact ⟨finitePointOfFieldPoint z, congrArg finitePointOfFieldPoint h,
    Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd z)⟩

private lemma maps_agree (hw : w ≠ 0) {Y : Scheme.{0}} [Y.Over (pt K)]
    (j : Y ⟶ (W).toScheme) [j.IsOver (pt K)] (k : Y ⟶ (D).toScheme) [k.IsOver (pt K)]
    (h : j ≫ (W).ι = k ≫ (D).ι) :
    j ≫ Umap w hw = k ≫ curveU w hw ∧ j ≫ Vmap w = k ≫ curveV w := by
  have sec (P : K[X]) : j.appTop ((W).ι.appTop (polySection P)) =
      k.appTop ((D).ι.appTop (polySection P)) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply]
  constructor
  · apply gm_ext K (by simp only [comp_over])
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, Umap, curveU, gmOfUnit_coord, gmOfUnit_coord]
    apply (((coord_units w).2.map k.appTop.hom).mul_left_inj).mp
    change _ * k.appTop ((D).ι.appTop (polySection v₀)) = _ *
      k.appTop ((D).ι.appTop (polySection v₀))
    have aux : ∀ a b, k.appTop a * k.appTop b = k.appTop (a * b) :=
      fun a b ↦ (map_mul k.appTop.hom a b).symm
    rw [aux, mul_assoc, IsUnit.val_inv_mul, mul_one, ← sec,
      ← map_mul, mul_assoc, IsUnit.val_inv_mul, mul_one, sec]
  apply gm_ext K (by simp only [comp_over])
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, Vmap, curveV, gmOfUnitPoly, gmOfUnitPoly,
    gmOfUnit_coord, gmOfUnit_coord]
  exact sec _

private lemma pull_compare [Finite K] [Fact (ringChar K ≠ 2)]
    {Y Z X₀ : Scheme.{0}} [Y.Over (pt K)] [Z.Over (pt K)] [X₀.Over (pt K)]
    (j : Y ⟶ Z) [j.IsOver (pt K)] (k : Y ⟶ X₀) [k.IsOver (pt K)]
    (s : Z ⟶ G) [s.IsOver (pt K)] (t : X₀ ⟶ G) [t.IsOver (pt K)]
    (h : j ≫ s = k ≫ t) (M : WeilSheaf K 2 G) :
    Nonempty ((upperStar j).obj ((upperStar s).obj M) ≅
      (upperStar k).obj ((upperStar t).obj M)) := by
  obtain ⟨u⟩ := nonempty_iso_upperStar_obj_upperStar_obj j s (k ≫ t) h M
  obtain ⟨v⟩ := nonempty_iso_upperStar_obj_upperStar_obj k t (k ≫ t) rfl M
  exact ⟨u ≪≫ v.symm⟩

end Chart

/-! ## Specialization to the two coordinates on the conic -/

section Conic

variable (w : K)
local notation "W" => polyOpen (chartP w)
local notation "D" => polyOpen (curveP w)
local notation "U" => Scheme.Opens.toScheme (D)
local notation "Z" => Scheme.Opens.toScheme (W)

section Comparison

variable {Y X₀ Z₀ : Scheme.{0}} [Y.Over (pt K)] [Z₀.Over (pt K)] [X₀.Over (pt K)]
  [LocallyOfFiniteType (Y ↘ pt K)] [LocallyOfFiniteType (Z₀ ↘ pt K)]
  [LocallyOfFiniteType (X₀ ↘ pt K)] [IrreducibleSpace (X₀ ↘ pt K).geometricFiber]
  [SmoothOfRelativeDimension 1 (Z₀ ↘ pt K)] [GeometricallyConnected (Z₀ ↘ pt K)]
  [IsSeparated (Z₀ ↘ pt K)] [QuasiCompact (Z₀ ↘ pt K)] [CompactSpace Z₀]
  (j : Y ⟶ Z₀) [j.IsOver (pt K)] [IsOpenImmersion j] [QuasiCompact j]
  (k : Y ⟶ X₀) [k.IsOver (pt K)]

open Classical in
private lemma compare_maps (hd : Dense (Set.range j.base))
    (s t : Z₀ ⟶ G) [s.IsOver (pt K)] [t.IsOver (pt K)] [Etale s]
    (a b : X₀ ⟶ G) [a.IsOver (pt K)] [b.IsOver (pt K)]
    (hu : j ≫ t = k ≫ a) (hv : j ≫ s = k ≫ b)
    (off : ∀ z, imagePt t z ≠ idPt) (x : Z₀.finitePoints)
    (hx : imagePt s x = idPt) (hx₁ : (Z₀ ↘ pt K).degreeOver x.val = 1)
    (hx' : x.val ∉ Set.range j.base)
    (M : WeilSheaf K 2 G)
    (ht : M.IsMixedOfWeightsAtMost ι (-1)) (hm₀ : Clean M)
    (hr : ∀ x, x ≠ idPt → M.finrankStalk x = 8)
    (hm₃ : 3 ≤ ((M.stalk idPt).frobeniusEnd.charpoly.roots).count ((q : E)⁻¹ ^ 2))
    {A F : WeilSheaf K 2 X₀} {R S : WeilSheaf K 2 G ⥤ WeilSheaf K 2 X₀}
    (ea : R.obj M = A) (eb : S.obj M = F)
    (hb : ∀ y v, stalkWeightMultiplicity ι F y v ≤ convSquareWeightRank v)
    (ha : A.IsLisse) (hf : F.IsLisse)
    {c : Eˣ} (hc : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖ι c‖)
    (f : F ⟶ (A.dual ha).constantTwist c) (hn : f ≠ 0)
    {T : WeilSheaf K 2 X₀ ⥤ WeilSheaf K 2 Y}
    (y : Y.finitePoints) (hfil : (isLissePunctuallyPure ι).filtrationClosure
      (T.obj (kernel f))) (hT : upperStar k = T) (hR : upperStar a = R)
    (hS : upperStar b = S) : False := by
  subst T R S A F
  obtain ⟨e⟩ := pull_compare j k _ _ hu M
  obtain ⟨u⟩ := pull_compare j k _ _ hv M
  have hl := lisse_generic M hm₀ hr t off
  exact no_pairing ι j k M hm₀ hm₃ hd s x hx hx₁ hx' hl (ht.hasWeightsAtMost.upperStar t)
    ha hf (ht.hasWeightsAtMost.upperStar a) hb e u hc f hn y hfil

end Comparison

open Classical in
private lemma conic_no_pairing [IrreducibleSpace (U ↘ pt K).geometricFiber]
    (hw : w ≠ 0) (he : 4 * w ≠ 1) (M : WeilSheaf K 2 G)
    (ht : M.IsMixedOfWeightsAtMost ι (-1)) (hm₀ : Clean M)
    (hr : ∀ x, x ≠ idPt → M.finrankStalk x = 8)
    (hm₃ : 3 ≤ ((M.stalk idPt).frobeniusEnd.charpoly.roots).count ((q : E)⁻¹ ^ 2))
    {A F : WeilSheaf K 2 U}
    {R S : WeilSheaf K 2 G ⥤ WeilSheaf K 2 U}
    (ea : R.obj M = A) (eb : S.obj M = F)
    (er : upperStar (curveU w hw) = R) (es : upperStar (curveV w) = S)
    (hmix : F.IsMixedOfWeightsAtMost ι (-1))
    (hb : ∀ y v, stalkWeightMultiplicity ι F y v ≤ convSquareWeightRank v)
    (ha : A.IsLisse) (hf : F.IsLisse)
    {c : Eˣ} (hc : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖ι c‖)
    (f : F ⟶ (A.dual ha).constantTwist c)
    (hn : f ≠ 0) : False := by
  have h₀ := curveP_ne w (Ring.two_ne_zero Fact.out)
  have := nonempty_polyOpen _ h₀
  have := geometricallyConnected_polyOpen _ h₀
  have : IsNoetherian U := isNoetherian_of_locallyOfFiniteType (U ↘ pt K)
  have : ConnectedSpace U := GeometricallyConnected.connectedSpace_of_subsingleton (U ↘ pt K)
  have : Smooth (U ↘ pt K) := SmoothOfRelativeDimension.smooth 1 _
  have := IsRegular.of_smooth (U ↘ pt K)
  have : AlgebraicGeometry.IsIntegral U := IsRegular.isIntegral _
  have hm := (hmix.of_mono (kernel.ι f)).isMixed
  obtain ⟨O, ho, hfil⟩ := hm.exists_opens_filtrationClosure_isLissePunctuallyPure
  obtain ⟨x, hx, hx₁⟩ := chart_point w he
  have : Nonempty Z := ⟨x.val⟩
  have : GeometricallyConnected (Z ↘ pt K) :=
    AffineSpace.geometricallyConnected_of_isOpenImmersion (W).ι
  have : IsNoetherian Z := isNoetherian_of_locallyOfFiniteType (Z ↘ pt K)
  let V := O ⊓ ((D).ι ⁻¹ᵁ (W))
  have : Nonempty V.toScheme := by
    have hd := (W).isOpen.dense (show Set.Nonempty (W : Set (affineLine K)) from
      ⟨x.val.val, x.val.property⟩)
    have hopen := (D).ι.isOpenEmbedding.isOpenMap _ O.isOpen
    obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := hd.inter_open_nonempty _ hopen (ho.image (D).ι.base)
    exact ⟨⟨p, hp, h⟩⟩
  let k := V.ι
  let j := IsOpenImmersion.lift (W).ι (k ≫ (D).ι) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    exact p.property.2)
  have h : j ≫ (W).ι = k ≫ (D).ι := IsOpenImmersion.lift_fac _ _ _
  have : j.IsOver (pt K) := ⟨by
    rw [← comp_over (W).ι (pt K), ← Category.assoc, h, comp_over]⟩
  have : IsOpenImmersion (j ≫ (W).ι) := by rw [h]; infer_instance
  have : IsOpenImmersion j := IsOpenImmersion.of_comp j (W).ι
  have hd := j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  obtain ⟨hu, hv⟩ := maps_agree w hw j k h
  have hx' : x.val ∉ Set.range j.base := by
    rintro ⟨p, hp⟩
    have hy : p ∈ V.toScheme.finitePoints :=
      Scheme.Hom.mem_finitePoints_of_isOpenImmersion j (hp ▸ x.property)
    apply (avoids_one w hw (k.mapFinitePoints ⟨p, hy⟩)).2
    refine Eq.trans ?_ hx
    apply Subtype.ext
    change (k ≫ curveV w).base p = (Vmap w).base x.val
    rw [← hv, ← hp]
    rfl
  have := Vmap_etale w hw
  obtain ⟨y, hy⟩ := (V.toScheme ↘ pt K).exists_mem_finitePoints
  exact compare_maps ι j k hd (Vmap w) (Umap w hw) (curveU w hw) (curveV w) hu hv
    (Umap_off w hw) x hx hx₁ hx' M ht hm₀ hr hm₃ ea eb hb ha hf hc f hn
    ⟨y, hy⟩ (hfil V inf_le_left) rfl er es

omit [Fintype K] in
private lemma pull_eq [Finite K] {Y : Scheme.{0}} [Y.Over (pt K)]
    (f : Y ⟶ G) [f.IsOver (pt K)] (M : WeilSheaf K 2 G)
    {T : WeilSheaf K 2 G ⥤ WeilSheaf K 2 Y} (e : upperStar f = T) :
    ∃ R : WeilSheaf K 2 G ⥤ WeilSheaf K 2 Y, R.obj M = T.obj M ∧ upperStar f = R :=
  ⟨T, rfl, e⟩

omit [Fintype K] in
private lemma mixed_pull [Finite K] {Y : Scheme.{0}} [Y.Over (pt K)]
    [LocallyOfFiniteType (Y ↘ pt K)]
    (f : Y ⟶ G) [f.IsOver (pt K)] (M : WeilSheaf K 2 G)
    (h : M.IsMixedOfWeightsAtMost ι (-1)) {T : WeilSheaf K 2 G ⥤ WeilSheaf K 2 Y}
    (e : upperStar f = T) : (T.obj M).IsMixedOfWeightsAtMost ι (-1) := by
  subst T
  exact h.upperStar f

private lemma no_large_map (i : E →+* ℂ) [IrreducibleSpace (U ↘ pt K).geometricFiber]
    (hw : w ≠ 0) (he : 4 * w ≠ 1) (hq : q % 4 = 1)
    (ha : (leftFactor w i hw).IsLisse) (hf : (rightFactor w i).IsLisse)
    {c : Eˣ} (h : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖i c‖)
    (f : rightFactor w i ⟶ ((leftFactor w i hw).dual ha).constantTwist c)
    (hn : f ≠ 0) : False := by
  have ht : (squareSheaf K i).IsMixedOfWeightsAtMost i (-1) := by
    have h' := mixed_rawProduct (K := K) i 2 0 0 1
    norm_num at h'
    exact h'
  have hm : (rightFactor w i).IsMixedOfWeightsAtMost i (-1) := by
    unfold rightFactor
    refine mixed_pull i (curveV w) _ ht ?_
    rfl
  have ea : ∃ R : WeilSheaf K 2 G ⥤ WeilSheaf K 2 U,
      R.obj (squareSheaf K i) = leftFactor w i hw ∧ upperStar (curveU w hw) = R := by
    unfold leftFactor
    refine pull_eq _ _ ?_
    rfl
  obtain ⟨R, ea, er⟩ := ea
  have eb : ∃ S : WeilSheaf K 2 G ⥤ WeilSheaf K 2 U,
      S.obj (squareSheaf K i) = rightFactor w i ∧ upperStar (curveV w) = S := by
    unfold rightFactor
    refine pull_eq _ _ ?_
    rfl
  obtain ⟨S, eb, es⟩ := eb
  exact conic_no_pairing i w hw he (squareSheaf K i) ht (square_clean i hq)
    (square_rank i hq) (convSquare_id_weight_negFour_ge_three i hq)
    ea eb er es hm
    (right_counts i hq w hw) ha hf h f hn

/-- Every pairing into a constant twist above the weight cutoff vanishes. -/
theorem twisted_pairing_eq_zero (hq : q % 4 = 1) (hw : w ≠ 0) (he : 4 * w ≠ 1)
    (ha : (leftFactor w ι hw).IsLisse) {c : Eˣ}
    (hc : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖ι c‖)
    (f : rightFactor w ι ⟶ ((leftFactor w ι hw).dual ha).constantTwist c) : f = 0 := by
  have := nonempty_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have : GeometricallyIrreducible (U ↘ pt K) :=
    GeometricallyIrreducible.comp_of_isOpenImmersion (D).ι (affineLine K ↘ pt K)
  have := Scheme.Hom.irreducibleSpace_geometricFiber (U ↘ pt K)
  by_contra hn
  exact no_large_map w ι hw he hq ha (pullbacks_lisse ι w hq hw).2 hc f hn

/-- In particular, no twist of the dual in this range is isomorphic to the other pullback. -/
theorem not_iso_twisted_dual (hq : q % 4 = 1) (hw : w ≠ 0) (he : 4 * w ≠ 1)
    (ha : (leftFactor w ι hw).IsLisse) {c : Eˣ}
    (hc : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖ι c‖) :
    ¬ Nonempty (rightFactor w ι ≅ ((leftFactor w ι hw).dual ha).constantTwist c) := by
  rintro ⟨e⟩
  have hz := IsZero.of_mono_eq_zero e.hom (twisted_pairing_eq_zero ι w hq hw he ha hc e.hom)
  have := nonempty_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  obtain ⟨x, hx⟩ := (U ↘ pt K).exists_mem_finitePoints
  let y : (U).finitePoints := ⟨x, hx⟩
  have := subsingleton_stalk_of_isZero hz y
  have h : (rightFactor w ι).finrankStalk y = 0 := Module.finrank_zero_of_subsingleton
  unfold rightFactor finrankStalk at h
  rw [finrank_stalk_upperStar] at h
  exact (by decide : (8 : ℕ) ≠ 0) ((square_rank ι hq _ (avoids_one w hw y).2).symm.trans h)

/-- The coinvariant bound of weight $-3$ gives weight at most $-1$ after the Tate twist. -/
theorem curveTensor_weight_two (hq : q % 4 = 1) (hw : w ≠ 0) (he : 4 * w ≠ 1)
    (ha : (leftFactor w ι hw).IsLisse) :
    ((curveTensor w ι hw ha).compactlySupportedCohomology 2).HasWeightsAtMost ι (Nat.card K)
      (-1) := by
  have hf := (pullbacks_lisse ι w hq hw).2
  have := nonempty_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have : GeometricallyIrreducible (U ↘ pt K) :=
    GeometricallyIrreducible.comp_of_isOpenImmersion (D).ι (affineLine K ↘ pt K)
  have := Scheme.Hom.irreducibleSpace_geometricFiber (U ↘ pt K)
  let F := curveTensor w ι hw ha
  have hl : F.IsLisse := ha.tensorObj hf
  have hg : (F.geometricCoinvariants hl).HasWeightsAtMost ι (Nat.card K) (-3) := by
    intro b hb
    by_contra! h
    obtain ⟨c, rfl, f, hn⟩ := pairing_of_eigen _ _ ha hf b hb
    exact no_large_map w ι hw he hq ha hf h f hn
  obtain ⟨e⟩ := F.nonempty_equiv_compactlySupportedCohomology_two hl
  apply FrobeniusModule.HasWeightsAtMost.of_equiv e
  convert hg.tateTwist Nat.card_pos (-1) using 1
  norm_num

theorem curveCondition (hq : q % 4 = 1) (hw : w ≠ 0) (he : 4 * w ≠ 1) :
    CurveCondition w hw := by
  obtain ⟨i⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ha, hf⟩ := pullbacks_lisse i w hq hw
  exact ⟨i, ha, hf, curveTensor_weight_two i w hq hw he ha⟩

omit [Fact (ringChar K ≠ 2)] in
theorem conicTraceModel (hq : q % 4 = 1) (hw : w ≠ 0) (he : 4 * w ≠ 1) :
    ConicTraceModel w := by
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  exact conicTraceModel_of_curve w hw hq (curveCondition w hq hw he)

end Conic
end Geometry

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
local notation "q" => Fintype.card K

open Finset Row5KloostermanHyperbolaClosurePush Row5SalieMaskedHyperbolaClosurePush
open Paley.FreeProb Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed
open Row5TwoUCollapse AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics AppendixAColumnL2 AppendixAL2
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Row5PureCovariantMarginalClosure Row5UnifiedClosureAndResidualPush
open Row5MellinCommutationCollapsePush Row5TwoUShiftedLegendre
open Row5OddInversionCovarianceClosure MellinOpenWord
open Row5CycleWitnessAndBalancedCovClosure Row5TwoPermMellinClosurePush
open Row5ArbitraryDegreeMobiusClosurePush

omit [Fact (ringChar K ≠ 2)] in
theorem abs_conicMass [DecidableEq K] (hq : q % 4 = 1) {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1)
    (he : 4 * w ≠ 1) :
    let k := AppendixASheaf.mellinKernel K hq 2 0
    |conicMass k k w| ≤ 402 / Real.sqrt q :=
  abs_conicMass_of_model hq hw h₁ he (conicTraceModel w hq hw he)

omit [Fact (ringChar K ≠ 2)] in
theorem sum_sq_conicMass [DecidableEq K] (hq : q % 4 = 1) :
    let k := AppendixASheaf.mellinKernel K hq 2 0
    ∑ w, conicMass k k w ^ 2 ≤ 404 ^ 2 :=
  sum_sq_conicMass_of_model hq fun w hw _ he ↦ conicTraceModel w hq hw he

theorem openWordCancellationOn_invertedQuadraticPair :
    OpenWordCancellationOn IsInvertedQuadraticPair := by
  apply openWordCancellationOn_invertedQuadraticPair_of_model
  intro F _ _ hF _ _ w hw _ he
  exact conicTraceModel w hF hw he

theorem openWordCancellation_postWave59WitnessPath :
    OpenWordCancellationOn (fun w => w = postWave59WitnessPath) :=
  openWordCancellationOn_invertedQuadraticPair.mono (by rintro _ rfl; exact witness_invertedPair)

/-- Keep all previous exclusions and remove every rotation covered by the conic estimate. -/
def IsPostWave62BResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave60IResidualMellinOnlyPath w ∧ ¬ IsThreeReflectionPath w ∧
    ¬ IsEvenMaskedTriple w ∧ ¬ IsInvertedQuadraticPair w

theorem postWave59WitnessPath_removed :
    ¬ IsPostWave62BResidualMellinOnlyPath postWave59WitnessPath :=
  fun h ↦ h.2.2.2 witness_invertedPair

theorem cliqueBound_c68634297_of_marginal_and_postWave62BResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave62BResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  apply cliqueBound_c68634297_of_marginal_and_postWave61Residual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_invertedQuadraticPair hres).mono
    fun w hw ↦ ?_
  by_cases h : IsInvertedQuadraticPair w
  · exact .inl h
  exact .inr ⟨⟨hw.1.1, hw.2.1⟩, hw.1.2, hw.2.2, h⟩

def frozenStatement {P : Prop} (_ : P) : Prop := P

theorem postWave62BResidual_frozen_statement (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave62BResidualMellinOnlyPath) :
    frozenStatement (cliqueBound_c68634297_of_marginal_and_postWave62BResidual hmarg hres) =
    (paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ)) := rfl

section Witness

open Row5EvenInversionAndPureCovariantClosure (net net_square net_square_rot)
open Row5MaskedMobiusBlocksClosurePush

private abbrev mm₂ := OpenLetter.mellin 0 2

/-- The twisted triple with both Mellin indices interchanged. -/
abbrev postWave62BWitnessPath : OpenPath :=
  [.mellin 0 2, .det (.perm permRr), .mellin 0 2, .det (.perm permRr),
    .mellin 0 2, .det (.perm (permRr * permRj))]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "U" => (ZMod 5)ˣ
private abbrev swapped := mellinOp (ZMod 5) five 0 2

-- Twisting both indices changes the row sum and makes all off-diagonal entries equal.
private def swappedTab (x y : U) : ℤ := if x = y then -13 else 8

private lemma swapped_value (x y : U) : swapped x y = (swappedTab x y : ℝ) / 25 := by
  have eq : ∀ a b : U, quadraticChar (ZMod 5) a.val * tab a b *
      quadraticChar (ZMod 5) b.val = swappedTab a b := by decide
  rw [swapped, ← d0_mellinOp_d0 five 2 0, maskMat, Matrix.mul_diagonal,
    Matrix.diagonal_mul, ← eq]
  change _ * T x y * _ = _
  rw [value, smallTab]
  simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one, Int.cast_mul]
  ring

private lemma swapped_rows (x : U) : rows swapped x = 11 / 25 := by
  have h : ∀ a : U, ∑ b, swappedTab a b = 11 := by decide
  unfold Row5ArbitraryDegreeMobiusClosurePush.rows
  simp only [swapped_value, ← sum_div, ← Int.cast_sum, h, Int.cast_ofNat]

private def swappedTest (π : Equiv.Perm (Fin 3)) (x : U) : ℤ :=
  ∑ y, swappedTab x y * (∑ z, intRow π y z * ((-11) + swappedTab z 1))

set_option maxHeartbeats 1200000 in
-- Compare the two row sums after clearing denominators.
private theorem swappedTest_ne :
    swappedTest permRr two ≠ swappedTest permRr 1 ∧
      swappedTest cycleP two ≠ swappedTest cycleP 1 := by
  decide

private theorem swappedPair {π : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (x : U) : rows (swapped * (permTorusMat (ZMod 5) π * swapped)) x =
      ((-11) + (swappedTab x 1 : ℝ)) * (-11) / 625 := by
  have a (y : U) : rows (permTorusMat (ZMod 5) π * swapped) y =
      (if y = 1 then 0 else 1) * (11 / 25) := by
    rw [prod]
    simp_rw [swapped_rows, ← sum_mul]
    congr 1
    rcases h with rfl | rfl
    · exact rowsR y
    rw [cycleP, Row5TwoPermMellinClosurePush.perm_j]
    simp only [mul_permRj_apply]
    exact (Equiv.sum_comp (Equiv.inv U) _).trans (rowsR y)
  rw [prod]
  simp_rw [a, ← mul_assoc, ← sum_mul]
  have z (y : U) : swapped x y * (if y = 1 then 0 else 1) =
      swapped x y - (if y = 1 then swapped x y else 0) := by split <;> simp
  simp_rw [z, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
  rw [← Row5ArbitraryDegreeMobiusClosurePush.rows, swapped_rows, swapped_value]
  ring

private theorem swappedTriple {π σ : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (k : σ = permRr ∨ σ = cycleP) (x : U) :
    rows (swapped * (permTorusMat (ZMod 5) π * (swapped * (permTorusMat (ZMod 5) σ * swapped)))) x =
      (swappedTest π x : ℝ) * (-11) / 15625 := by
  rw [prod]
  simp only [prod, swappedPair k, rowVal h, swapped_value, swappedTest, Int.cast_sum,
    Int.cast_mul, Int.cast_add, Int.cast_neg, Int.cast_ofNat, sum_mul, sum_div, mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  ring

private theorem shortBadSwap {π : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (i : Bool) : ¬ Row5ArbitraryDegreeMobiusClosurePush.Balanced i [mm₂, pp π, mm₂] := by
  apply notBal
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  rw [swappedPair h, swappedPair h, show swappedTab two 1 = 8 by decide,
    show swappedTab 1 1 = -13 by decide]
  norm_num

private theorem longBadSwap {π σ : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (k : σ = permRr ∨ σ = cycleP) (i : Bool) :
    ¬ Row5ArbitraryDegreeMobiusClosurePush.Balanced i [mm₂, pp π, mm₂, pp σ, mm₂] := by
  apply notBal
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  rw [swappedTriple h k, swappedTriple h k]
  have e : swappedTest π two ≠ swappedTest π 1 := by
    rcases h with rfl | rfl
    · exact swappedTest_ne.1
    exact swappedTest_ne.2
  intro he
  exact e (Int.cast_injective (α := ℝ) (by linarith))

private theorem witnessRotSwap {π : Equiv.Perm (Fin 3)} {w : OpenPath}
    (h : List.IsRotated postWave62BWitnessPath (pp π :: w)) :
    ∃ σ τ, (σ = permRr ∨ σ = cycleP) ∧ (τ = permRr ∨ τ = cycleP) ∧
      w = [mm₂, pp σ, mm₂, pp τ, mm₂] := by
  rw [List.isRotated_iff_mem_map_range] at h
  obtain ⟨n, hn, e⟩ := List.mem_map.mp h
  have hn' : n < 7 := List.mem_range.mp hn
  interval_cases n <;> revert e <;>
    simp only [postWave62BWitnessPath, pp, List.rotate_cons_succ, List.cons_append,
      List.nil_append, List.rotate_zero, List.cons.injEq, OpenLetter.det.injEq,
      DetLetter.perm.injEq, and_imp, reduceCtorEq, false_implies]
  · rintro rfl rfl
    exact ⟨permRr, cycleP, .inl rfl, .inr rfl, rfl⟩
  · rintro rfl rfl
    exact ⟨cycleP, permRr, .inr rfl, .inl rfl, rfl⟩
  · rintro rfl rfl
    exact ⟨permRr, permRr, .inl rfl, .inl rfl, rfl⟩

private theorem oneBadSwap {π : Equiv.Perm (Fin 3)} {p r : OpenPath} {i j : Bool}
    (hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced i p)
    (hr : Row5ArbitraryDegreeMobiusClosurePush.Balanced j r)
    (h : List.IsRotated postWave62BWitnessPath (pp π :: (p ++ r))) : False := by
  obtain ⟨σ, τ, hs, ht, he⟩ := witnessRotSwap h
  apply longBadSwap hs ht (xor i j)
  rw [← he]
  intro K _ _ _ hq
  rw [evalOpenPath_append]
  exact (hp K hq).mul (hr K hq)

private theorem splitFiveSwap {p r : OpenPath} {π σ τ : Equiv.Perm (Fin 3)}
    (h : r ++ pp π :: p = [mm₂, pp σ, mm₂, pp τ, mm₂]) :
    r = [mm₂, pp σ, mm₂] ∨ p = [mm₂, pp τ, mm₂] := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨u, v⟩⟩⟩⟩⟩⟩ <;>
    revert h <;> simp [mm₂, pp]
  grind

private theorem noCutSwap {π σ : Option (Equiv.Perm (Fin 3))} {p r : OpenPath} {i j : Bool}
    (hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced i p)
    (hr : Row5ArbitraryDegreeMobiusClosurePush.Balanced j r)
    (rot : List.IsRotated postWave62BWitnessPath (p ++ flank π ++ (r ++ flank σ))) :
    π = none ∧ σ = none := by
  cases π with
  | none =>
    cases σ with
    | none => exact ⟨rfl, rfl⟩
    | some σ =>
      simp only [flank, Option.toList_none, List.map_nil, List.append_nil] at rot
      rw [← List.append_assoc] at rot
      exact (oneBadSwap (π := σ) hp hr (rot.trans List.isRotated_append)).elim
  | some π =>
    rw [List.append_assoc] at rot
    have h := rot.trans List.isRotated_append
    exfalso
    cases σ with
    | none =>
      apply oneBadSwap (π := π) hr hp
      simpa [flank, pp] using h
    | some σ =>
      have a : List.IsRotated postWave62BWitnessPath (pp π :: (r ++ pp σ :: p)) := by
        simpa [flank, pp] using h
      obtain ⟨ρ, τ, hs, ht, he⟩ := witnessRotSwap a
      rcases splitFiveSwap he with rfl | rfl
      · exact shortBadSwap hs j hr
      exact shortBadSwap ht i hp

private theorem excludeSixSwap {r : OpenPath} (hj : .det (.perm permRr) ∈ r)
    (hc : countMellin r ≠ 1) (hi : OpenLetter.mellin 0 2 ∈ r.tail.dropLast)
    (hm : ∃ s ∈ r.dropLast.dropLast, ¬ dilationLetter s)
    (h₁ : r.tail ∉ collapsingGaps) (h₂ : r.tail.dropLast ∉ collapsingGaps)
    (ht : openConfCount r.tail ≠ 1) (hd : openConfCount r.tail.dropLast ≠ 1)
    (hl : r.length = 6) : Excluded r := by
  obtain ⟨s, hs, hn⟩ := hm
  refine excluded_of_core (not_closed_marginal_of hj (not_singleGapShape_of_countMellin hc)
    (not_singleGapShape_of_countMellin hc) (not_dilationPermShape_of_mem hn hs) ?_ ?_)
    h₁ h₂ (.inr ht) (.inl (.inr hd))
  · rintro ⟨a, b, c, d, g, _, _, rfl⟩
    simp at hi
  · rintro ⟨a, b, c, d, e, rfl⟩
    simp at hl

private theorem interiorSwap {r : OpenPath} (h : OpenLetter.mellin 0 2 ∈ r.tail.dropLast) :
    ¬ MellinGapShape IsTwoUShiftedGap r ∧ ¬ MellinGapShape IsPushedGap r := by
  have aux (G : OpenPath → Prop) (hg : ∀ g, G g → ∃ l : List DetLetter, g = l.map .det) :
      ¬ MellinGapShape G r := by
    rintro ⟨g, he, hw⟩
    obtain ⟨l, rfl⟩ := hg g he
    rcases hw with ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩
    · have ht := List.mem_of_mem_dropLast h
      simp at ht
    · simp at h
  constructor
  · apply aux
    intro g hg
    rcases hg with ⟨l, s, _, _, _, he | he⟩ | ⟨l, s, _, _, _, he | he⟩ |
      ⟨l, s, i, e, _, _, _, he⟩ <;> exact ⟨_, he⟩
  · exact aux _ fun _ ⟨g, _, he, _⟩ => ⟨g, he⟩

private theorem postWave62BWitnessPath_prior :
    IsMellinOnlyPath postWave62BWitnessPath ∧ AdmissibleOpenPath postWave62BWitnessPath ∧
      IsPostWave55ResidualMellinOnlyPath postWave62BWitnessPath := by
  have hm : IsMellinOnlyPath postWave62BWitnessPath := fun s hs d h => by subst h; simp at hs
  have ha : AdmissibleOpenPath postWave62BWitnessPath := by
    refine ⟨⟨_, List.mem_cons_self, rfl⟩, ?_⟩
    simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append]
    decide
  have hx : ∀ x y : OpenPath, postWave62BWitnessPath = x ++ y → Excluded (y ++ x) := by
    intro x y e
    by_contra hn
    rcases rotClosure_six (P := fun r => ¬ Excluded r) ⟨x, y, e, hn⟩ with
       h | h | h | h | h | h <;>
      apply h <;> refine excludeSixSwap (by simp) (by decide) (by simp) ?_
        (by simp [collapsingGaps, witnessGap, gapPath])
        (by simp [collapsingGaps, witnessGap, gapPath]) (by decide) (by decide) rfl <;>
      simp [dilationLetter]
  have hn : net postWave62BWitnessPath ^ 2 ≠ 1 := by decide
  refine ⟨hm, ha, ⟨isPostSingleUResidual_of hm ha (.inr (by decide)) hx, ?_⟩, ?_⟩
  · intro h
    rcases rotClosure_six h with h | h | h | h | h | h <;>
      exact not_twoUCollapseShape_of_blocks (by decide) h
  rintro (hs | h | h | h | hs)
  · rcases rotClosure_six hs with h | h | h | h | h | h <;>
      exact (interiorSwap (by simp)).1 h
  · exact hn (net_square (.inl h))
  · exact hn (net_square (.inr h))
  · have h' := h.1.1 (.det (.perm permRr)) (by simp)
    exact absurd h' (by change ¬ (permRr = 1 ∨ permRr = permRj); decide)
  · rcases rotClosure_six hs with h | h | h | h | h | h <;>
      exact (interiorSwap (by simp)).2 h

private theorem noSlideSixSwap {x y : OpenPath} (e : postWave62BWitnessPath = x ++ y)
    {s : OpenLetter} (hs : s ∈ y ++ x) : ¬ SlideLetter s := by
  have hm : s ∈ postWave62BWitnessPath := by
    rw [e, List.mem_append, or_comm]
    exact List.mem_append.mp hs
  simp only [postWave62BWitnessPath, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [SlideLetter, BridgeLetter, show permRr ≠ permRj by decide,
      show permRr ≠ 1 by decide, show permRr * permRj ≠ permRj by decide,
      show permRr * permRj ≠ 1 by decide]

private theorem postWave62BWitnessPath_postWave58 :
    IsMellinOnlyPath postWave62BWitnessPath ∧ AdmissibleOpenPath postWave62BWitnessPath ∧
      IsPostWave58ResidualMellinOnlyPath postWave62BWitnessPath := by
  obtain ⟨hm, ha, hr⟩ := postWave62BWitnessPath_prior
  refine ⟨hm, ha, ⟨⟨hr, ?_⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨x, y, e, h⟩
    obtain ⟨p, s, v, he, hs⟩ := first_two h
    exact noSlideSixSwap e (by rw [he]; simp : s ∈ y ++ x) (.inr hs)
  · rintro ⟨x, y, e, p, i, rev, b, he, _⟩
    have hd : OpenLetter.det (.mask false true) ∈ postWave62BWitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      cases rev <;> simp [tailBlock]
    simp [postWave62BWitnessPath] at hd
  · rintro ⟨x, y, e, p, r, g, u, he, hn, hg, _⟩
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil g hn
    exact noSlideSixSwap e (by rw [he]; simp [hs] : s ∈ y ++ x) (hg s hs)
  · rintro ⟨x, y, e, p, i, b, π, σ, he, _⟩
    have hd : letter (axis b) ∈ postWave62BWitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      simp [Row5TwoPermMellinClosurePush.cut]
    cases b <;> simp [postWave62BWitnessPath, letter, axis] at hd

private theorem postWave62BWitnessPath_survives_59 :
    IsMellinOnlyPath postWave62BWitnessPath ∧ AdmissibleOpenPath postWave62BWitnessPath ∧
      IsPostWave59ResidualMellinOnlyPath postWave62BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave62BWitnessPath_postWave58
  refine ⟨hm, ha, ⟨⟨hw, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨x, y, e, p, r, i, j, π, σ, eq, hp, hr, h⟩
    obtain ⟨rfl, rfl⟩ := noCutSwap (π := π) (σ := σ) hp hr (by
      rw [e, ← eq]
      exact List.isRotated_append)
    have hh := h.imp_right And.left
    cases i <;> cases j <;> revert hh <;>
      unfold IsDegFreeMobiusPair IsInverseMovingPair Moving <;> decide
  · rintro ⟨x, y, e, p, i, π, σ, a, l, b, c, f, he, _⟩
    have hd : letter (axis b) ∈ postWave62BWitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      simp [maskedCut]
    cases b <;> simp [postWave62BWitnessPath, letter, axis] at hd
  · rintro ⟨x, y, e, p, r, i, j, π, σ, eq, hp, hr, h, _⟩
    obtain ⟨rfl, rfl⟩ := noCutSwap (π := π) (σ := σ) hp hr (by
      rw [e, ← eq]
      exact List.isRotated_append)
    exact h.elim (fun h => h.1 rfl) (fun h => h.1 rfl)

private theorem postWave62BWitnessPath_survives_59I :
    IsMellinOnlyPath postWave62BWitnessPath ∧ AdmissibleOpenPath postWave62BWitnessPath ∧
      IsPostWave59IResidualMellinOnlyPath postWave62BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave62BWitnessPath_survives_59
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, ⟨a, b, h⟩, _⟩
  have he : OpenLetter.det (.mask a b) ∈ postWave62BWitnessPath := by
    rw [e, List.mem_append, or_comm, ← List.mem_append]
    exact h
  simp [postWave62BWitnessPath] at he

private theorem postWave62BWitnessPath_survives_60I :
    IsMellinOnlyPath postWave62BWitnessPath ∧ AdmissibleOpenPath postWave62BWitnessPath ∧
      IsPostWave60IResidualMellinOnlyPath postWave62BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave62BWitnessPath_survives_59I
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, p, r, i, j, π, σ, a, b, c, d, eq, hp, hr, mov, pair⟩
  have no (u v : Bool) : OpenLetter.det (.mask u v) ∉
      p ++ maskedFlank a π b ++ (r ++ maskedFlank c σ d) := by
    rw [← eq, List.mem_append, or_comm, ← List.mem_append, ← e]
    simp [postWave62BWitnessPath]
  simp only [maskedFlank, List.mem_append, not_or] at no
  have empty (z : Bits) (h : OpenLetter.det (.mask z.1 z.2) ∉ optMask z.1 z.2) :
      optMask z.1 z.2 = [] := by
    unfold optMask at h ⊢
    split
    · rename_i he
      rw [ite_eq_left he] at h
      exact (h List.mem_cons_self).elim
    rfl
  apply hw.1.2
  refine ⟨x, y, e, p, r, i, j, π, σ, ?_, hp, hr, mov, pair⟩
  simpa only [maskedFlank, empty a (no a.1 a.2).1.2.1.1, empty b (no b.1 b.2).1.2.2,
    empty c (no c.1 c.2).2.2.1.1, empty d (no d.1 d.2).2.2.2, List.nil_append,
    List.append_nil] using eq

private theorem middleSplitSwap {r s p : OpenPath} {a b c d : Mark}
    (hd : d = permRr ∨ d = cycleP) (hs : Pure s)
    (he : r ++ markStep a :: (s ++ markStep b :: p) =
      [mm₂, markStep c, mm₂, markStep d, mm₂]) : r = [mm₂] ∧ s = [mm₂] ∧ p = [mm₂] := by
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨t, l⟩⟩⟩⟩
  · simp [mm₂, markStep] at he
  · rcases s with _ | ⟨y, _ | ⟨z, l⟩⟩
    · simp [mm₂, markStep] at he
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      exact ⟨by rw [he.1], by rw [he.2.2.1], he.2.2.2.2⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      have h := hs z (by simp)
      rw [he.2.2.2.1] at h
      change d = 1 ∨ d = permRj at h
      rcases hd with rfl | rfl <;> exact absurd h (by decide)
  · simp [mm₂, markStep] at he
  · cases s with
    | nil => simp [mm₂, markStep] at he
    | cons => simp only [List.length_cons, List.length_nil] at hl; omega
  · simp only [List.length_cons] at hl
    omega

private lemma swappedParity {i : Bool}
    (h : Row5ArbitraryDegreeMobiusClosurePush.Balanced i [mm₂]) : i = false := by
  cases i
  · rfl
  have e := h (ZMod 5) five 1 1 two
  simp only [evalOpenPath, evalOpenLetter, scale, twist, ite_true,
    Bool.false_eq_true, ite_false, one_mul, mul_one] at e
  change swapped _ _ = swapped _ _ at e
  rw [swapped_value, swapped_value] at e
  have hn : two ≠ two⁻¹ := by
    intro eq
    have bad : two * two = 1 := (congrArg (two * ·) eq).trans (mul_inv_cancel _)
    exact (by decide : two * two ≠ 1) bad
  norm_num [swappedTab, hn] at e

private abbrev turn₂ := Row5ThreeMellinClosurePush.orient

private theorem postWave62BWitnessPath_survives_60 :
    IsMellinOnlyPath postWave62BWitnessPath ∧ AdmissibleOpenPath postWave62BWitnessPath ∧
      IsPostWave60ResidualMellinOnlyPath postWave62BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave62BWitnessPath_survives_59I
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, p, r, s, i, j, k, l, a, b, he, hp, hr, hs, hi, -⟩
  have rot : List.IsRotated postWave62BWitnessPath (markStep (turn₂ i j) ::
      (r ++ markStep (turn₂ k l) :: (s ++ markStep (turn₂ a b) :: p))) := by
    rw [e]
    refine List.isRotated_append.trans ?_
    rw [he]
    simpa using (List.isRotated_append (l := p)
      (l' := [markStep (turn₂ i j)] ++ r ++
        [markStep (turn₂ k l)] ++ s ++ [markStep (turn₂ a b)]))
  obtain ⟨σ, τ, _, hd, h⟩ := witnessRotSwap rot
  obtain ⟨rfl, rfl, rfl⟩ := middleSplitSwap hd hs h
  have ha : l = a := by
    change false = xor l a at hi
    cases l <;> cases a <;> first | rfl | contradiction
  subst a
  have hp' := swappedParity hp
  have hr' := swappedParity hr
  apply (by decide : net postWave62BWitnessPath ^ 2 ≠ 1)
  rw [e]
  apply net_square_rot
  rw [he]
  change (turn₂ i j * turn₂ k l * turn₂ l b) ^ 2 = 1
  exact (by decide : ∀ i j k l b : Bool, xor b i = false → xor j k = false →
    (turn₂ i j * turn₂ k l * turn₂ l b) ^ 2 = 1) i j k l b hp' hr'

theorem postWave62BWitnessPath_survives :
    IsMellinOnlyPath postWave62BWitnessPath ∧ AdmissibleOpenPath postWave62BWitnessPath ∧
      IsPostWave62BResidualMellinOnlyPath postWave62BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave62BWitnessPath_survives_60I
  refine ⟨hm, ha, hw, postWave62BWitnessPath_survives_60.2.2.2, ?_, ?_⟩
  · rintro ⟨x, y, he, p, r, s, a, b, c, d, e, f, eq, hp, hr, hs, -⟩
    let z := markStep (permRr * permRj)
    have hn {l : OpenPath} (hl : Pure l) : z ∉ l := by
      intro h
      have hh : permRr * permRj = 1 ∨ permRr * permRj = permRj := hl z h
      exact absurd hh (by decide)
    have hb (u v : Bits) : z ∉ maskedFlank u (some permRr) v := by
      have h (i j : Bool) : z ∉ Row5MaskedMobiusBlocksClosurePush.optMask i j := by
        unfold Row5MaskedMobiusBlocksClosurePush.optMask
        split <;> simp [z, markStep]
      simp only [maskedFlank, List.mem_append, not_or]
      have he' : permRr * permRj ≠ permRr := by decide
      exact ⟨⟨h _ _, by simp [z, markStep, flank, he']⟩, h _ _⟩
    have hz : z ∈ postWave62BWitnessPath := by simp [postWave62BWitnessPath, z]
    rw [he, List.mem_append, or_comm, ← List.mem_append, eq] at hz
    simp only [List.mem_append, hn hp, hn hr, hn hs, hb, or_self] at hz
  rintro ⟨x, y, h, p, i, j, k, b, eq, _⟩
  have hm : OpenLetter.mellin 2 0 ∈ postWave62BWitnessPath := by
    rw [h, List.mem_append, or_comm, ← List.mem_append, eq]
    simp
  simp [postWave62BWitnessPath] at hm

end Witness

end Paley.Arithmetic.Row5ConicPullbackIrreducibilityPush
