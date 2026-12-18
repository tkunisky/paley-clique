/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.ColumnObstructionAndTranslatedKernels
public import Paley.Arithmetic.Toolkit.SheafPairingAndChains
import all Paley.Arithmetic.FourierGeometricIrred
import all Paley.Arithmetic.Toolkit.TameFourierLisseness
import all Paley.Arithmetic.NecklaceSealingComplete
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceMiddleConvStep
import all Paley.Arithmetic.Toolkit.SymOnePresentedPartner
import all Paley.Arithmetic.LegendreSymPowerEuler
import all Paley.Arithmetic.LegendreIrreducibility
import WeilConjectures.WeilSheaf.IhomLisse.Comp
import WeilConjectures.WeilSheaf.LisseDuality
import WeilConjectures.WeilSheaf.Bidual
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.SheafWeightOperations

/-!
# Moving Legendre columns and middle convolution

The open used for a column may depend on its index. We use zero extension for the
vectors and ordinary direct image for Fourier transformation. Restriction to a smaller
open costs the values at the omitted points.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAColumnL2

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField Matrix
open TameCurveBound LegendreSheaf LegendreSymPower QuadraticGauss
open AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2 AppendixATameFourier
open NecklaceMC NecklaceLocalFourier NecklaceSealing FourierGeom

local notation "E" => PadicAlgCl 2
variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)
local notation "U" => confTorusOp K
local notation "Q" => confTorusOp K * maskMat K true false * confTorusOp K

section Restriction

variable (D : LisseOnDenseOpen K 2) (S : Finset K)
  (h : Set.range (puncturedAffineLineIncl K S) ⊆ Set.range D.j)

/-- The factorization of a common punctured open through a given presentation. -/
def columnInclusion (h : Set.range (puncturedAffineLineIncl K S) ⊆ Set.range D.j) :
    puncturedAffineLine K S ⟶ D.U :=
  IsOpenImmersion.lift D.j (puncturedAffineLineIncl K S) h

instance : IsOpenImmersion (columnInclusion D S h) := by
  unfold columnInclusion
  infer_instance

theorem columnInclusion_comp :
    columnInclusion D S h ≫ D.j = puncturedAffineLineIncl K S :=
  IsOpenImmersion.lift_fac _ _ _

instance : (columnInclusion D S h).IsOver (Spec (.of K)) :=
  ⟨by rw [← comp_over D.j (Spec (.of K)), ← Category.assoc, columnInclusion_comp, comp_over]⟩

/-- Restriction of the local system, retaining its coordinates in the affine line. -/
def columnSheaf (h : Set.range (puncturedAffineLineIncl K S) ⊆ Set.range D.j) :
    WeilSheaf K 2 (puncturedAffineLine K S) :=
  (WeilSheaf.upperStar (columnInclusion D S h)).obj D.sheaf

theorem columnSheaf_geom (hg : D.sheaf.IsGeometricallyIrreducible) :
    (columnSheaf D S h).IsGeometricallyIrreducible := by
  have hs : Smooth (D.U ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (D.U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure :=
    inferInstanceAs (Smooth (Limits.pullback.snd (D.U ↘ Spec (.of K))
      (Scheme.specAlgebraicClosure K).hom))
  have := IsRegular.of_smooth (D.U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure
  let i := columnInclusion D S h
  have hd := i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  exact ProEtale.IsIrreducibleAdicLocalSystem.adicUpperStar
    (Scheme.Hom.geometricFiberMap i (comp_over i (Spec (.of K))))
    (Scheme.Hom.dense_range_geometricFiberMap i hd) hg

theorem columnSheaf_properties {ι : E →+* ℂ} {r : ℕ}
    (hg : D.sheaf.IsGeometricallyIrreducible) (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ z, Module.finrank E (D.sheaf.stalk z).carrier = r) :
    let F := columnSheaf D S h
    F.IsGeometricallyIrreducible ∧ F.IsPunctuallyPureOfWeight ι 0 ∧
      ∀ z, Module.finrank E (F.stalk z).carrier = r := by
  refine ⟨columnSheaf_geom D S h hg, ?_, ?_⟩
  · unfold columnSheaf
    exact hw.upperStar (columnInclusion D S h)
  · unfold columnSheaf
    exact finrank_stalk_upperStar_of_const (columnInclusion D S h) hr

theorem columnSheaf_trace (x : K) (hx : x ∉ S) :
    (columnSheaf D S h).traceFunction 1 (puncturedAffineLinePoint K S x hx) = lineValue D x := by
  let z := puncturedAffineLinePoint K S x hx
  let i := columnInclusion D S h
  have he : D.j.mapFieldPoints (galoisExtension K 1) (i.mapFieldPoints _ z) =
      (puncturedAffineLineIncl K S).mapFieldPoints _ z :=
    Subtype.ext ((Category.assoc z.val i D.j).trans
      (congrArg (z.val ≫ ·) (columnInclusion_comp D S h)))
  rw [columnSheaf, traceFunction_upperStar, lineValue, affineLineTraceFunction,
    ← fieldPointsEquiv_puncturedAffineLinePoint K S x hx, Equiv.symm_apply_apply, ← he]
  exact (traceFunction_directImage_mapFieldPoints D.j D.sheaf 1 _).symm

end Restriction

variable [DecidableEq K] (ι : E →+* ℂ)

/-- The torus vector on a punctured line, with zeros at all deleted coordinates. -/
def movingTrace {S : Finset K} (F : WeilSheaf K 2 (puncturedAffineLine K S)) : Kˣ → ℝ :=
  fun x ↦ h_raw ι F x

section Masks

variable (y : Kˣ) (b₀ b₁ : Bool)

theorem signedLegendreDatum_covers {S : Finset K} (hs : {0, (y : K)} ⊆ S) :
    Set.range (puncturedAffineLineIncl K S) ⊆ Set.range (signedLegendreDatum ι y).j := by
  rw [range_puncturedAffineLineIncl, (signedLegendreDatum_properties ι y).1]
  exact puncturedAffineLineOpen_antitone K S _ hs

local notation "T" => ({0, 1, (y : K)} : Finset K)

/-- The extra mark at one is allowed to coincide with the moving puncture. -/
def markedLegendreSheaf : WeilSheaf K 2 (puncturedAffineLine K T) :=
  columnSheaf (signedLegendreDatum ι y) T
    (signedLegendreDatum_covers ι y (S := T) (by simp))

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem maskSet_subset_moving : maskSet b₀ b₁ ⊆ T :=
  (maskSet_subset b₀ b₁).trans (by simp [punctures])

theorem markedLegendreSheaf_properties :
    let F := markedLegendreSheaf ι y
    F.IsGeometricallyIrreducible ∧ F.IsPunctuallyPureOfWeight ι 0 ∧
      ∀ z, Module.finrank E (F.stalk z).carrier = 2 := by
  obtain ⟨_, _, hg, hw, hr⟩ := signedLegendreDatum_properties ι y
  exact columnSheaf_properties (signedLegendreDatum ι y) T
    (signedLegendreDatum_covers ι y (S := T) (by simp)) hg hw hr

/-- The Klein twist on the common open of the column and the mask. -/
def maskedSignedLegendreDatum : LisseOnDenseOpen K 2 :=
  maskedDatum T (maskSet b₀ b₁) (maskSet_subset_moving y b₀ b₁)
    (markedLegendreSheaf ι y) (markedLegendreSheaf_properties ι y).1.1

theorem maskedSignedLegendreDatum_properties :
    let D := maskedSignedLegendreDatum ι y b₀ b₁
    Set.range D.j = (puncturedAffineLineOpen K T : Set (affineLine K)) ∧
      D.sheaf.IsLisse ∧ D.sheaf.IsGeometricallyIrreducible ∧
      D.sheaf.IsPunctuallyPureOfWeight ι 0 ∧
      ∀ z, Module.finrank E (D.sheaf.stalk z).carrier = 2 := by
  obtain ⟨hg, hw, hr⟩ := markedLegendreSheaf_properties ι y
  have h := maskSet_subset_moving y b₀ b₁
  exact ⟨range_puncturedAffineLineIncl K T, (maskedSignedLegendreDatum ι y b₀ b₁).lisse,
    isGeometricallyIrreducible_maskTwistOnPunctured T _ h hg,
    isPunctuallyPureOfWeight_maskTwistOnPunctured T _ h hw, fun z ↦
    (finrank_stalk_maskTwistOnPunctured T _ h (markedLegendreSheaf ι y) z).trans (hr z)⟩

theorem maskedSignedLegendreDatum_trace (hq : Fintype.card K % 4 = 1)
    (x : Kˣ) (hx : (x : K) ∉ T) :
    ι (lineValue (maskedSignedLegendreDatum ι y b₀ b₁) x) =
      (maskVal K b₀ b₁ x : ℂ) * ι (lineValue (signedLegendreDatum ι y) x) := by
  unfold maskedSignedLegendreDatum maskedDatum
  rw [lineValue_puncturedDatum _ _ hx,
    map_traceFunction_maskTwistOnPunctured, markedLegendreSheaf, columnSheaf_trace,
    mask, prod_maskSet_eq_maskVal hq]

theorem maskedSignedLegendreDatum_exists_mc {ψ : AddChar K E} (hψ : ψ ≠ 1) :
    ∃ W : LisseOnDenseOpen K 2,
      KatzMC.IsMiddleConvolutionPartner ψ (maskedSignedLegendreDatum ι y b₀ b₁) W ∧
      (KatzMC.normalize W).sheaf.IsGeometricallyIrreducible ∧
      (KatzMC.normalize W).sheaf.IsPunctuallyPureOfWeight ι 0 := by
  obtain ⟨_, _, hg, hw, hr⟩ := maskedSignedLegendreDatum_properties ι y b₀ b₁
  obtain ⟨z, hz⟩ := (puncturedAffineLine K T ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨-, W, -, -, -, -, -, -, h, -, -, hn⟩ :=
    exists_middleConvolution_geometricallyIrreducible
      (D := maskedSignedLegendreDatum ι y b₀ b₁) hψ hg (hr ⟨z, hz⟩).ge hw
  exact ⟨W, h, hn⟩

private lemma mask_vector :
    movingTrace ι (maskedSignedLegendreDatum ι y b₀ b₁).sheaf =
      fun x : Kˣ ↦ mask (maskSet b₀ b₁) (x : K) * h_raw ι (markedLegendreSheaf ι y) x := by
  funext x
  simp only [movingTrace, maskedSignedLegendreDatum, maskedDatum, puncturedDatum, h_raw]
  split_ifs <;> simp [map_traceFunction_maskTwistOnPunctured]

private lemma marked_trace (x : Kˣ) (hx : x ≠ 1) :
    h_raw ι (markedLegendreSheaf ι y) x = dilatedLegendreSheafTrace ι y x := by
  have hx' : (x : K) ≠ 1 := fun e ↦ hx (Units.ext e)
  rw [← signedLegendreDatum_trace, h_raw]
  by_cases h : x = y
  · simp [h]
  have ht : (x : K) ∉ T := by simp [hx', show (x : K) ≠ y from fun e ↦ h (Units.ext e)]
  rw [dite_eq_left ht, ite_eq_right h, one_mul, markedLegendreSheaf, columnSheaf_trace]
  rfl

private lemma marked_error :
    torusL2 (movingTrace ι (markedLegendreSheaf ι y) - dilatedLegendreSheafTrace ι y) ≤
      2 / Real.sqrt N := by
  refine (torusL2_le_of_eq_zero_off 1 fun x hx ↦ sub_eq_zero.mpr
    (marked_trace ι y x hx)).trans ?_
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [h_raw, dite_eq_right (by simp), zero_sub, abs_neg,
    ← signedLegendreDatum_trace]
  split_ifs
  · norm_num
  obtain ⟨_, _, _, hw, hr⟩ := signedLegendreDatum_properties ι y
  obtain ⟨z, hz⟩ := ((signedLegendreDatum ι y).U ↘ Spec (.of K)).exists_mem_finitePoints
  refine (Complex.abs_re_le_norm _).trans
    ((norm_lineValue_le (D := signedLegendreDatum ι y) hw (1 : Kˣ)).trans ?_)
  exact_mod_cast (finrank_stalk_directImage_le (signedLegendreDatum ι y) ⟨z, hz⟩
    (linePoint (1 : Kˣ))).trans_eq (hr _)

/-- Deleting one costs at most one rank-two entry. -/
theorem maskedSignedLegendreDatum_column_bound (hq : Fintype.card K % 4 = 1) :
    torusL2 (movingTrace ι (maskedSignedLegendreDatum ι y b₀ b₁).sheaf -
      maskMat K b₀ b₁ *ᵥ prepCol (Q) y) ≤ 2 / Real.sqrt N + 3 / q := by
  have he : movingTrace ι (maskedSignedLegendreDatum ι y b₀ b₁).sheaf =
      maskMat K b₀ b₁ *ᵥ movingTrace ι (markedLegendreSheaf ι y) := by
    rw [mask_vector]
    funext x
    rw [maskMat, Matrix.mulVec_diagonal, mask, prod_maskSet_eq_maskVal hq]
    rfl
  rw [he, ← mulVec_sub]
  refine (torusL2_mulVec_le (matOpNormLe_maskMat K b₀ b₁) _).trans ?_
  rw [one_mul, ← sub_add_sub_cancel _ (dilatedLegendreSheafTrace ι y)]
  exact (torusL2_add_le _ _).trans (add_le_add (marked_error ι y)
    (torusL2_dilatedLegendreSheafTrace_sub_le_div_card ι hq y))

/-- One conference step. The rank of the Fourier correction is kept explicit. -/
theorem maskedSignedLegendreDatum_step (hq : Fintype.card K % 4 = 1)
    {ψ : AddChar K E} (hψ : ψ ≠ 1) {P W : LisseOnDenseOpen K 2}
    (hp : (maskedSignedLegendreDatum ι y b₀ b₁).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    {r : ℕ} (hr : 2 ≤ r) (hc : correctionRank P ≤ 2 * r) :
    torusL2 (U *ᵥ (maskMat K b₀ b₁ *ᵥ prepCol (Q) y) -
      fun x : Kˣ ↦ h_mc ι ψ W x) ≤
        2 / Real.sqrt N + 3 / q + ((({1, (y : K)} : Finset K).card : ℝ) + 3) * r /
          Real.sqrt q := by
  let F := markedLegendreSheaf ι y
  let M := (maskedSignedLegendreDatum ι y b₀ b₁).sheaf
  have he : (fun t : K ↦ h_raw ι M t) =
      fun t ↦ mask (maskSet b₀ b₁) t * h_raw ι F t := by
    funext t
    simp only [M, F, maskedSignedLegendreDatum, maskedDatum, puncturedDatum, h_raw]
    split_ifs <;> simp [map_traceFunction_maskTwistOnPunctured]
  rw [← sub_add_sub_cancel _ (U *ᵥ movingTrace ι M), ← mulVec_sub]
  refine (torusL2_add_le _ _).trans (add_le_add ?_ (torusL2_le_of_abs_le fun x ↦ ?_))
  · refine (torusL2_mulVec_le (matOpNormLe_confTorusOp hq) _).trans ?_
    rw [one_mul, torusL2_sub_comm]
    exact maskedSignedLegendreDatum_column_bound ι y b₀ b₁ hq
  · obtain ⟨z, hz⟩ := (puncturedAffineLine K T ↘ Spec (.of K)).exists_mem_finitePoints
    obtain ⟨_, hw, h⟩ := markedLegendreSheaf_properties ι y
    change |∑ t : Kˣ, U x t * h_raw ι M t - h_mc ι ψ W x| ≤ _
    rw [sum_confTorusOp_h_raw hq (Finset.mem_insert_self 0 {1, (y : K)}) ι M, he]
    exact regular_step_bound_of_partners (z := 1) (B := {1, (y : K)}) (y := 0)
      (hZ := maskSet_subset_moving y b₀ b₁) (hF := (markedLegendreSheaf_properties ι y).1.1)
      hψ hw hp hi ((h ⟨z, hz⟩).le.trans hr) hc (by simp) x

omit [Fact (ringChar K ≠ 2)] in
/-- The one-step word has zero trace because the conference diagonal vanishes. -/
theorem openPathNormTrace_conf_mask (hq : Fintype.card K % 4 = 1) :
    openPathNormTrace K hq [.det .confStep, .det (.mask b₀ b₁)] = 0 := by
  simp [openPathNormTrace, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.trace,
    Matrix.diag_apply, maskMat, confTorusOp_apply_self hq]

end Masks

section Propagation

open QuadraticKummer

variable (y : Kˣ) (b₀ b₁ : Bool) {ψ : AddChar K E}
local notation "T" => ({0, 1, (y : K)} : Finset K)

omit [DecidableEq K] in
private lemma column_all (D : LisseOnDenseOpen K 2) (S : Finset K)
    (h : Set.range (puncturedAffineLineIncl K S) ⊆ Set.range D.j) (n : ℕ)
    (z : (puncturedAffineLine K S ↘ Spec (.of K)).fieldPoints (galoisExtension K n)) :
    (columnSheaf D S h).traceFunction n z = D.directImage.affineLineTraceFunction n
      (puncturedAffineLinePointsEquiv K S _ z).val := by
  let i := columnInclusion D S h
  have he : D.j.mapFieldPoints (galoisExtension K n) (i.mapFieldPoints _ z) =
      (puncturedAffineLineIncl K S).mapFieldPoints _ z :=
    Subtype.ext ((Category.assoc z.val i D.j).trans
      (congrArg (z.val ≫ ·) (columnInclusion_comp D S h)))
  have hx : (puncturedAffineLinePointsEquiv K S _ z).val =
      AffineSpace.fieldPointsEquiv K (galoisExtension K n)
        ((puncturedAffineLineIncl K S).mapFieldPoints _ z) := rfl
  rw [columnSheaf, traceFunction_upperStar, affineLineTraceFunction, hx,
    Equiv.symm_apply_apply, ← he]
  exact (traceFunction_directImage_mapFieldPoints D.j D.sheaf n _).symm

open MvPolynomial in
omit [DecidableEq K] [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma expand_div [Finite K] {f : Family K} (hf : Expansion f) (b : K) :
    Expansion fun n x ↦ f n (x / algebraMap K _ b) := by
  induction hf with
  | @basic ι _ _ P =>
    let u : Option ι → MvPolynomial (Option ι) K :=
      fun i ↦ match i with
      | none => X none * C b⁻¹
      | some j => X (some j)
    refine (Expansion.basic (aeval u P)).congr ?_
    intro n _ x
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have he : (fun i ↦ aeval (consPoint x v) (u i)) = consPoint (x / algebraMap K _ b) v := by
      funext i
      cases i with
      | none =>
        simp only [u, map_mul, aeval_X, aeval_C, map_inv₀]
        exact (div_eq_mul_inv _ _).symm
      | some j => exact aeval_X _ _
    rw [comp_aeval_apply, he]
  | sub _ _ ih ig => exact ih.sub ig
  | scale hb _ ih => exact ih.scale hb
  | congr _ he ih => exact ih.congr fun n hn _ ↦ he n hn _

private lemma marked_regular (hψ : ψ ≠ 1) :
    RegularExpansion T (markedLegendreSheaf ι y) ∧
      flatLines ψ (puncturedDatum T (markedLegendreSheaf ι y)
        (markedLegendreSheaf_properties ι y).1.1).directImage.affineLineTraceFunction := by
  let F := (normSymPower (K := K) ι 1).constantTwist (columnSign y)
  have hf : Generated ψ 1 F := (Generated.sym.twist _).twist _
  obtain ⟨-, hl, h⟩ := hf.data hψ
  let D := puncturedDatum (punctures K) F hl
  have hx : Expansion (signedLegendreDatum ι y).directImage.affineLineTraceFunction := by
    refine (expand_div (h.exp.direct hl) y.val).congr ?_
    intro n _ x
    have hy : algebraMap K (galoisExtension K n) y.val ≠ 0 :=
      (map_ne_zero _).mpr y.ne_zero
    have he := dilateDatum_trace y D n (x / algebraMap K _ y.val)
    rw [mul_div_cancel₀ _ hy] at he
    exact he.symm
  let H := (markedLegendreSheaf_properties ι y).1.1
  have hc := column_all (signedLegendreDatum ι y) T (signedLegendreDatum_covers ι y (by simp))
  obtain ⟨P, ho, hp⟩ := signedLegendreDatum_exists_forward ι y hψ
  refine ⟨⟨_, hx, fun n _ z ↦ hc n z⟩, flat_congr (flat_of_open hp ho) T ?_⟩
  intro n _ x hgood
  let z := (puncturedAffineLinePointsEquiv K T (galoisExtension K n)).symm ⟨x, hgood⟩
  have eq := (direct_trace H n z).trans (hc n z)
  rw [show puncturedAffineLinePointsEquiv K T _ z = _ from Equiv.apply_symm_apply _ _] at eq
  exact eq.symm

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] in
private lemma linePoint_open (a : K) (S : Finset K) :
    (linePoint a).val ∈ (puncturedAffineLineOpen K S : Set (affineLine K)) ↔
      a ∉ S := by
  let L := galoisExtension K 1
  let z := (AffineSpace.fieldPointsEquiv K L).symm (algebraMap K L a)
  change z.val (IsLocalRing.closedPoint L) ∈ puncturedAffineLineOpen K S ↔ _
  rw [Subsingleton.elim (IsLocalRing.closedPoint L) (default : Spec (.of L)),
    mem_puncturedAffineLineOpen_iff]
  simp [z, (algebraMap K L).injective.eq_iff]

omit [DecidableEq K] [Fintype K] in
private lemma pull_euler [Finite K] (D : LisseOnDenseOpen K 2) (S : Finset K)
    (f : puncturedAffineLine K S ⟶ D.U) [f.IsOver (Spec (.of K))]
    (he : f ≫ D.j = puncturedAffineLineIncl K S) :
    compactlySupportedEulerChar D.directImage =
      compactlySupportedEulerChar ((upperStar f).obj D.sheaf) +
        ∑ a ∈ S, (rationalStalkRank D.directImage a : ℤ) := by
  obtain ⟨c⟩ := nonempty_iso_upperStar_obj_upperStar_obj f D.j
    (puncturedAffineLineIncl K S) he ((lowerStar D.j).obj D.sheaf)
  have d := (upperStar f).mapIso (upperStarDirectImageIso D.j D.sheaf)
  have hc := compactlySupportedEulerChar_congr c
  have hd := compactlySupportedEulerChar_congr d
  unfold LisseOnDenseOpen.directImage directImage
  have ha := compactlySupportedEulerChar_affineLine S ((lowerStar D.j).obj D.sheaf)
  omega

omit [DecidableEq K] in
private lemma column_euler (D : LisseOnDenseOpen K 2) (S : Finset K)
    (h : Set.range (puncturedAffineLineIncl K S) ⊆ Set.range D.j) :
    compactlySupportedEulerChar D.directImage = compactlySupportedEulerChar (columnSheaf D S h) +
      ∑ a ∈ S, (rationalStalkRank D.directImage a : ℤ) := by
  unfold columnSheaf
  exact pull_euler D S (columnInclusion D S h) (columnInclusion_comp D S h)

omit [DecidableEq K] in
private lemma column_euler_eq (D : LisseOnDenseOpen K 2) (S : Finset K)
    [IsSeparated (D.U ↘ Spec (.of K))] [QuasiCompact (D.U ↘ Spec (.of K))]
    (h : Set.range (puncturedAffineLineIncl K S) = Set.range D.j) :
    compactlySupportedEulerChar (columnSheaf D S h.le) =
      compactlySupportedEulerChar D.sheaf := by
  let e := IsOpenImmersion.isoOfRangeEq (puncturedAffineLineIncl K S) D.j h
  have : IsIso (columnInclusion D S h.le) := inferInstanceAs (IsIso e.hom)
  unfold columnSheaf
  exact compactlySupportedEulerChar_upperStar_of_isIso (columnInclusion D S h.le) D.sheaf

private lemma original_euler :
    compactlySupportedEulerChar (columnSheaf (signedLegendreDatum ι y) {0, y.val}
      (signedLegendreDatum_covers ι y le_rfl)) = -2 := by
  have h := (range_puncturedAffineLineIncl K {0, y.val}).trans
    (signedLegendreDatum_properties ι y).1.symm
  rw [column_euler_eq (signedLegendreDatum ι y) _ h]
  change compactlySupportedEulerChar
    ((normSymPower (K := K) ι 1).constantTwist (columnSign y)) = -2
  have h₀ := LegendreSymEuler.eulerChar_legendreSymPower_two K 1
  norm_num at h₀
  exact (TameEulerChar.eulerChar_constantTwist (normSymPower ι 1) (columnSign y)).trans
    ((TameEulerChar.eulerChar_constantTwist (legendreSymPower K 2 1)
      (MellinMultConv.halfTwist K 2 ι ^ 1)).trans h₀)

private lemma marked_euler :
    compactlySupportedEulerChar (markedLegendreSheaf ι y) = if y = 1 then -2 else -4 := by
  let D := signedLegendreDatum ι y
  have h := column_euler D {0, y.val} (signedLegendreDatum_covers ι y le_rfl)
  have k : compactlySupportedEulerChar D.directImage =
      compactlySupportedEulerChar (markedLegendreSheaf ι y) +
        ∑ a ∈ T, (rationalStalkRank D.directImage a : ℤ) :=
    column_euler D T (signedLegendreDatum_covers ι y (by simp))
  rw [original_euler] at h
  split_ifs with hy
  · have e : T = ({0, y.val} : Finset K) := by simp [hy]
    have he : ∑ a ∈ T, (rationalStalkRank D.directImage a : ℤ) =
        ∑ a ∈ ({0, y.val} : Finset K), (rationalStalkRank D.directImage a : ℤ) := by rw [e]
    omega
  have ha : (1 : K) ∉ ({0, y.val} : Finset K) := by
    simp [show (1 : K) ≠ y.val from fun e ↦ hy (Units.ext e.symm)]
  have hx : (linePoint (1 : K)).val ∈ Set.range D.j := by
    unfold D
    rw [(signedLegendreDatum_properties ι y).1, linePoint_open]
    exact ha
  obtain ⟨z, hz⟩ := (D.U ↘ Spec (.of K)).exists_mem_finitePoints
  have hr : rationalStalkRank D.directImage 1 = 2 :=
    (point_rank D.directImage 1).trans ((rank_on_open D _ hx ⟨z, hz⟩).trans
      ((signedLegendreDatum_properties ι y).2.2.2.2 _))
  have he : ∑ a ∈ T, (rationalStalkRank D.directImage a : ℤ) =
      2 + ∑ a ∈ ({0, y.val} : Finset K), (rationalStalkRank D.directImage a : ℤ) := by
    rw [Finset.insert_comm, Finset.sum_insert ha, hr]
    norm_num
  omega

/-- The extra mark costs two in the Euler characteristic unless it coincides with the
moving puncture. The four masks preserve the Euler characteristic on this open. -/
theorem maskedSignedLegendreDatum_euler :
    compactlySupportedEulerChar (maskedSignedLegendreDatum ι y b₀ b₁).sheaf =
      if y = 1 then -2 else -4 := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  exact ((marked_regular ι y hψ).1.masked (maskSet_subset_moving y b₀ b₁)).2.trans
    (marked_euler ι y)

omit [DecidableEq K] in
private lemma present_step {S : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
    {hF : F.IsLisse} (hψ : ψ ≠ 1) (hf : RegularExpansion S F)
    (ht : flatLines ψ (puncturedDatum S F hF).directImage.affineLineTraceFunction)
    (hg : F.IsGeometricallyIrreducible) (hw : F.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ z, Module.finrank E (F.stalk z).carrier = 2)
    (hc : -4 ≤ compactlySupportedEulerChar F) :
    ∃ (P : LisseOnDenseOpen K 2) (G : WeilSheaf K 2 (puncturedAffineLine K S)) (hG : G.IsLisse),
      (puncturedDatum S F hF).IsFourierPartner ψ P ∧
      (gmOpen K : Set _) ⊆ Set.range P.j.base ∧
      P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S G hG) ∧
      correctionRank P ≤ 6 ∧
      (∀ z, Module.finrank E (G.stalk z).carrier ≤ 6) ∧
      ∀ z, Module.finrank E (G.stalk z).carrier + correctionRank P =
        2 + Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier := by
  let D := puncturedDatum S F hF
  obtain ⟨z, hz⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨R, _, hp, -⟩ := exists_middleConvolution_geometricallyIrreducible
    (D := D) hψ hg (hr ⟨z, hz⟩).ge hw
  obtain ⟨a, ha⟩ := (R.U ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨P, ho, ⟨e⟩⟩ := exists_presentation_of_full_rank R (gmOpen K) ⟨a, ha⟩
    (fun x hx ↦ full_of_flat hp ht x hx _)
  have hq := change_partner hp e
  obtain ⟨W, hi⟩ := exists_inverseFourierPartner_of_two_le_finrank (D := D)
    hψ hg
    (hr ⟨z, hz⟩).ge hw hq
  obtain ⟨G, hG, hI⟩ := exists_punctured_partner hi S
    (NecklaceSealingComplete.full_output hψ hf hq hi ho)
  have he := compactlySupportedEulerChar_puncturedAffineLine F
  have hd := eulerChar_directImage_fourierPartner hq
  have hs : 0 ≤ ∑ a ∈ S,
      (rationalStalkRank ((lowerStar (puncturedAffineLineIncl K S)).obj F) a : ℤ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h₀ : Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier ≤ 4 := by
    change _ = compactlySupportedEulerChar D.directImage - _ at he
    omega
  have hb (v : (puncturedAffineLine K S).finitePoints) :
      Module.finrank E (G.stalk v).carrier + correctionRank P =
        2 + Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier := by
    rw [correctionRank_eq_finrank_origin ho]
    have h := NecklaceSealing.rank_open hf hψ hq hI ho v
    rw [hr] at h
    exact h
  refine ⟨P, G, hG, hq, ho, hI, ?_, fun v ↦ ?_, hb⟩
  · have := hb ⟨z, hz⟩
    omega
  · have := hb v
    omega

omit [DecidableEq K] [Fintype K] in
private lemma normalized_pure [Finite K] {D P W : LisseOnDenseOpen K 2} (hψ : ψ ≠ 1)
    (hg : D.sheaf.IsGeometricallyIrreducible) (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hp : D.IsFourierPartner ψ P) (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) :
    (KatzMC.normalize W).sheaf.IsPunctuallyPureOfWeight ι 0 := by
  have hP := pure_fourierPartner hψ (isIrreducibleLisse_of_geometricallyIrreducible hg) hw hp
  have hT := KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P hP
  have h := isGeometricallyIrreducible_kummerTwist_sheaf
    (isGeometricallyIrreducible_fourierPartner hψ hg hp)
  have hwW := pure_fourierPartner (inv_ne_one.mpr hψ)
    (isIrreducibleLisse_of_geometricallyIrreducible h) hT hi
  rw [add_assoc, one_add_one_eq_two] at hwW
  exact KatzMC.isPunctuallyPureOfWeight_normalize hwW

/-- Both transforms have presentations on the prescribed opens. The rank balance records
the exact obstruction to separating the output from the input by rank. -/
theorem maskedSignedLegendreDatum_presented (hψ : ψ ≠ 1) :
    ∃ (P : LisseOnDenseOpen K 2) (G : WeilSheaf K 2 (puncturedAffineLine K T)) (hG : G.IsLisse),
      (maskedSignedLegendreDatum ι y b₀ b₁).IsFourierPartner ψ P ∧
      (gmOpen K : Set _) ⊆ Set.range P.j.base ∧
      P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum T G hG) ∧
      correctionRank P ≤ 6 ∧
      (∀ z, Module.finrank E (G.stalk z).carrier ≤ 6) ∧
      ∀ z, Module.finrank E (G.stalk z).carrier + correctionRank P =
        2 + Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier := by
  obtain ⟨hf, ht⟩ := marked_regular ι y hψ
  have hm := maskSet_subset_moving y b₀ b₁
  have hl := (markedLegendreSheaf_properties ι y).1.1
  have hflat := flat_masked hψ hm hl hf ht
  obtain ⟨_, _, hg, hw, hr⟩ := maskedSignedLegendreDatum_properties ι y b₀ b₁
  have hc : -4 ≤ compactlySupportedEulerChar (maskedSignedLegendreDatum ι y b₀ b₁).sheaf := by
    rw [maskedSignedLegendreDatum_euler]
    split_ifs <;> norm_num
  exact present_step ι (hF := isLisse_maskTwistOnPunctured T _ hm hl)
    hψ (hf.masked hm).1 hflat hg hw hr hc

/-- Uniform one-step approximation for every mask and every column, including the collision.
The trace includes the quadratic Gauss phase in addition to the weight normalization. -/
theorem maskedSignedLegendreDatum_uniform_step (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1) :
    ∃ W : LisseOnDenseOpen K 2,
      KatzMC.IsMiddleConvolutionPartner ψ (maskedSignedLegendreDatum ι y b₀ b₁) W ∧
      Set.range W.j = (puncturedAffineLineOpen K T : Set (affineLine K)) ∧
      (KatzMC.normalize W).sheaf.IsGeometricallyIrreducible ∧
      (KatzMC.normalize W).sheaf.IsPunctuallyPureOfWeight ι 0 ∧
      (∀ z, Module.finrank E (W.sheaf.stalk z).carrier ≤ 6) ∧
      torusL2 (U *ᵥ (maskMat K b₀ b₁ *ᵥ prepCol (Q) y) -
        fun x : Kˣ ↦ h_mc ι ψ W x) ≤ 2 / Real.sqrt N + 3 / q + 15 / Real.sqrt q := by
  obtain ⟨P, G, hG, hp, _, hi, hc, hr, -⟩ := maskedSignedLegendreDatum_presented ι y b₀ b₁ hψ
  obtain ⟨_, _, hg, hw, -⟩ := maskedSignedLegendreDatum_properties ι y b₀ b₁
  have hm : KatzMC.IsMiddleConvolutionPartner ψ (maskedSignedLegendreDatum ι y b₀ b₁)
      (puncturedDatum T G hG) := ⟨P, hp, hi⟩
  refine ⟨_, hm, range_puncturedAffineLineIncl K T,
    (isGeometricallyIrreducible_middleConvolution hψ hg hm).2,
    normalized_pure ι hψ hg hw hp hi, hr, ?_⟩
  refine (maskedSignedLegendreDatum_step ι y b₀ b₁ hq hψ hp hi (r := 3)
    (by decide) hc).trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity)))
  have h : (({1, (y : K)} : Finset K).card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_insert_le (1 : K) {y.val}).trans (by simp)
  push_cast
  linarith

end Propagation

section Schur

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]

variable {S : Finset K} {F G : WeilSheaf K 2 (puncturedAffineLine K S)} {r t : ℕ}
variable {ι}
local notation "Y" => puncturedAffineLine K S

open ProEtale
attribute [local instance] Sheaf.symmetricCategory

/-- Distinct constant ranks preclude an isomorphism on the geometric fiber. -/
theorem moving_not_iso_of_rank_ne
    (hr : ∀ x, Module.finrank E (F.stalk x).carrier = r)
    (ht : ∀ x, Module.finrank E (G.stalk x).carrier = t) (hne : r ≠ t) :
    ¬ Nonempty (F.obj.carrier ≅ G.obj.carrier) := by
  rintro ⟨e⟩
  obtain ⟨a, ha⟩ := (Y ↘ Spec (.of K)).exists_mem_finitePoints
  let x : (Y).finitePoints := ⟨a, ha⟩
  let z := (Y ↘ Spec (.of K)).geometricFiberPointOfFinitePoint x
  exact hne ((hr x).symm.trans
    ((WeilCoefficients.linearEquivOfIso ((geometricStalkFunctor 2 z).mapIso e)).finrank_eq.trans
      (ht x)))

private lemma coinvariants_of_hom_dual
    (hF : F.IsLisse) (hG : G.IsLisse)
    (hh : Subsingleton (F.obj.carrier ⟶ (G.dual hG).obj.carrier)) :
    Subsingleton ((F.tensorObj G hF).geometricCoinvariants (hF.tensorObj hG)).carrier := by
  let A := AdicSheaf.unit 2 (Y ↘ Spec (.of K)).geometricFiber
  let D := (F.tensorObj G hF).dual (hF.tensorObj hG)
  have hl : IsAdicLisseSheaf F.obj.carrier := hF
  have hc : IsIso (Mod.ihomIhomComparison F.obj.carrier A G.obj.carrier A) :=
    hl.isIso_ihomIhomComparison A G.obj.carrier A
  let e : D.obj.carrier ≅ (Mod.ihom F.obj.carrier).obj (G.dual hG).obj.carrier :=
    @asIso _ _ _ _ _ hc ≪≫
      (Mod.ihom F.obj.carrier).mapIso
        ((Mod.ihomMapIso (Mod.ihomRegularIso.app G.obj.carrier)).symm.app A)
  let u : (A ⟶ D.obj.carrier) ≃ (F.obj.carrier ⟶ (G.dual hG).obj.carrier) :=
    (Iso.homCongr (Iso.refl A) e).trans
      (Mod.transposeEquiv.trans (Iso.homCongr (Iso.refl _) (Mod.ihomRegularIso.app _)))
  have : Subsingleton (A ⟶ D.obj.carrier) := u.injective.subsingleton
  have : Subsingleton D.globalSections.carrier :=
    (bijective_globalSectionOfModHom D.obj.carrier).surjective.subsingleton
  change Subsingleton (Module.Dual E D.globalSections.carrier)
  infer_instance

/-- Schur's lemma and biduality eliminate the top cohomology of the cross term. -/
private lemma moving_coinvariants_dual
    (hF : F.IsGeometricallyIrreducible) (hG : G.IsGeometricallyIrreducible)
    (hne : ¬ Nonempty (F.obj.carrier ≅ G.obj.carrier)) :
    Subsingleton ((F.tensorObj (G.dual hG.1) hF.1).geometricCoinvariants
      ((show F.IsLisse from hF.1).tensorObj (show G.IsLisse from hG.1).dual)).carrier := by
  let := Fintype.ofFinite K
  have : IrreducibleSpace (Y ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S F hF.1).irreducibleSpace_geometricFiber
  have h : IsIrreducibleAdicLocalSystem F.obj.carrier := hF
  obtain ⟨d⟩ := nonempty_iso_dual_dual G hG.1
  have : Subsingleton (F.obj.carrier ⟶ G.obj.carrier) := by
    refine subsingleton_of_forall_eq 0 fun f ↦ ?_
    by_contra hf
    have := h.isIso_of_ne_zero hG f hf
    exact hne ⟨asIso f⟩
  let e : G.obj.carrier ≅ ((G.dual hG.1).dual (show G.IsLisse from hG.1).dual).obj.carrier :=
    (WeilSheaf.carrierFunctor K 2 Y).mapIso d
  exact coinvariants_of_hom_dual hF.1 (show G.IsLisse from hG.1).dual
    (Iso.homCongr (Iso.refl F.obj.carrier) e.symm).injective.subsingleton

/-- A nonzero bilinear pairing between simple local systems is perfect. -/
private lemma moving_coinvariants
    (hF : F.IsGeometricallyIrreducible) (hG : G.IsGeometricallyIrreducible)
    (hne : ¬ Nonempty (F.obj.carrier ≅ (G.dual hG.1).obj.carrier)) :
    Subsingleton ((F.tensorObj G hF.1).geometricCoinvariants
      ((show F.IsLisse from hF.1).tensorObj hG.1)).carrier := by
  let := Fintype.ofFinite K
  have : IrreducibleSpace (Y ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S F hF.1).irreducibleSpace_geometricFiber
  have h : IsIrreducibleAdicLocalSystem F.obj.carrier := hF
  have k : IsIrreducibleAdicLocalSystem G.obj.carrier := hG
  refine coinvariants_of_hom_dual hF.1 hG.1 (subsingleton_of_forall_eq 0 fun f ↦ ?_)
  by_contra hf
  have := h.mono_of_ne_zero (show G.IsLisse from hG.1).dual f hf
  have hm := k.mono_of_ne_zero (show F.IsLisse from hF.1).dual (Mod.transpose f)
    (mt (Mod.transpose_eq_zero_iff f).mp hf)
  have he := @IsAdicLisseSheaf.epi_transpose 2 _ _ _ _ _ k.1 h.1 (Mod.transpose f) hm
  have : Epi f := (Mod.transpose_transpose f) ▸ he
  have := isIso_of_mono_of_epi f
  exact hne ⟨asIso f⟩

end Schur

section Pairing

variable {S : Finset K} {F G : WeilSheaf K 2 (puncturedAffineLine K S)}
variable {ι}

local notation "b₁" H:max =>
  (Module.finrank E (FrobeniusModule.carrier (WeilSheaf.compactlySupportedCohomology H 1)) : ℝ)

private lemma sum_movingTrace_le (h0 : (0 : K) ∈ S) (h : F.IsLisse)
    (w : F.IsPunctuallyPureOfWeight ι 0)
    (hc : Subsingleton (F.geometricCoinvariants h).carrier) :
    |∑ x, movingTrace ι F x| ≤ b₁ F * Real.sqrt q := by
  have hb := norm_sum_puncturedAffineLine_le_finrank_h1 h hc w
  rw [Nat.card_eq_fintype_card, zero_add, ← Real.sqrt_eq_rpow] at hb
  refine le_trans ?_ ((Complex.abs_re_le_norm _).trans hb)
  rw [Finset.sum_filter_of_ne (by intro x _ hx h'; exact hx (by simp [h'])),
    sum_eq_zero_add_sum_units (K := K), dite_eq_right (not_not.mpr h0), zero_add, Complex.re_sum]
  simp only [movingTrace, h_raw, one_mul, apply_dite Complex.re, Complex.zero_re, le_refl]

private lemma moving_mul (hF : F.IsLisse) (hG : G.IsLisse)
    (wg : G.IsPunctuallyPureOfWeight ι 0) (x : Kˣ) :
    movingTrace ι F x * movingTrace ι G x =
      (movingTrace ι (F.tensorObj G hF) x +
        movingTrace ι (F.tensorObj (G.dual hG) hF) x) / 2 := by
  simp only [movingTrace, h_raw]
  split_ifs
  · simp
  · simp only [one_mul, traceFunction_tensorObj, map_mul,
    map_traceFunction_dual hG wg, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

/-- The mean of the two first Betti numbers in the real pairing. -/
def movingBetti (F G : WeilSheaf K 2 (puncturedAffineLine K S))
    (hF : F.IsLisse) (hG : G.IsLisse) : ℝ :=
  (b₁ (F.tensorObj G hF) + b₁ (F.tensorObj (G.dual hG) hF)) / 2

theorem abs_npair_movingTrace_le (h0 : (0 : K) ∈ S)
    (hF : F.IsGeometricallyIrreducible) (hG : G.IsGeometricallyIrreducible)
    (wf : F.IsPunctuallyPureOfWeight ι 0) (wg : G.IsPunctuallyPureOfWeight ι 0)
    (hne : ¬ Nonempty (F.obj.carrier ≅ G.obj.carrier))
    (hd : ¬ Nonempty (F.obj.carrier ≅ (G.dual hG.1).obj.carrier)) :
    |npair (movingTrace ι F) (movingTrace ι G)| ≤
      movingBetti F G hF.1 hG.1 * Real.sqrt q / N := by
  have hl : G.IsLisse := hG.1
  have h := sum_movingTrace_le h0 ((show F.IsLisse from hF.1).tensorObj hl)
    (show (F.tensorObj G hF.1).IsPunctuallyPureOfWeight ι 0 by
      simpa only [add_zero] using wf.tensorObj hF.1 wg) (moving_coinvariants hF hG hd)
  have k := sum_movingTrace_le h0 ((show F.IsLisse from hF.1).tensorObj hl.dual)
    (show (F.tensorObj (G.dual hl) hF.1).IsPunctuallyPureOfWeight ι 0 by
      simpa only [neg_zero, add_zero] using wf.tensorObj hF.1 (wg.dual hl))
    (moving_coinvariants_dual hF hG hne)
  simp_rw [npair, moving_mul hF.1 hG.1 wg]
  rw [← Finset.sum_div, Finset.sum_add_distrib, inv_mul_eq_div, abs_div,
    abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ N), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold movingBetti
  rw [div_mul_eq_mul_div, add_mul]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h k)) (by norm_num)

end Pairing

section Columns

/-- A weight-zero stage on an arbitrary punctured line. -/
structure MovingStage {S : Finset K} (F : WeilSheaf K 2 (puncturedAffineLine K S))
    (r : ℕ) (v : Kˣ → ℝ) (ε : ℝ) : Prop where
  geom : F.IsGeometricallyIrreducible
  pure : F.IsPunctuallyPureOfWeight ι 0
  rank : ∀ z, Module.finrank E (F.stalk z).carrier = r
  approx : torusL2 (movingTrace ι F - v) ≤ ε

/-- Present a dense-open datum on any smaller punctured line. -/
theorem movingStage_of_datum (D : LisseOnDenseOpen K 2) (S : Finset K)
    (h : Set.range (puncturedAffineLineIncl K S) ⊆ Set.range D.j)
    {r : ℕ} {v : Kˣ → ℝ} {ε : ℝ}
    (hg : D.sheaf.IsGeometricallyIrreducible) (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ z, Module.finrank E (D.sheaf.stalk z).carrier = r)
    (he : torusL2 (movingTrace ι (columnSheaf D S h) - v) ≤ ε) :
    MovingStage ι (columnSheaf D S h) r v ε := by
  obtain ⟨a, b, c⟩ := columnSheaf_properties D S h hg hw hr
  exact ⟨a, b, c, he⟩

/-- Each good column uses its own common open. The two ranks can depend on the column. -/
theorem abs_openPathNormTrace_of_moving_data (hq : Fintype.card K % 4 = 1) (w : OpenPath)
    {A : Matrix Kˣ Kˣ ℝ} {δ ε₀ ε₁ B : ℝ} (hA : GramDefect A δ) (Bad : Finset Kˣ)
    (S : Kˣ → Finset K) (F G : (y : Kˣ) → WeilSheaf K 2 (puncturedAffineLine K (S y)))
    (r t : Kˣ → ℕ) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁) (hB : 0 ≤ B)
    (h0 : ∀ y ∉ Bad, (0 : K) ∈ S y)
    (p : ∀ y ∉ Bad, MovingStage ι (F y) (r y) (prepCol A y) ε₀)
    (u : ∀ y ∉ Bad, MovingStage ι (G y) (t y) (evalOpenPath K hq w *ᵥ prepCol A y) ε₁)
    (hn : ∀ y, ∀ hy : y ∉ Bad, ¬ Nonempty ((F y).obj.carrier ≅ (G y).obj.carrier) ∧
      ¬ Nonempty ((F y).obj.carrier ≅ ((G y).dual (u y hy).geom.1).obj.carrier))
    (hb : ∀ y, ∀ hy : y ∉ Bad, movingBetti (F y) (G y) (p y hy).geom.1 (u y hy).geom.1 ≤ B) :
    |openPathNormTrace K hq w| ≤
      Bad.card * openPathNormBound w / (q - 1) +
        (openPathNormBound w * ε₀ + (1 + ε₀) * ε₁ + B * Real.sqrt q / N) +
        openPathNormBound w * δ / (q - 1) := by
  refine abs_openPathNormTrace_le_of_sheaf_columns hq w hA Bad
    (fun y ↦ movingTrace ι (F y)) (fun y ↦ movingTrace ι (G y)) hε₀ hε₁ (by positivity)
    (fun y hy ↦ by rw [torusL2_sub_comm]; exact (p y hy).approx)
    (fun y hy ↦ by rw [torusL2_sub_comm]; exact (u y hy).approx) ?_
  intro y hy
  refine (abs_npair_movingTrace_le (h0 y hy) (p y hy).geom (u y hy).geom
    (p y hy).pure (u y hy).pure (hn y hy).1 (hn y hy).2).trans ?_
  gcongr
  exact hb y hy

/-- The initial presentation keeps the value at one unless the column itself is one. -/
def initialColumn (y : Kˣ) : WeilSheaf K 2 (puncturedAffineLine K {0, (y : K)}) :=
  columnSheaf (signedLegendreDatum ι y) _ (signedLegendreDatum_covers ι y le_rfl)

theorem initialColumn_trace (y : Kˣ) :
    movingTrace ι (initialColumn ι y) = dilatedLegendreSheafTrace ι y := by
  funext x
  rw [← signedLegendreDatum_trace, movingTrace, h_raw]
  by_cases h : x = y
  · simp [h]
  have hx : (x : K) ∉ ({0, (y : K)} : Finset K) := by
    simp [show (x : K) ≠ y from fun e ↦ h (Units.ext e)]
  rw [dite_eq_left hx, ite_eq_right h, one_mul, initialColumn, columnSheaf_trace]
  rfl

theorem initialColumn_stage (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    MovingStage ι (initialColumn ι y) 2 (prepCol (Q) y) (3 / q) := by
  obtain ⟨_, _, hg, hw, hr⟩ := signedLegendreDatum_properties ι y
  refine movingStage_of_datum ι (signedLegendreDatum ι y) _ (signedLegendreDatum_covers ι y
    le_rfl) hg hw hr ?_
  change torusL2 (movingTrace ι (initialColumn ι y) - _) ≤ _
  rw [initialColumn_trace]
  exact torusL2_dilatedLegendreSheafTrace_sub_le_div_card ι hq y

/-- Rank separation suffices at the endpoint of the path. The mean Betti bound and
the terminal approximation are explicit hypotheses. -/
theorem abs_openPathNormTrace_of_dilated_columns (hq : Fintype.card K % 4 = 1) (w : OpenPath)
    (G : (y : Kˣ) → WeilSheaf K 2 (puncturedAffineLine K {0, (y : K)})) (t : Kˣ → ℕ)
    {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (u : ∀ y, y ≠ 1 → MovingStage ι (G y) (t y) (evalOpenPath K hq w *ᵥ prepCol (Q) y) ε)
    (ht : ∀ y, y ≠ 1 → 2 ≠ t y)
    (hb : ∀ y, ∀ hy : y ≠ 1, movingBetti (initialColumn ι y) (G y)
      (initialColumn_stage ι hq y).geom.1 (u y hy).geom.1 ≤ B) :
    |openPathNormTrace K hq w| ≤
      openPathNormBound w / (q - 1) +
        (openPathNormBound w * (3 / q) + (1 + 3 / q) * ε + B * Real.sqrt q / N) +
          openPathNormBound w * 5 / (q - 1) := by
  have h := abs_openPathNormTrace_of_moving_data ι hq w (gramDefect_conf_mask_conf hq) {1}
    (fun y ↦ {0, (y : K)}) (initialColumn ι) G (fun _ ↦ 2) t (by positivity) hε hB
    (fun _ _ ↦ by simp) (fun y _ ↦ initialColumn_stage ι hq y)
    (fun y hy ↦ u y (by simpa using hy)) (fun y hy ↦ by
      have hne : y ≠ 1 := by simpa using hy
      have p := initialColumn_stage ι hq y
      have v := u y hne
      exact ⟨moving_not_iso_of_rank_ne p.rank v.rank (ht y hne),
        moving_not_iso_of_rank_ne p.rank
          (fun z ↦ (finrankStalk_dual v.geom.1 z).trans (v.rank z)) (ht y hne)⟩)
    (fun y hy ↦ hb y (by simpa using hy))
  simpa only [Finset.card_singleton, Nat.cast_one, one_mul] using h

end Columns

section Reflection

open AppendixASymOne
attribute [local instance] extensionFintype extensionDecidableEq

local notation "L" n:max => galoisExtension K n
local notation "Y" => legendreBase K
local notation "H" s:max => normSymPower (K := K) ι s
local notation "P" n:max => Scheme.Hom.fieldPoints (legendreBase K ↘ Spec (CommRingCat.of K)) (L n)

private lemma sym_add (a : E) (s t : ℕ) :
    symTrace a 1 (s + t + 2) =
      symTrace a 1 (s + 1) * symTrace a 1 (t + 1) - symTrace a 1 s * symTrace a 1 t := by
  induction t using Nat.twoStepInduction with
  | zero => simp [symTrace, mul_comm]
  | one =>
    rw [symTrace, symTrace]
    norm_num [symTrace]
    ring
  | more t h k =>
    rw [show s + (t + 2) + 2 = (s + t + 2) + 2 by omega, symTrace,
      show s + t + 2 + 1 = s + (t + 1) + 2 by omega, k, h,
      symTrace, symTrace, symTrace]
    ring

private lemma sym_scale (a d c : E) (hc : c ^ 2 * d = 1) (s : ℕ) :
    c ^ s * symTrace a d s = symTrace (c * a) 1 s := by
  induction s using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]
  | more s h k =>
    rw [symTrace, symTrace, ← h, ← k, pow_add, pow_succ]
    linear_combination -c ^ s * symTrace a d s * hc

omit [DecidableEq K] in
private lemma sym_value {n : ℕ} (hn : n ≠ 0) (s : ℕ) (z : P n) :
    (H s).traceFunction n z =
      symTrace ((MellinMultConv.halfTwist K 2 ι : E) ^ n * legFn (coord n z)) 1 s := by
  let c : E := MellinMultConv.halfTwist K 2 ι
  have hc : c ^ 2 * Fintype.card K = 1 := by
    apply ι.injective
    rw [map_mul, map_pow, map_natCast, map_one, MellinMultConv.map_halfTwist, inv_pow,
      ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast,
      inv_mul_cancel₀ (by positivity)]
  have hd : (c ^ n) ^ 2 * Fintype.card (L n) = 1 := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K _ hn, Nat.card_eq_fintype_card,
      Nat.cast_pow, ← pow_mul, mul_comm n, pow_mul, ← mul_pow, hc, one_pow]
  let e := puncturedAffineLinePointsEquiv K (punctures K) (L n)
  have h := LegendreSymEuler.trace_sym K s hn (e z).val (e z).property
  rw [show (⟨(e z).val, (e z).property⟩ : {x : L n // ∀ a ∈ punctures K,
    x ≠ algebraMap K (L n) a}) = e z from rfl, Equiv.symm_apply_apply] at h
  rw [normSymPower, traceFunction_constantTwist, h, Units.val_pow_eq_pow_val, ← pow_mul,
    mul_comm s, pow_mul]
  exact sym_scale _ _ _ hd _

omit [DecidableEq K] in
private lemma sym_real {n : ℕ} (hn : n ≠ 0) (s : ℕ) (z : P n) :
    (starRingEnd ℂ) (ι ((H s).traceFunction n z)) = ι ((H s).traceFunction n z) := by
  rw [sym_value ι hn]
  induction s using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace, legFn, MellinMultConv.map_halfTwist]
  | more s h k =>
    rw [symTrace, one_mul, map_sub, map_mul, map_sub, map_mul, h, k]
    simp [legFn, MellinMultConv.map_halfTwist]

omit [DecidableEq K] in
private lemma reflected_value {m : ℕ} (hm : 0 < m) (s : ℕ) (z : P(2 * m)) :
    (openOneSubSheaf (H s)).traceFunction (2 * m) z = (H s).traceFunction (2 * m) z := by
  have hn : 2 * m ≠ 0 := by omega
  have hq : Fintype.card (L (2 * m)) % 4 = 1 := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K _ hn, Nat.card_eq_fintype_card,
      pow_mul, Nat.pow_mod]
    have ho := FiniteField.odd_card_of_char_ne_two (Fact.out : ringChar K ≠ 2)
    have ht : Fintype.card K % 4 = 1 ∨ Fintype.card K % 4 = 3 := by omega
    rw [show Fintype.card K ^ 2 % 4 = 1 by
      rw [Nat.pow_mod]; rcases ht with ht | ht <;> rw [ht]]
    simp
  have hx : coord _ ((mobiusOneSub K).mapFieldPoints (L (2 * m)) z) = 1 - coord _ z :=
    baseCoord_mobiusOneSub _ z
  have hneg : quadraticChar (L (2 * m)) (-1) = 1 :=
    quadraticChar_neg_one_of_isSquare (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  rw [openOneSubSheaf, traceFunction_upperStar, sym_value ι hn, sym_value ι hn, hx,
    legFn, legFn, legSum_one_sub hneg]

omit [DecidableEq K] in
private lemma sym_bound (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℝ, ∀ m : ℕ, 0 < m →
      ‖ι (∑ᶠ z, (H s).traceFunction (2 * m) z)‖ ≤ C * q ^ m := by
  obtain ⟨hl, hg, hw, hr⟩ := dilatedLegendreDatum_properties (K := K) ι 1 s
  have : IrreducibleSpace (Y ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum _ (H s) hl).irreducibleSpace_geometricFiber
  have hc := subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank
    (F := H s) hg (show 2 ≤ Module.finrank E ((H s).stalk (LegendreIrred.minusOne K)).carrier
      from (show 2 ≤ s + 1 by omega).trans_eq (hr _).symm)
  refine ⟨Module.finrank E ((H s).compactlySupportedCohomology 1).carrier, fun m hm ↦ ?_⟩
  have h := norm_sum_traceFunction_le_finrank_h1_of_isPunctuallyPureOfWeight hl hc hw
    (by omega : 2 * m ≠ 0)
  rw [Nat.card_eq_fintype_card, zero_add, ← Real.sqrt_eq_rpow, pow_mul,
    Real.sq_sqrt (by positivity)] at h
  exact h

omit [DecidableEq K] in
private lemma sym_square_large (s : ℕ) (C : ℝ)
    (h : ∀ m : ℕ, 0 < m →
      ‖ι (∑ᶠ z, (H s).traceFunction (2 * m) z ^ 2)‖ ≤ C * q ^ m) : False := by
  induction s generalizing C with
  | zero =>
    have hq : 1 < q := by exact_mod_cast Fintype.one_lt_card
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (|C| + 3) hq
    have hp : 0 < m := Nat.pos_of_ne_zero fun e ↦ by
      rw [e, pow_zero] at hm
      linarith [abs_nonneg C]
    have hn : 2 * m ≠ 0 := by omega
    have hu := h m hp
    rw [LegendreIrred.sum_coords K _ (fun _ ↦ (1 : E)) (fun a h₀ h₁ ↦ by
      rw [sym_value ι hn, symTrace, one_pow]), Finset.sum_const, nsmul_eq_mul, mul_one,
      map_natCast, Complex.norm_natCast] at hu
    have hc := congrArg (Int.cast : ℤ → ℝ) (LegendreIrred.good_card (K := L (2 * m)))
    push_cast at hc
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K _ hn, Nat.card_eq_fintype_card,
      Nat.cast_pow, pow_mul'] at hc
    nlinarith [le_abs_self C, abs_nonneg C, mul_lt_mul_of_pos_right
      (show C + 3 < q ^ m by linarith [le_abs_self C]) (show 0 < q ^ m by positivity)]
  | succ s ih =>
    obtain ⟨B, hb⟩ := sym_bound (K := K) ι (s + s + 2) (by omega)
    refine ih (C + B) fun m hm ↦ ?_
    have hn : 2 * m ≠ 0 := by omega
    have he (z : P(2 * m)) : (H s).traceFunction (2 * m) z ^ 2 =
        (H (s + 1)).traceFunction (2 * m) z ^ 2 - (H (s + s + 2)).traceFunction (2 * m) z := by
      simp only [sym_value ι hn, sym_add _ s s]
      ring
    classical
    have : Finite (L (2 * m)) := Module.finite_of_finite K
    let := Fintype.ofFinite (P(2 * m))
    simp_rw [he]
    rw [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, ← finsum_eq_sum_of_fintype,
      ← finsum_eq_sum_of_fintype, map_sub, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h m hm) (hb m hm))

omit [DecidableEq K] in
private lemma tensor_bound {F G : WeilSheaf K 2 (legendreBase K)}
    (hf : F.IsGeometricallyIrreducible) (hg : G.IsGeometricallyIrreducible)
    (wf : F.IsPunctuallyPureOfWeight ι 0) (wg : G.IsPunctuallyPureOfWeight ι 0)
    (hn : ¬ Nonempty (F.obj.carrier ≅ G.obj.carrier)) :
    ∃ C : ℝ, ∀ m : ℕ, 0 < m →
      ‖ι (∑ᶠ z, (F.tensorObj (G.dual hg.1) hf.1).traceFunction (2 * m) z)‖ ≤ C * q ^ m := by
  have hl : G.IsLisse := hg.1
  let A := F.tensorObj (G.dual hl) hf.1
  have ha : A.IsPunctuallyPureOfWeight ι 0 := by
    simpa only [neg_zero, add_zero] using wf.tensorObj hf.1 (wg.dual hl)
  have hc := subsingleton_geometricCoinvariants_tensor_dual_of_not_iso hf hg hn
  refine ⟨Module.finrank E (A.compactlySupportedCohomology 1).carrier, fun m hm ↦ ?_⟩
  have h := norm_sum_traceFunction_le_finrank_h1_of_isPunctuallyPureOfWeight
    ((show F.IsLisse from hf.1).tensorObj hl.dual) hc ha (by omega : 2 * m ≠ 0)
  rw [Nat.card_eq_fintype_card, zero_add, ← Real.sqrt_eq_rpow, pow_mul,
    Real.sq_sqrt (by positivity)] at h
  exact h

omit [DecidableEq K] in
private lemma reflection_iso (s : ℕ) :
    Nonempty ((H s).obj.carrier ≅ (openOneSubSheaf (H s)).obj.carrier) := by
  have hf : (H s).IsGeometricallyIrreducible :=
    LegendreSymIrred.isGeometricallyIrreducible_legendreSymPower K 2 s
  have hw : (H s).IsPunctuallyPureOfWeight ι 0 :=
    (dilatedLegendreDatum_properties (K := K) ι 1 s).2.2.1
  have hg := isGeometricallyIrreducible_openOneSubSheaf hf
  have wg := isPunctuallyPureOfWeight_openOneSubSheaf hw
  by_contra hn
  obtain ⟨C, h⟩ := tensor_bound ι hf hg hw wg hn
  refine sym_square_large (K := K) ι s C fun m hm ↦ ?_
  specialize h m hm
  have he (z : P(2 * m)) :
      ((H s).tensorObj ((openOneSubSheaf (H s)).dual hg.1) hf.1).traceFunction (2 * m) z =
        (H s).traceFunction (2 * m) z ^ 2 := by
    apply ι.injective
    erw [map_pow, sq, traceFunction_tensorObj, map_mul, map_traceFunction_dual hg.1 wg,
      reflected_value ι hm s z, sym_real ι (by omega : 2 * m ≠ 0)]
  simp_rw [he] at h
  exact h

end Reflection

section Boundary

local notation "j" => puncturedAffineLineIncl K (punctures K)
local notation "A" => affineLine K
local notation "Y" => legendreBase K

private def reflectLine (K : Type) [Field K] : affineLine K ⟶ affineLine K :=
  affineLine.homOfSection K (1 - AffineSpace.coord (Spec (.of K)) PUnit.unit)

private instance : (reflectLine K).IsOver (Spec (.of K)) := by
  unfold reflectLine
  infer_instance

private instance : IsIso (reflectLine K) := by
  have he : reflectLine K ≫ reflectLine K = 𝟙 _ := by
    rw [reflectLine, affineLine.comp_homOfSection, map_sub, map_one,
      affineLine.homOfSection_appTop_coord, sub_sub_cancel, affineLine.homOfSection_coord]
  exact ⟨reflectLine K, he, he⟩

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] in
private lemma reflect_zero :
    (reflectLine K).base (linePoint (0 : K)).val = (linePoint (1 : K)).val := by
  let L := galoisExtension K 1
  let e := AffineSpace.fieldPointsEquiv K L
  let z := e.symm (algebraMap K L 0)
  have h : (reflectLine K).mapFieldPoints L z = e.symm (algebraMap K L 1) := by
    apply (Equiv.eq_symm_apply _).mpr
    have hz : e z = algebraMap K L 0 := e.apply_symm_apply _
    dsimp only [e] at hz ⊢
    rw [AffineSpace.fieldPointsEquiv_apply] at hz ⊢
    rw [Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      reflectLine, affineLine.homOfSection_appTop_coord, map_sub, map_one, map_sub,
      map_one, hz, map_zero, map_one, sub_zero]
  exact congrArg (fun t ↦ (finitePointOfFieldPoint t).val) h

omit [DecidableEq K] [Fintype K] in
private lemma same_rank [Finite K] (F G : WeilSheaf K 2 (affineLine K))
    (e : F.obj.carrier ≅ G.obj.carrier) (x : (affineLine K).finitePoints) :
    Module.finrank E (F.stalk x).carrier = Module.finrank E (G.stalk x).carrier :=
  rank_of_geometric_iso (F := F) x e

omit [DecidableEq K] [Fintype K] in
private lemma rank_transport [Finite K] {X : Scheme} [X.Over (Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (u : X ⟶ (A)) [IsOpenImmersion u] [QuasiCompact u] [u.IsOver (Spec (.of K))]
    (f : X ⟶ X) [IsIso f] [f.IsOver (Spec (.of K))]
    (i : (A) ⟶ (A)) [IsIso i] [i.IsOver (Spec (.of K))]
    (he : u ≫ i = f ≫ u) (z x : (A).finitePoints) (hx : i.base z.val = x.val)
    (F : WeilSheaf K 2 X) (hl : F.IsLisse)
    (e : F.obj.carrier ≅ ((upperStar f).obj F).obj.carrier) :
    Module.finrank E (((directImage u).obj F).stalk z).carrier =
      Module.finrank E (((directImage u).obj F).stalk x).carrier := by
  let g := Scheme.Hom.geometricFiberMap u (comp_over u (Spec (.of K)))
  have hd : ((directImage u).obj F).obj.carrier ≅
      ((directImage u).obj ((upperStar f).obj F)).obj.carrier :=
    (ProEtale.adicLowerStar 2 g).mapIso e
  have hu := same_rank ((directImage u).obj F)
    ((directImage u).obj ((upperStar f).obj F)) hd z
  obtain ⟨d⟩ := recover (f ≫ u) u f
    (by rw [Set.range_eq_univ.mpr f.surjective]; exact dense_univ) rfl hl (Iso.refl _)
  have hr := direct_rank_factor u i (f ≫ u) he z x hx ((upperStar f).obj F)
  obtain ⟨u⟩ := nonempty_equiv_stalk_of_iso d x
  exact hu.trans (hr.symm.trans u.toLinearEquiv.finrank_eq.symm)

omit [DecidableEq K] in
private lemma rank_reflection (F : WeilSheaf K 2 (legendreBase K)) (hl : F.IsLisse)
    (e : F.obj.carrier ≅ (openOneSubSheaf F).obj.carrier) :
    Module.finrank E (((directImage (j)).obj F).stalk (linePoint (0 : K))).carrier =
      Module.finrank E (((directImage (j)).obj F).stalk (linePoint (1 : K))).carrier := by
  have : IsIso (mobiusOneSub K) :=
    ⟨mobiusOneSub K, mobiusOneSub_comp_self K, mobiusOneSub_comp_self K⟩
  have he : (j) ≫ reflectLine K = mobiusOneSub K ≫ (j) := by
    rw [mobiusOneSub, toBase_incl, oneSubParam, parameter, reflectLine,
      affineLine.comp_homOfSection, map_sub, map_one]
  exact rank_transport (X := legendreBase K) (j) (mobiusOneSub K) (reflectLine K) he
    (linePoint (0 : K)) (linePoint (1 : K)) reflect_zero F hl e

omit [DecidableEq K] in
private lemma boundary_sum (s : ℕ) (hs : 1 ≤ s) :
    let D := puncturedDatum (punctures K) (normSymPower ι s)
      (isLisse_constantTwist.mpr (isLisse_legendreSymPower K 2 s))
    2 * lineRank D 1 ≤ s + 1 := by
  intro D
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  obtain ⟨_, hg, hw, hr⟩ := dilatedLegendreDatum_properties (K := K) ι 1 s
  obtain ⟨z, hz⟩ := (D.U ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨P, _, hp, -⟩ := exists_middleConvolution_geometricallyIrreducible (D := D)
    hψ hg ((show 2 ≤ s + 1 by omega).trans_eq (hr ⟨z, hz⟩).symm) hw
  have he : compactlySupportedEulerChar D.sheaf =
      compactlySupportedEulerChar D.directImage -
        ((rationalStalkRank D.directImage 0 : ℤ) + rationalStalkRank D.directImage 1) := by
    have h := compactlySupportedEulerChar_puncturedAffineLine
      (S := punctures K) (normSymPower ι s)
    simp only [punctures, Finset.sum_cons, Finset.sum_singleton] at h
    exact h
  have hc : compactlySupportedEulerChar D.sheaf = -((s : ℤ) + 1) :=
    (TameEulerChar.eulerChar_constantTwist (legendreSymPower K 2 s)
      (MellinMultConv.halfTwist K 2 ι ^ s)).trans
        (LegendreSymEuler.eulerChar_legendreSymPower_two K s)
  have h : lineRank D 0 = lineRank D 1 :=
    rank_reflection _ D.lisse (reflection_iso (K := K) ι s).some
  rw [hc, eulerChar_directImage_fourierPartner hp, point_rank, point_rank] at he
  unfold lineRank at h ⊢
  omega

omit [DecidableEq K] in
private lemma rank_dilate_one (D : LisseOnDenseOpen K 2) (y : Kˣ) :
    lineRank (dilateDatum y D) y = lineRank D 1 := by
  unfold lineRank
  rw [← point_rank, ← point_rank]
  apply Nat.cast_injective (R := E)
  rw [← rational_zero, ← rational_zero]
  simpa only [map_one, mul_one] using dilateDatum_trace y D 0 (algebraMap K _ 1)

omit [DecidableEq K] in
/-- Reflection and the Euler characteristic bound both boundary ranks at once. -/
theorem dilatedLegendreDatum_boundary (a : Kˣ) {s : ℕ} (hs : 1 ≤ s) :
    2 * lineRank (dilatedLegendreDatum ι a s) a ≤ s + 1 := by
  rw [dilatedLegendreDatum, rank_dilate_one]
  exact boundary_sum ι s hs

omit [DecidableEq K] in
private lemma rank_other {a b : Kˣ} (hab : a ≠ b) (s : ℕ) :
    lineRank (dilatedLegendreDatum ι b s) a = s + 1 := by
  classical
  let D := dilatedLegendreDatum ι b s
  have hx : (linePoint (a : K)).val ∈ Set.range D.j := by
    unfold D
    rw [range_dilatedLegendreDatum, linePoint_open]
    simp [show (a : K) ≠ b from fun e ↦ hab (Units.ext e)]
  obtain ⟨z, hz⟩ := (D.U ↘ Spec (.of K)).exists_mem_finitePoints
  exact (rank_on_open D _ hx ⟨z, hz⟩).trans
    ((dilatedLegendreDatum_properties ι b s).2.2.2 ⟨z, hz⟩)

omit [DecidableEq K] in
theorem dilatedLegendreDatum_not_geom_iso {a b : Kˣ} (hab : a ≠ b) {s : ℕ} (hs : 1 ≤ s) :
    ¬ Nonempty ((dilatedLegendreDatum ι a s).directImage.obj.carrier ≅
      (dilatedLegendreDatum ι b s).directImage.obj.carrier) := by
  rintro ⟨e⟩
  have h : lineRank (dilatedLegendreDatum ι a s) a =
      lineRank (dilatedLegendreDatum ι b s) a :=
    same_rank (dilatedLegendreDatum ι a s).directImage
      (dilatedLegendreDatum ι b s).directImage e (linePoint a.val)
  have hu := dilatedLegendreDatum_boundary ι a hs
  rw [h, rank_other ι hab] at hu
  omega

omit [DecidableEq K] in
private lemma twist_noniso (D G : LisseOnDenseOpen K 2) (b c : Eˣ) (x : K)
    (hne : lineRank D x ≠ lineRank G x) :
    ¬ Nonempty ((D.constantTwist b).directImage.obj.carrier ≅
      (G.constantTwist c).directImage.obj.carrier) := by
  rintro ⟨e⟩
  have h := same_rank (D.constantTwist b).directImage (G.constantTwist c).directImage e
    (linePoint x)
  rw [FourierGeom.rank_twist, FourierGeom.rank_twist] at h
  exact hne h

private lemma signed_eq (y : Kˣ) :
    signedLegendreDatum ι y =
      (dilatedLegendreDatum ι y 1).constantTwist (columnSign y) := by
  unfold signedLegendreDatum dilatedLegendreDatum LisseOnDenseOpen.constantTwist
    dilateDatum puncturedDatum
  rfl

theorem signedLegendreDatum_not_geom_iso {a b : Kˣ} (hab : a ≠ b) :
    ¬ Nonempty ((signedLegendreDatum ι a).directImage.obj.carrier ≅
      (signedLegendreDatum ι b).directImage.obj.carrier) := by
  rw [signed_eq, signed_eq]
  apply twist_noniso _ _ _ _ a.val
  rw [rank_other ι hab]
  have hu := dilatedLegendreDatum_boundary ι a (s := 1) le_rfl
  omega

omit [DecidableEq K] in
/-- For extension by zero the moving puncture distinguishes even the zeroth power. -/
theorem dilatedLegendreDatum_extensionByZero_not_geom_iso {a b : Kˣ} (hab : a ≠ b) (s : ℕ) :
    ¬ Nonempty ((dilatedLegendreDatum ι a s).extensionByZero.obj.carrier ≅
      (dilatedLegendreDatum ι b s).extensionByZero.obj.carrier) := by
  classical
  rintro ⟨e⟩
  let x := linePoint a.val
  let D := dilatedLegendreDatum ι a s
  let G := dilatedLegendreDatum ι b s
  have h := same_rank D.extensionByZero G.extensionByZero e x
  have hz : Module.finrank E (D.extensionByZero.stalk x).carrier = 0 := by
    apply Module.finrank_zero_iff.mpr
    apply subsingleton_stalk_extensionByZero
    unfold D x
    rw [range_dilatedLegendreDatum, linePoint_open]
    simp
  have hx : x.val ∈ Set.range G.j := by
    unfold G x
    rw [range_dilatedLegendreDatum, linePoint_open]
    simp [show (a : K) ≠ b from fun t ↦ hab (Units.ext t)]
  obtain ⟨z, hzx⟩ := hx
  let v : G.U.finitePoints :=
    ⟨z, (Scheme.Hom.mem_finitePoints_iff_of_isIso G.j z).mp (hzx ▸ x.property)⟩
  have hv : G.j.mapFinitePoints v = x := Subtype.ext hzx
  have hu : Module.finrank E (G.extensionByZero.stalk x).carrier = s + 1 := by
    rw [← hv]
    obtain ⟨i⟩ := nonempty_equiv_stalk_extensionByZero G.j G.sheaf v
    exact i.toLinearEquiv.finrank_eq.trans ((dilatedLegendreDatum_properties ι b s).2.2.2 v)
  omega

end Boundary

end Paley.Arithmetic.AppendixAColumnL2
