/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceFourier
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceKatzInertia
import Mathlib.Tactic

/-!
# Inversion on canonical curve traces

Use the two projective charts to exchange the stalks at zero and infinity.
This keeps the values at other singularities and the entire Frobenius spectra.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

section Geometry

omit [Finite K] [Fact (ringChar K ≠ 2)]

theorem gmInv_sq (K : Type) [Field K] : gmInv K ≫ gmInv K = 𝟙 _ := by
  apply gm_ext
  · rw [Category.assoc, comp_over, comp_over, Category.id_comp]
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.id_appTop,
    CommRingCat.id_apply]
  apply (show IsUnit ((gmInv K).appTop (gmCoord K)) from
    (gmCoord_unit K).map (gmInv K).appTop.hom).mul_left_cancel
  rw [← map_mul, gmInv_coord, map_one, mul_comm, gmInv_coord]

def invIso (K : Type) [Field K] : gmScheme K ≅ gmScheme K :=
  ⟨gmInv K, gmInv K, gmInv_sq K, gmInv_sq K⟩

local instance inv_isIso : IsIso (gmInv K) := (invIso K).isIso_hom

theorem transition : (gmOpen K).ι ≫ chart K = gmInv K ≫ (gmOpen K).ι ≫ i∞ := by
  let u := (gmCoord_unit K).unit
  rw [← Category.assoc, gmInv, gmOfUnit_ι]
  have h : (gmOpen K).ι = affineLine.homOfSection K (u : Γ(gmScheme K, ⊤)) := by
    refine AffineSpace.hom_ext ?_ fun _ => ?_
    · rw [affineLine.homOfSection, AffineSpace.homOfVector_over, comp_over]
    rw [affineLine.homOfSection, AffineSpace.homOfVector_appTop_coord]
    rfl
  rw [h]
  exact ProjectiveLine.homOfVector_comp_affineChart_eq _ u

theorem transition_inv : (gmOpen K).ι ≫ i∞ = gmInv K ≫ (gmOpen K).ι ≫ chart K := by
  rw [transition, ← Category.assoc, gmInv_sq, Category.id_comp]

end Geometry

section Points

omit [Finite K] [Fact (ringChar K ≠ 2)]

theorem gm_inv_point (n : ℕ) (t : (L n)ˣ) :
    (gmInv K).mapFieldPoints (L n) (gmPoint K n t) = gmPoint K n t⁻¹ := by
  apply (gmPointsEquiv K (L n)).injective
  rw [gmPoint, gmPoint, Equiv.apply_symm_apply]
  let y := (gmPointsEquiv K (L n)).symm t
  suffices (gmPointsEquiv K (L n)) ((gmInv K).mapFieldPoints (L n) y) =
      ((gmPointsEquiv K (L n)) y)⁻¹ by
    simpa only [y, Equiv.apply_symm_apply] using this
  apply eq_inv_of_mul_eq_one_right
  apply Units.ext
  simp only [Units.val_mul, Units.val_one, gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rw [← map_mul, ← map_mul, gmInv_coord, map_one, map_one]

theorem gm_line_point (n : ℕ) (t : (L n)ˣ) :
    (AffineSpace.fieldPointsEquiv K (L n)).symm t.val =
      (gmOpen K).ι.mapFieldPoints _ (gmPoint K n t) := by
  apply (Equiv.symm_apply_eq _).mpr
  exact (congrArg Units.val ((gmPointsEquiv K (L n)).apply_symm_apply t)).symm

end Points

attribute [local instance] inv_isIso

/-- Change the immersion into the affine line, keeping the sheaf on its domain. -/
def rechart (P : W) (j : P.U ⟶ Y) [j.IsOver pt] [IsOpenImmersion j] [QuasiCompact j] : W :=
  have : IsDominant j := ⟨j.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  { U := P.U
    j := j
    sheaf := P.sheaf
    lisse := P.lisse }

abbrev values (P : W) := P.directImage.affineLineTraceFunction

open KatzMC in
theorem punctured_open (P : W) : IsOpenImmersion (puncturedCoordinate P) := by
  have : IsOpenImmersion (puncturedCoordinate P ≫ (gmOpen K).ι) := by
    rw [puncturedCoordinate_ι]
    infer_instance
  exact IsOpenImmersion.of_comp _ (gmOpen K).ι

open KatzMC in
theorem punctured_qc (P : W) : QuasiCompact (puncturedCoordinate P) := by
  have : QuasiCompact (puncturedCoordinate P ≫ (gmOpen K).ι) := by
    rw [puncturedCoordinate_ι]
    infer_instance
  exact QuasiCompact.of_comp _ (gmOpen K).ι

attribute [local instance] punctured_open punctured_qc

def invChart (P : W) : P.restrictToGm.U ⟶ Y :=
  KatzMC.puncturedCoordinate P ≫ gmInv K ≫ (gmOpen K).ι

instance (P : W) : IsOpenImmersion (invChart P) := by unfold invChart; infer_instance
instance (P : W) : QuasiCompact (invChart P) := by unfold invChart; infer_instance
instance (P : W) : (invChart P).IsOver pt := by unfold invChart; infer_instance

/-- Inversion with canonical values at zero and infinity. -/
def invert (P : W) : W := rechart P.restrictToGm (invChart P)

theorem geometric_invert {P : W} (hp : P.sheaf.IsGeometricallyIrreducible) :
    (invert P).sheaf.IsGeometricallyIrreducible :=
  isGeometricallyIrreducible_restrictToGm hp

theorem simple_invert {P : W} (hp : P.sheaf.IsIrreducibleLisse) :
    (invert P).sheaf.IsIrreducibleLisse := KatzMC.isIrreducibleLisse_restrictToGm P hp

theorem pure_invert {P : W} {ι : E →+* ℂ} {w : ℝ} (hp : P.sheaf.IsPunctuallyPureOfWeight ι w) :
    (invert P).sheaf.IsPunctuallyPureOfWeight ι w :=
  KatzMC.isPunctuallyPureOfWeight_restrictToGm P hp

theorem inv_affine (P : W) :
    invChart P ≫ chart K = P.restrictToGm.j ≫ i∞ := by
  rw [invChart, Category.assoc, Category.assoc, ← transition_inv, ← Category.assoc,
    KatzMC.puncturedCoordinate_ι]

theorem inv_infty (P : W) :
    invChart P ≫ i∞ = P.restrictToGm.j ≫ chart K := by
  rw [invChart, Category.assoc, Category.assoc, ← transition, ← Category.assoc,
    KatzMC.puncturedCoordinate_ι]

theorem recover_completion (P : W) {V : Scheme} [V.Over pt] (i : V ⟶ P.U)
    [i.IsOver pt] [IsOpenImmersion i] [QuasiCompact i] [IsDominant i] :
    Nonempty (completion P ≅ completion (KatzMC.restrictAlong P i)) := by
  exact NecklaceLocalFourier.recover (K := K) (l := 2) (U := V) (V := P.U)
    (C := ProjectiveLine pt) ((i ≫ P.j) ≫ chart K) (P.j ≫ chart K) i i.denseRange
    (Category.assoc _ _ _).symm (F := (upperStar i).obj P.sheaf) (G := P.sheaf)
    P.lisse (Iso.refl _)

theorem recover_infty (P : W) : Nonempty (completion P ≅ completion P.restrictToGm) := by
  have := KatzMC.isDominant_puncturedOpen P
  exact recover_completion P (KatzMC.puncturedOpen P).ι

theorem chart_affine (P : W) (n : ℕ)
    (y : (Y ↘ pt).fieldPoints (L n)) :
    (completion P).traceFunction n ((chart K).mapFieldPoints _ y) =
      P.directImage.traceFunction n y :=
  restrict_composite (f := P.j) (i := chart K) rfl P.sheaf n y

private theorem chart_inf_aux (P : W) (j : P.U ⟶ Y) [j.IsOver pt]
    [IsOpenImmersion j] [QuasiCompact j] (he : j ≫ i∞ = P.j ≫ chart K)
    (n : ℕ) (y : (Y ↘ pt).fieldPoints (L n)) :
    (completion P).traceFunction n ((i∞).mapFieldPoints _ y) =
      (rechart P j).directImage.traceFunction n y :=
  restrict_composite he P.sheaf n y

theorem chart_infty (P : W) (n : ℕ) (y : (Y ↘ pt).fieldPoints (L n)) :
    (completion P).traceFunction n ((i∞).mapFieldPoints _ y) =
      (invert P).directImage.traceFunction n y := by
  obtain ⟨e⟩ := recover_infty P
  rw [traceFunction_eq_of_iso e]
  exact chart_inf_aux P.restrictToGm (invChart P) (inv_infty P) n y

omit [Fact (ringChar K ≠ 2)] in
theorem point_zero (n : ℕ) :
    finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv K (L n)).symm 0) =
      affineLine.origin K := by
  let := Fintype.ofFinite K
  have he := NecklaceSealing.point_eq (0 : K) n
  rw [map_zero (algebraMap K (L n)), map_zero (algebraMap K (L 1))] at he
  exact he.trans (NecklaceKatzInertia.point_zero (K := K))

private theorem at_zero_aux (P : W) (n : ℕ) :
    (completion P).traceFunction n ((i∞).mapFieldPoints _
      ((AffineSpace.fieldPointsEquiv K (L n)).symm 0)) = tr (atInfinity P) n := by
  let y := (AffineSpace.fieldPointsEquiv K (L n)).symm 0
  have he : finitePointOfFieldPoint ((i∞).mapFieldPoints _ y) = infinity K := by
    apply Subtype.ext
    change (i∞).base (finitePointOfFieldPoint y).val = _
    rw [show finitePointOfFieldPoint y = affineLine.origin K from point_zero n]
    rfl
  rw [traceFunction_eq_trace_frobeniusEnd_stalk_pow _ _ _ (infinity K) (congrArg Subtype.val he),
    degree_infinity, Nat.div_one]

theorem invert_zero (P : W) (n : ℕ) : values (invert P) n 0 = tr (atInfinity P) n := by
  rw [values, affineLineTraceFunction, ← chart_infty, at_zero_aux]

private theorem infinity_rechart (P : W) (j : P.U ⟶ Y) [j.IsOver pt]
    [IsOpenImmersion j] [QuasiCompact j] (he : j ≫ chart K = P.j ≫ i∞) (n : ℕ) :
    tr (atInfinity (rechart P j)) n = values P n 0 := by
  rw [← at_zero_aux, values, affineLineTraceFunction]
  exact restrict_composite he.symm P.sheaf _ _

theorem invert_infty (P : W) (n : ℕ) : tr (atInfinity (invert P)) n = values P n 0 := by
  obtain ⟨e⟩ := NecklaceLocalFourier.restrict_image P
  rw [values, affineLineTraceFunction, traceFunction_eq_of_iso e]
  exact infinity_rechart P.restrictToGm (invChart P) (inv_affine P) n

theorem values_invert (P : W) (n : ℕ) (t : (L n)ˣ) :
    values (invert P) n t.val = values P n (t⁻¹).val := by
  have h : (i∞).mapFieldPoints (L n) ((gmOpen K).ι.mapFieldPoints _ (gmPoint K n t)) =
      (chart K).mapFieldPoints (L n) ((gmOpen K).ι.mapFieldPoints _ (gmPoint K n t⁻¹)) := by
    rw [← gm_inv_point]
    apply Subtype.ext
    simp only [Scheme.Hom.mapFieldPoints_coe, Category.assoc, transition_inv]
  rw [values, values, affineLineTraceFunction, affineLineTraceFunction, gm_line_point,
    gm_line_point, ← chart_infty, ← chart_affine, h]

end

end Paley.Arithmetic.MellinByConference.Curve
