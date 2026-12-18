/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeTensor
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.WeilSheaf.ExtensionByZeroAdjunction
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import all Paley.Arithmetic.MellinConferenceFourier
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.RepresentationTheory.WeilGroupBoundedExtension
import WeilConjectures.WeilSheaf.RealPurity
import WeilConjectures.WeilSheaf.BaseChangeField.Stalk
import WeilConjectures.WeilSheaf.BaseChangeField.Comparison
import WeilConjectures.WeilSheaf.FrobeniusTwistSubobject
import WeilConjectures.WeilSheaf.GeometricConstituentMono
import WeilConjectures.WeilSheaf.LisseFiltration
import WeilConjectures.WeilSheaf.CondensedModelWeil
import all Paley.Arithmetic.MellinConferenceGerms
import all Paley.Arithmetic.MellinConferenceSplitting
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.LegendreIrreducibility
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteMixed
import WeilConjectures.DeligneLaumon.AffineLine.CurvePunctualPart
import WeilConjectures.DeligneLaumon.Reduction.MixedLisseOpen
import Mathlib.Tactic
import all Paley.Arithmetic.LegendreSymPower
import all Paley.Arithmetic.MellinConferenceSpectrum

/-!
# Kummer twists on the torus
All the character twists preserve simplicity, weight and rank.
Their direct images have the expected trace at every nonzero point.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

open Limits LegendreSymPower MellinSheaf
local notation "T" => gmScheme K
local notation "π₀" => T ↘ pt
attribute [local instance 1100] CategoryTheory.instOverClass

variable {ι : E →+* ℂ}

open Splitting

local notation "q" => Fintype.card K
variable {D : LisseOnDenseOpen K 2}

open Recurrence Filter Topology Scheme.Hom Extension TameCurveBound

variable {u : Eˣ}

local notation "Q" => (Nat.card K : ℝ)
local notation "ρ" => (Q ^ ((1 : ℝ) / 2))
open scoped ComplexConjugate

variable {G : LisseOnDenseOpen K 2}

namespace Twist

attribute [local instance] punctured_open punctured_qc
variable (η : MulChar K E)
local notation "M" => kummerSheaf K 2 η
local notation "hM" => isLisse_kummerSheaf K 2 η

def pair : Inverses hM (isLisse_kummerSheaf K 2 η⁻¹) := by
  have h₁ := nonempty_iso_kummerSheaf_mul K 2 η η⁻¹
  have h₂ := nonempty_iso_kummerSheaf_mul K 2 η⁻¹ η
  rw [mul_inv_cancel] at h₁
  rw [inv_mul_cancel] at h₂
  let e := (nonempty_iso_kummerSheaf_one K 2).some
  exact ⟨h₁.some ≪≫ e, h₂.some ≪≫ e⟩

section

variable {U : Scheme} [U.Over (Spec (.of K))] (f : U ⟶ gmScheme K) [f.IsOver (Spec (.of K))]
    {F : WeilSheaf K 2 U}

def product (F : WeilSheaf K 2 U) :=
  ((upperStar f).obj M).tensorObj F ((hM).upperStar f)

theorem product_lisse (h : F.IsLisse) : (product η f F).IsLisse :=
  ((hM).upperStar f).tensorObj h

variable [LocallyOfFiniteType (U ↘ Spec (.of K))]

theorem product_simple (h : F.IsIrreducibleLisse) : (product η f F).IsIrreducibleLisse := by
  have : LocallyOfFiniteType (T ↘ pt) := (gmOpen K).locallyOfFiniteType
  exact ((pair η).pull f).simple h

omit [LocallyOfFiniteType (U ↘ Spec (.of K))] in
theorem product_pure (h : F.IsPunctuallyPureOfWeight ι 0) :
    (product η f F).IsPunctuallyPureOfWeight ι 0 := by
  have : LocallyOfFiniteType (T ↘ pt) := (gmOpen K).locallyOfFiniteType
  simpa only [zero_add, product] using IsPunctuallyPureOfWeight.tensorObj ((hM).upperStar f)
    ((isPunctuallyPureOfWeight_kummerSheaf K 2 η ι).upperStar f) h

omit [LocallyOfFiniteType (U ↘ Spec (.of K))] in
theorem product_rank (F : WeilSheaf K 2 U) (x : U.finitePoints) :
    Module.finrank E ((product η f F).stalk x).carrier = Module.finrank E (F.stalk x).carrier := by
  have : LocallyOfFiniteType (T ↘ pt) := (gmOpen K).locallyOfFiniteType
  rw [product, KatzMC.finrank_stalk_tensorObj, finrank_stalk_upperStar,
    finrank_stalk_kummerSheaf, one_mul]

theorem product_project [IsOpenImmersion f] [QuasiCompact f] (F : WeilSheaf K 2 U) :
    Nonempty ((lowerStar f).obj (product η f F) ≅ (M).tensorObj ((lowerStar f).obj F) hM) := by
  have : LocallyOfFiniteType (T ↘ pt) := (gmOpen K).locallyOfFiniteType
  exact (pair η).project f F

end

def datum (D : W) : W :=
  { D.restrictToGm with
    sheaf := product η (KatzMC.puncturedCoordinate D) D.restrictToGm.sheaf
    lisse := product_lisse η (KatzMC.puncturedCoordinate D) D.restrictToGm.lisse }

theorem preserves (hd : SimplePure ι D) : SimplePure ι (datum η D) :=
  ⟨product_simple η (KatzMC.puncturedCoordinate D)
      (KatzMC.isIrreducibleLisse_restrictToGm D hd.simple),
    product_pure η (KatzMC.puncturedCoordinate D)
      (KatzMC.isPunctuallyPureOfWeight_restrictToGm D hd.pure)⟩

theorem rank (D : W) : rk (datum η D) = rk D := by
  let x := basePoint D.restrictToGm
  exact (rk_eq (datum η D) x).trans
    ((product_rank η (KatzMC.puncturedCoordinate D) D.restrictToGm.sheaf x).trans (rk_restrict D))

omit [Fintype K] in
theorem after_restrict [Finite K] (D : LisseOnDenseOpen K 2) (j : D.U ⟶ gmScheme K) [j.IsOver pt]
    [IsOpenImmersion j] [QuasiCompact j] (hj : j ≫ torusIn K = D.j) (F : WeilSheaf K 2 D.U) :
    Nonempty ((upperStar (torusIn K)).obj ((lowerStar D.j).obj F) ≅ (lowerStar j).obj F) := by
  have := torus_smooth K
  have ht : Nonempty ((lowerStar D.j).obj F ≅ (lowerStar (j ≫ torusIn K)).obj F) := by
    simp only [hj]
    exact ⟨Iso.refl _⟩
  exact ⟨(upperStar (torusIn K)).mapIso ht.some ≪≫
    (NecklaceTwistedOrigin.restrict j (torusIn K) F).some⟩

theorem input_def (D : W) :
    input D = (upperStar (torusIn K)).obj ((lowerStar D.j).obj D.sheaf) := by
  have hd : D.directImage = (lowerStar D.j).obj D.sheaf := rfl
  unfold input
  rw [hd]

theorem image_eq (D : W) :
    input (datum η D) = (upperStar (torusIn K)).obj ((lowerStar D.restrictToGm.j).obj
      (product η (KatzMC.puncturedCoordinate D) D.restrictToGm.sheaf)) := by
  rw [input_def]
  exact congrArg (upperStar (torusIn K)).obj (show
    (lowerStar (datum η D).j).obj (datum η D).sheaf =
      (lowerStar D.restrictToGm.j).obj (product η (KatzMC.puncturedCoordinate D)
        D.restrictToGm.sheaf) from rfl)

theorem left (D : W) :
    Nonempty (input D ≅ (lowerStar (KatzMC.puncturedCoordinate D)).obj D.restrictToGm.sheaf) := by
  let j := KatzMC.puncturedCoordinate D
  have hj : j ≫ torusIn K = D.restrictToGm.j := KatzMC.puncturedCoordinate_ι D
  obtain ⟨e⟩ := NecklaceLocalFourier.restrict_image D
  let w : input D ≅ input D.restrictToGm := (upperStar (torusIn K)).mapIso e
  refine ⟨w ≪≫ ?_⟩
  rw [input_def]
  exact (after_restrict D.restrictToGm j hj D.restrictToGm.sheaf).some

theorem right (D : W) :
    Nonempty (input (datum η D) ≅ (lowerStar (KatzMC.puncturedCoordinate D)).obj
      (product η (KatzMC.puncturedCoordinate D) D.restrictToGm.sheaf)) := by
  rw [image_eq]
  exact after_restrict _ _ (KatzMC.puncturedCoordinate_ι D) _

theorem val (D : W) {n : ℕ} (hn : n ≠ 0) (z : (L n)ˣ) :
    values (datum η D) n z.val = η (Algebra.norm K z.val) * values D n z.val := by
  obtain ⟨v⟩ := left D
  obtain ⟨w⟩ := right η D
  obtain ⟨r⟩ := product_project η (KatzMC.puncturedCoordinate D) D.restrictToGm.sheaf
  rw [← input_trace, traceFunction_eq_of_iso w, traceFunction_eq_of_iso r,
    traceFunction_tensorObj, traceFunction_kummerSheaf_extension _ _ _ hn,
    ← traceFunction_eq_of_iso v, input_trace, mul_comm]

theorem single (hd : rootsOf (stalkAt D 1) = {1}) :
    rootsOf (stalkAt (datum η D) 1) = {1} := by
  apply Vertex.roots_single _ one_ne_zero
  intro n hn
  rw [← rational, map_one, ← show ((1 : (L n)ˣ) : L n) = 1 from rfl,
    val η D hn, Units.val_one, map_one, map_one, one_mul, ← map_one (algebraMap K (L n)),
    rational, ← psum_roots, hd]
  simp [psum]

end Twist

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
