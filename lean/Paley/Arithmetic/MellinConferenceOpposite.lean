/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceMoving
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
import all Paley.Arithmetic.NecklaceKatzInertia
import Mathlib.Tactic

/-!
Ordinary and opposite inertia invariants at a finite point.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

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

open QuadraticGauss NecklaceLocalFourier NecklaceKatzInertia TameCurveBound TameEulerChar

variable {D P : LisseOnDenseOpen K 2}

def opposite (D : W) (u : D.U ⟶ gmScheme K) [u.IsOver pt] : W :=
  { D with
    sheaf := KatzMC.kummerTwist u D.sheaf
    lisse := KatzMC.isLisse_kummerTwist u D.lisse }

def detected (P : W) (v : P.U ⟶ gmScheme K) [v.IsOver pt] : Prop :=
  0 < Module.finrank E (P.directImage.stalk (linePoint (0 : K))).carrier ∧
    Module.finrank E ((opposite P v).directImage.stalk (linePoint (0 : K))).carrier = 0

theorem detect (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] :
    ∃ (P : LisseOnDenseOpen K 2) (v : P.U ⟶ gmScheme K)
      (_ : v.IsOver (Spec (.of K))), v ≫ (gmOpen K).ι = P.j ∧ detected P v := by
  classical
  let T := ({0} : Finset K)
  let S := insert 1 T
  have ht : T ⊆ S := Finset.subset_insert _ _
  have h₁ : (1 : K) ∉ T := by simp [T]
  have h₀ : (1 : K) ∈ S := Finset.mem_insert_self _ _
  let P := puncturedDatum S _ (isLisse_shiftKummerOnPunctured K 2 S 1 h₀)
  let v : P.U ⟶ gmScheme K := maskToGm K S T ht
  have : v.IsOver (Spec (.of K)) := inferInstanceAs ((maskToGm K S T ht).IsOver (Spec (.of K)))
  refine ⟨P, v, this,
    zero_mask ht, shift_positive T (zero_ne_one : (0 : K) ≠ 1), ?_⟩
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  let t := basePoint P
  have he := (mask_compare hψ h₁ (Finset.Subset.refl T) (Finset.mem_singleton_self 0)
    (isLisse_shiftKummerOnPunctured K 2 S 1 h₀) t).1
  have hz : Module.finrank E (P.directImage.stalk (linePoint (0 : K))).carrier +
      Module.finrank E ((opposite P v).directImage.stalk
        (linePoint (0 : K))).carrier ≤ 1 :=
    he.trans_eq (finrank_stalk_shiftKummerOnPunctured K 2 S 1 h₀ t)
  have hy : 0 < Module.finrank E (P.directImage.stalk (linePoint (0 : K))).carrier :=
    shift_positive T (zero_ne_one : (0 : K) ≠ 1)
  omega

private lemma opposite_restrict (D : W) (u : D.U ⟶ gmScheme K) [u.IsOver pt]
    {U : (Y).Opens} (h : (U : Set Y) ⊆ Set.range D.j) [IsDominant (inc D h)]
    (f : U.toScheme ⟶ gmScheme K) [f.IsOver pt] (he : inc D h ≫ u = f) :
    lineRank D 0 = Module.finrank E
      (((directImage U.ι).obj (onOpen D h)).stalk (linePoint (0 : K))).carrier ∧
    lineRank (opposite D u) 0 = Module.finrank E
      (((directImage U.ι).obj (KatzMC.kummerTwist f (onOpen D h))).stalk
        (linePoint (0 : K))).carrier := by
  have := inc_qc D h
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType (Y ↘ pt)
  obtain ⟨e⟩ := recover U.ι D.j (inc D h) (inc D h).denseRange (inc_eq D h)
    D.lisse (Iso.refl _)
  obtain ⟨b⟩ := pull_twist f u (inc D h) he (onOpen D h) D.sheaf ⟨Iso.refl _⟩
  obtain ⟨e'⟩ := recover U.ι D.j (inc D h) (inc D h).denseRange (inc_eq D h)
    (KatzMC.isLisse_kummerTwist u D.lisse) b
  exact ⟨(nonempty_equiv_stalk_of_iso e (linePoint (0 : K))).some.toLinearEquiv.finrank_eq,
    (nonempty_equiv_stalk_of_iso e' (linePoint (0 : K))).some.toLinearEquiv.finrank_eq⟩

set_option synthInstance.maxHeartbeats 60000 in
-- Separatedness on an intersection needs the two chart inclusions.
private theorem compare_origin (D : W) (u : D.U ⟶ gmScheme K) [u.IsOver pt]
    (hu : u ≫ (gmOpen K).ι = D.j) :
    lineRank D 0 + lineRank (opposite D u) 0 ≤ rk D := by
  obtain ⟨P, v, hv₀, hv, hy, hz⟩ := detect K
  let U := D.j.opensRange ⊓ P.j.opensRange
  have hdU : Dense (U : Set Y) :=
    D.j.denseRange.inter_of_isOpen_left P.j.denseRange D.j.isOpenMap.isOpen_range
  have h : (U : Set Y) ⊆ Set.range D.j := Set.inter_subset_left
  have h' : (U : Set Y) ⊆ Set.range P.j := Set.inter_subset_right
  have : Nonempty U.toScheme := hdU.nonempty.to_subtype
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType (Y ↘ pt)
  have : IsDominant (inc D h) :=
    ⟨(inc D h).isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant (inc P h') :=
    ⟨(inc P h').isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  let f := inc D h ≫ u
  have hf : f ≫ (gmOpen K).ι = U.ι := by rw [Category.assoc, hu, inc_eq]
  have hp : inc P h' ≫ v = f := by
    rw [← cancel_mono (gmOpen K).ι, Category.assoc, hv, inc_eq, hf]
  have hx : (linePoint (0 : K)).val ∉ Set.range U.ι.base := by
    rintro ⟨x, he⟩
    refine (linePoint_mem_gm_iff (0 : K)).mp ?_ rfl
    rw [← he, ← hf]
    exact (f x).property
  let V : W := ⟨U, U.ι, _, isLisse_adicConstant K 2 _⟩
  have : IsAffine U.toScheme := V.isAffine
  have : SmoothOfRelativeDimension 1 (U.toScheme ↘ pt) := V.smoothOfRelativeDimension
  have : GeometricallyConnected (U.toScheme ↘ pt) := V.geometricallyConnected
  have : SmoothOfRelativeDimension 1 (Y ↘ pt) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{1} (Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ pt)
  have : GeometricallyConnected (Y ↘ pt) := GeometricallyConnected.of_geometricallyIrreducible _
  have : IsCurve (Y ↘ pt) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (Y ↘ pt) 1 }
  have : IsCurve (U.toScheme ↘ pt) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (U.toScheme ↘ pt) 1 }
  have : ConnectedSpace U.toScheme :=
    GeometricallyConnected.connectedSpace_of_subsingleton (U.toScheme ↘ pt)
  obtain ⟨ea, eb⟩ := opposite_restrict D u h f rfl
  obtain ⟨ec, ed⟩ := opposite_restrict P v h' f hp
  let t : U.toScheme.finitePoints := basePoint V
  rw [ea, eb]
  exact (boundary_comparison U.ι _ hx t (isLisse_quadraticKummerPullback 2 f)
    (P.lisse.upperStar (inc P h')) (D.lisse.upperStar (inc D h))
    (finrank_stalk_quadraticKummerPullback 2 f t) (hy.trans_eq ec) (ed.symm.trans hz)).1.trans_eq
    ((finrank_stalk_upperStar (inc D h) D.sheaf t).trans (rk_eq D _).symm)

theorem lineRank_opposite_zero (D : W) : lineRank D 0 + lineRank D.kummerTwist 0 ≤ rk D := by
  have he : lineRank D 0 = lineRank D.restrictToGm 0 :=
    (nonempty_equiv_stalk_of_iso (restrict_image D).some
      (linePoint (0 : K))).some.toLinearEquiv.finrank_eq
  rw [he, ← rk_restrict D]
  exact compare_origin D.restrictToGm (KatzMC.puncturedCoordinate D)
    (KatzMC.puncturedCoordinate_ι D)

theorem lineRank_shift (D : W) (a t : K) : lineRank (shift a D) t = lineRank D (t + a) := by
  apply Nat.cast_injective (R := E)
  rw [← rational_rank, ← rational_rank, values_shift, map_add]

theorem lineRank_opposite (D : W) (t : K) :
    lineRank D t + lineRank (twistAt t D) t ≤ rk D := by
  have he := lineRank_opposite_zero (shift t D)
  rw [lineRank_shift, zero_add, rk_shift] at he
  rw [twistAt, lineRank_shift, add_neg_cancel]
  exact he

end

end Paley.Arithmetic.MellinByConference.Curve
