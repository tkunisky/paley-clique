/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceAutocorrelation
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

/-!
# The term of weight two in a dilation correlation
The top compact cohomology is pure because both inputs were cut down to the open.
The lower two degrees satisfy a uniform square-root bound.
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

open Finset
namespace Correlation

open KatzMC
attribute [local instance] punctured_open punctured_qc

local notation "R" i:max => WeilComplex.homologySheaf i

omit [Fintype K] in
theorem uniform_rank [Finite K] (F : WeilSheaf K 2 T) :
    ∃ B : ℕ, ∀ z, Module.finrank E (F.stalk z).carrier ≤ B := by
  classical
  have : SmoothOfRelativeDimension 1 (π₀) := MellinMultConv.torus_smooth K
  have : IsNoetherian T := isNoetherian_of_locallyOfFiniteType π₀
  obtain ⟨U, hd, hl⟩ := exists_dense_isLisse_upperStar F
  obtain ⟨N, hN⟩ := hl.exists_forall_finrank_stalk_le
  let s := (finite_setOf_notMem_of_dense (k₀ := K) U.isOpen hd).toFinset
  let r (x : (T).finitePoints) := Module.finrank E (F.stalk x).carrier
  refine ⟨N + s.sup r, fun x ↦ ?_⟩
  by_cases hx : x.val ∈ Set.range U.ι.base
  · obtain ⟨y, hy⟩ := hx
    have hy' : y ∈ U.toScheme.finitePoints :=
      Scheme.Hom.mem_finitePoints_of_isOpenImmersion U.ι (hy ▸ x.property)
    have h := hN ⟨y, hy'⟩
    rw [finrank_stalk_upperStar] at h
    change r (U.ι.mapFinitePoints ⟨y, hy'⟩) ≤ N at h
    rw [show U.ι.mapFinitePoints ⟨y, hy'⟩ = x from Subtype.ext hy] at h
    exact h.trans (Nat.le_add_right _ _)
  rw [Scheme.Opens.range_ι] at hx
  have hm : x ∈ s := Set.Finite.mem_toFinset _ |>.mpr hx
  exact (Finset.le_sup (f := r) hm).trans (Nat.le_add_left _ _)

omit [Fintype K] in
theorem uniform_sqrt [Finite K] {F : WeilSheaf K 2 T} (hf : F.HasWeightsAtMost ι 1) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ t : (L n)ˣ,
      ‖ι (F.traceFunction n (gmPoint K n t))‖ ≤ C * ρ ^ n := by
  obtain ⟨B, hB⟩ := uniform_rank F
  refine ⟨B, fun n t ↦ ?_⟩
  exact (F.norm_map_traceFunction_le hf n (gmPoint K n t)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hB (place t))) (by positivity))

section Relative

omit [Fintype K]
variable [Finite K]

open WeilComplex
attribute [local instance] MellinMultConv.smooth_mul MellinMultConv.torus_smooth

private theorem top_aux {X Z : Scheme} [X.Over pt] [Z.Over pt]
    [LocallyOfFiniteType (X ↘ pt)] (f : X ⟶ Z) (s p : X ⟶ T)
    [f.IsOver pt] [s.IsOver pt] [p.IsOver pt]
    [SmoothOfRelativeDimension 1 p] [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (hf : ∀ y, IsAffine (p.fiber y)) (A : WeilSheaf K 2 Z) (hl : A.IsLisse)
    (ha : A.IsPunctuallyPureOfWeight ι 0)
    (B : WeilSheaf K 2 T) (hb : B.IsPunctuallyPureOfWeight ι 0) :
    ((R 2).obj ((derivedLowerShriek K 2 p).obj
      (tensorPullbacks f s A hl (WeilSheaf.toComplex.obj B)))).IsPunctuallyPureOfWeight ι 2 := by
  obtain ⟨e⟩ := MellinMultConv.single_pull f s A hl B
  have hp := MellinMultConv.top_relative ι _ hf _ (IsPunctuallyPureOfWeight.tensorObj
    (hl.upperStar f) (ha.upperStar f) (hb.upperStar s))
  rw [zero_add, zero_add] at hp
  intro y a hy
  obtain ⟨u⟩ := nonempty_equiv_stalk_of_iso ((R 2).mapIso
    ((derivedLowerShriek K 2 p).mapIso e)) y
  exact hp y a (u.hasEigenvalue hy)

theorem top_pure (A : Kernel K 2) [IsAffine A.X]
    [SmoothOfRelativeDimension 1 (A.X ↘ pt)] (ha : A.sheaf.IsPunctuallyPureOfWeight ι 0)
    (B : WeilSheaf K 2 T) (hb : B.IsPunctuallyPureOfWeight ι 0) :
    ((R 2).obj (multConv A (WeilSheaf.toComplex.obj B))).IsPunctuallyPureOfWeight ι 2 := by
  rw [multConv, boxTensor]
  exact top_aux (MellinMultConv.fst K A.X) (MellinMultConv.snd K A.X) _
    (MellinMultConv.affine_mul A) _ A.lisse ha B hb

end Relative

omit [Fintype K] in
theorem normalize_top [Finite K] {F : WeilSheaf K 2 T}
    (h : F.IsPunctuallyPureOfWeight ι 2) :
    ∃ Z : WeilSheaf K 2 T, Z.IsPunctuallyPureOfWeight ι 0 ∧
      ∀ n : ℕ, ∀ x : (L n)ˣ, ι (F.traceFunction n (gmPoint K n x)) =
        (Q : ℂ) ^ n * ι (Z.traceFunction n (gmPoint K n x)) := by
  have hq : 1 < Q := by exact_mod_cast Finite.one_lt_card
  let b : Eˣ := (Units.mk0 (Nat.card K : E) (by exact_mod_cast Nat.card_pos.ne'))⁻¹
  have hb : ι b = (Q : ℂ)⁻¹ := by simp [b]
  have ha : 2 * Real.logb Q ‖ι b‖ = -2 := by
    rw [hb, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.logb_inv,
      Real.logb_self_eq_one hq]
    norm_num
  have hz := h.constantTwist ha
  rw [add_neg_cancel] at hz
  refine ⟨_, hz, fun n x ↦ ?_⟩
  have hn : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by linarith)
  rw [traceFunction_constantTwist, map_mul, map_pow, hb, inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ hn)]

omit [Fintype K] in
theorem main_term [Finite K] (A : Kernel K 2) [IsAffine A.X]
    [SmoothOfRelativeDimension 1 (A.X ↘ pt)] (ha : A.sheaf.IsPunctuallyPureOfWeight ι 0)
    (B : WeilSheaf K 2 T) (hb : B.IsPunctuallyPureOfWeight ι 0) :
    ∃ Z : WeilSheaf K 2 T, Z.IsPunctuallyPureOfWeight ι 0 ∧
      ∃ C : ℝ, ∀ n : ℕ, ∀ x : (L n)ˣ,
      ‖ι ((multConv A (WeilSheaf.toComplex.obj B)).traceFunction n (gmPoint K n x)) -
        (Q : ℂ) ^ n * ι (Z.traceFunction n (gmPoint K n x))‖ ≤ C * ρ ^ n := by
  let M := multConv A (WeilSheaf.toComplex.obj B)
  have hw := hasWeightsAtMost_multConv A _ ha.isMixedOfWeightsAtMost
    ((WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr hb.isMixedOfWeightsAtMost)
  obtain ⟨Z, hz, he⟩ := normalize_top (top_pure A ha B hb)
  obtain ⟨a, h₀⟩ := uniform_sqrt ((hw 0).hasWeightsAtMost.mono (by norm_num : _ ≤ (1 : ℝ)))
  obtain ⟨b, h₁⟩ := uniform_sqrt ((hw 1).hasWeightsAtMost.mono (by norm_num : _ ≤ (1 : ℝ)))
  refine ⟨Z, hz, a + b, fun n x ↦ ?_⟩
  have hs (i : ℤ) (hi : i ∉ ({0, 1, 2} : Finset ℤ)) : IsZero ((R i).obj M) :=
    isZero_multConv_sheaf_outside _ _ i (by simp at hi; omega)
  let t (i : ℤ) := ((R i).obj M).traceFunction n (gmPoint K n x)
  have ht : M.traceFunction n (gmPoint K n x) = t 0 - t 1 + t 2 := by
    rw [M.traceFunction_eq_sum _ hs]
    norm_num [show (2 : ℤ).negOnePow = 1 by decide, t]
    ring
  rw [ht, map_add, map_sub, ← he, add_sub_cancel_right, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h₀ n x) (h₁ n x))

/-- A pure sheaf accounts for the whole deviation from a square-root bound. -/
theorem model (hd : SimplePure ι D) :
    ∃ Z : WeilSheaf K 2 T, Z.IsPunctuallyPureOfWeight ι 0 ∧
      ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ∀ t : (L n)ˣ,
      ‖corr ι D n t - (Q : ℂ) ^ n * ι (Z.traceFunction n (gmPoint K n t))‖ ≤ C * ρ ^ n := by
  obtain ⟨B, hb, ht⟩ := mirror hd
  obtain ⟨Z, hz, C, hc⟩ := main_term (window D) (window_pure hd) B hb
  obtain ⟨b, he⟩ := compare hd
  refine ⟨Z, hz, b + C, fun n hn t ↦ ?_⟩
  have hm : ι ((multConv (window D) (WeilSheaf.toComplex.obj B)).traceFunction n
      (gmPoint K n t)) = restricted ι D n t := by
    rw [traceFunction_multConv _ _ hn, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, WeilComplex.traceFunction_toComplex, ht _ hn, mul_inv_rev, inv_inv]
    rfl
  have hp : 1 ≤ Q := by exact_mod_cast (Nat.card_pos : 0 < Nat.card K)
  have h' := hc n t
  rw [hm] at h'
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (restricted ι D n t) _).trans
    (add_le_add ((he n hn t).trans ?_) h')
  exact le_mul_of_one_le_right ((norm_nonneg _).trans (he n hn t))
    (one_le_pow₀ (Real.one_le_rpow hp (by norm_num)))

end Correlation

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
