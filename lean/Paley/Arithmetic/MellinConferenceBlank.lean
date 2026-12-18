/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceFresh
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
A constant rank-one datum and the exact Euler count for one quadratic column.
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

namespace Vertex

local notation "V" => Vertex K ι
variable (hq : Fintype.card K % 4 = 1)

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

open QuadraticGauss

structure Blank (ι : E →+* ℂ) (D : W) : Prop where
  pure : SimplePure ι D
  rank : rk D = 1
  val : ∀ n, n ≠ 0 → ∀ t, values D n t = 1

theorem exists_blank (ι : E →+* ℂ) : ∃ D : LisseOnDenseOpen K 2, Blank ι D := by
  classical
  have hz : (∅ : Finset K) ⊆ {0} := Finset.empty_subset _
  have hy : (0 : K) ∈ ({0} : Finset K) := Finset.mem_singleton_self _
  let P := firstInput hz hy
  have hp : SimplePure ι P :=
    ⟨isIrreducibleLisse_of_geometricallyIrreducible (first_geometric hz hy),
      first_pure hz hy ι⟩
  have hv {n : ℕ} (hn : n ≠ 0) (t : L n) (ht : t ≠ 0) : values P.kummerTwist n t = 1 := by
    have e : values P n t = chi E t := by
      apply ι.injective
      have h := first_trace hz hy (by simp) ι hn t (by simpa using ht)
      simpa [values, P, Arithmetic.mask, chi] using h
    rw [values_twist P hn ht, e, ← sq, chi_sq ht]
  refine ⟨_, hp.twist, ?_, ?_⟩
  · rw [rk_twist]
    let z := basePoint P
    rw [rk_eq P z]
    exact (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans
      (finrank_stalk_shiftKummerOnPunctured K 2 {0} 0 hy z)
  have hs : SimplePure ι (Curve.shift 1 P.kummerTwist) := ⟨hp.twist.simple, hp.twist.pure⟩
  have he : values P.kummerTwist = values (Curve.shift 1 P.kummerTwist) := by
    refine (hp.twist.same hs ?_).1
    refine ⟨2, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine ⟨{0, -1}, by grw [Finset.card_insert_le]; simp, fun t ht ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    rw [hv hn.ne' t ht.1, values_shift, map_one, hv hn.ne' _ (by
      simpa [add_eq_zero_iff_eq_neg] using ht.2), sub_self]
  intro n hn t
  by_cases ht : t = 0
  · rw [ht, he, values_shift, map_one, zero_add, hv hn 1 one_ne_zero]
  exact hv hn _ ht

universe v

theorem roots_empty (M : FrobeniusModule.{v} E)
    (h : ∀ n : ℕ, n ≠ 0 → tr M n = 0) : rootsOf M = 0 := by
  refine psum_ext (roots_nonzero _) (by simp) fun n hn ↦ ?_
  rw [psum_roots, h n hn]
  simp [psum]

theorem roots_single (M : FrobeniusModule.{v} E) {u : E} (hu : u ≠ 0)
    (h : ∀ n : ℕ, n ≠ 0 → tr M n = u ^ n) : rootsOf M = {u} := by
  refine psum_ext (roots_nonzero _) (by simpa using hu.symm) fun n hn ↦ ?_
  rw [psum_roots, h n hn]
  simp [psum]

theorem tr_of_rank_zero (M : FrobeniusModule.{v} E) (h : Module.finrank E M.carrier = 0)
    (n : ℕ) : tr M n = 0 := by
  have he : rootsOf M = 0 := Multiset.card_eq_zero.mp
    ((NecklaceTwistedOrigin.roots_card M).trans h)
  rw [← psum_roots, he]
  simp [psum]

theorem Blank.line (h : Blank ι D) (t : K) : lineRank D t = 1 := by
  have he : rootsOf (stalkAt D t) = {1} := by
    apply roots_single _ one_ne_zero
    intro n hn
    change tr (D.directImage.stalk _) _ = _
    rw [← rational, h.val n hn, one_pow]
  have hf := congrArg Multiset.card he
  rw [NecklaceTwistedOrigin.roots_card, Multiset.card_singleton] at hf
  exact hf

theorem Blank.at_root (h : Blank ι D) (a : K) : lineRank (twistAt a D) a = 0 := by
  have hi := lineRank_opposite D a
  rw [h.line, h.rank] at hi
  omega

theorem Blank.drop (h : Blank ι D) (a : K) : Drop (twistAt a D) a := by
  rw [Drop, h.at_root, rk_twistAt, h.rank]; decide

theorem Blank.column (h : Blank ι D) (a : K) {n : ℕ} (hn : n ≠ 0) (x : L n) :
    values (twistAt a D) n x = chi E (x - algebraMap K (L n) a) := by
  by_cases hx : x = algebraMap K (L n) a
  · rw [hx, rational, sub_self, chi_zero]
    exact tr_of_rank_zero (stalkAt (twistAt a D) a) (h.at_root a) n
  rw [values_twistAt _ _ hn hx, h.val n hn, mul_one]

theorem Blank.far (h : Blank ι D) (n : ℕ) (hn : n ≠ 0) : tr (atInfinity D) n = 1 := by
  have he : values (invert D) = values D := by
    refine (h.pure.inv.same h.pure ?_).1
    refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    refine ⟨{0}, by simp, fun t ht ↦ ?_⟩
    rw [values_inv _ _ (by simpa using ht), h.val _ hm.ne', h.val _ hm.ne', sub_self]
  rw [← invert_zero, he, h.val n hn]

theorem Blank.quadratic_far (h : Blank ι D) (a : K) (n : ℕ) (hn : n ≠ 0) :
    tr (atInfinity (twistAt a D)) n = 0 := by
  have he : values (invert (twistAt 0 D)) = values (twistAt 0 D) := by
    refine ((h.pure.atRoot 0).inv.same (h.pure.atRoot 0) ?_).1
    refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    refine ⟨{0}, by simp, fun t ht ↦ ?_⟩
    have ht' : t ≠ 0 := by simpa using ht
    rw [values_inv _ _ ht', h.column _ hm.ne', h.column _ hm.ne', map_zero,
      sub_zero, sub_zero, chi_inv ht', sub_self]
  rw [h.pure.infinity, ← h.pure.at_zero.2 n, ← invert_zero, he, h.column _ hn,
    map_zero, sub_zero, chi_zero]

include hq in
theorem Blank.euler (h : Blank ι D) (a : K) :
    middleRank (twistAt a D) + infRank (twistAt a D) = 0 := by
  have hm : rootsOf (middle (twistAt a D)) = 0 := by
    apply roots_empty
    intro n hn
    have he := (h.drop a).sum (h.pure.atRoot a).simple hn
    simp only [h.column _ hn, h.quadratic_far _ _ hn, add_zero] at he
    rw [Fintype.sum_equiv (Equiv.subRight (algebraMap K (L n) a))
      (fun x ↦ chi E (x - algebraMap K (L n) a))
      (chi E) (fun _ ↦ rfl), sum_chi (mod4 _ hq)] at he
    exact neg_eq_zero.mp he.symm
  have hi := roots_empty _ (h.quadratic_far a)
  have H := congrArg Multiset.card hm
  have I := congrArg Multiset.card hi
  rw [NecklaceTwistedOrigin.roots_card, Multiset.card_zero] at H I
  exact Nat.add_eq_zero_iff.mpr ⟨H, I⟩

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
