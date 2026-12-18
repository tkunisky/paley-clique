/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubePair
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
# The rank-three trace

The input is the normalized Legendre sheaf twisted by the sign at zero.
The third Jacobi transform has two roots of modulus one at the nonzero singularity.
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
local notation "b" => (halfTwist K 2 ι : E)
variable (hq : Fintype.card K % 4 = 1)

open Ordinary

open LegendreSheaf LegendreSecondMoment NecklaceLocalFourier

structure Cubic (ι : E →+* ℂ) (G : W) : Prop where
  pure : SimplePure ι G
  rank : rk G = 3
  val : ∀ n, n ≠ 0 → ∀ t, values G n t = ((halfTwist K 2 ι : E) ^ n) ^ 2 * cubeSum E t
  branch : lineRank G 1 = 2
  roots : UnitRoots ι (rootsOf (stalkAt G 1))
  regular : ∀ t, t ≠ 0 → t ≠ 1 → lineRank G t = 3

theorem LegInput.next_val (h : LegInput ι D) (e : CorePair ι (twistAt 0 D) G)
    {n : ℕ} (hn : n ≠ 0) (t : L n) :
    values G n t = (b ^ n) ^ 2 * cubeSum E t := by
  have eq := congrFun (e.forward n hn) t
  have hz : values (twistAt 0 D) n (algebraMap K (L n) 0) = 0 := by
    rw [rational]
    exact tr_of_rank_zero _ h.origin n
  rw [← canonical_mask D 0 hn, hz, map_zero, Pi.add_apply,
    tr_of_rank_zero _ h.twice n, mul_zero, add_zero] at eq
  rw [← eq, H, cubeSum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mask_zero, sub_zero, h.val n hn, legTrace,
    show (legendreTraceSum (L n) x : E) = cubicSum (L n) x by
      rw [legendreTraceSum, Int.cast_sum]; rfl]
  ring

include hq in
theorem LegInput.next (h : LegInput ι D) : ∃ G : LisseOnDenseOpen K 2, Cubic ι G := by
  classical
  have hz := h.at_mark hq (a := 0) (Or.inl rfl)
  have ho := h.at_mark hq (a := 1) (Or.inr rfl)
  have hd : Drop D 1 := by rw [Drop, ho, h.rank]; decide
  obtain ⟨G,hg⟩ := core_pair hq (h.pure.atRoot 0)
    (by rw [Drop, h.origin, rk_twistAt, h.rank]; decide) (hd.mask one_ne_zero)
    (by rw [h.twice, rk_twistAt, h.rank]; decide)
  have hsum := hd.euler one_ne_zero h.pure.simple
  rw [h.mid,h.far,hz,h.origin] at hsum
  have hi : infRank G.kummerTwist = middleRank (twistAt 0 D) + infRank (twistAt 0 D) :=
    hg.infinity.rank
  have hr := hg.rank
  rw [h.twice, rk_twistAt, h.rank] at hr
  have hr₃ : rk G = 3 := by omega
  have hr' (t : K) (ht : t ≠ 0) : lineRank G t = lineRank D t + 1 := by
    have he := hg.defect t
    rw [rk_twistAt, h.rank, lineRank_mask ht] at he
    omega
  refine ⟨G, hg.right, hr₃, fun n hn ↦ h.next_val hg hn, by rw [hr' 1 one_ne_zero, ho],
    ?_, fun t ht hu ↦ ?_⟩
  · have hr₀ : rootsOf (stalkAt (twistAt 1 (twistAt 0 D)) 1) = 0 := by
      apply roots_empty
      intro n hn
      rw [h.pure.mask_swap one_ne_zero hn, tr_of_rank_zero _ h.branch n, mul_zero]
    rw [(hg.finite 1).roots, hr₀, Multiset.map_zero, add_zero]
    exact unit_middle ((h.pure.atRoot 0).atRoot 1)
  rw [hr' t ht]
  have er : lineRank D t = 2 := h.toLeg.regular _ (linePoint_injective.ne ht)
    (linePoint_injective.ne hu)
  rw [er]

include hq in
theorem cubic (ι : E →+* ℂ) : ∃ G : LisseOnDenseOpen K 2, Cubic ι G := by
  obtain ⟨D,h⟩ := leg_input hq ι
  exact h.next hq

theorem cubic_sign_equiv {k l : Type} [Field k] [Field l] [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] (e : k ≃+* l) (t : k) :
    cubeSum E (e t) = cubeSum E t := by
  symm
  unfold cubeSum
  refine Fintype.sum_equiv e.toEquiv _ _ fun x ↦ ?_
  change _ = chi E (e t - e x) * chi E (e x) * _
  have he (u : k) : chi E (e u) = chi E u := by
    by_cases h : u = 0
    · simp [h]
    have ht : e u ≠ 0 := (map_ne_zero_iff e e.injective).mpr h
    unfold chi
    by_cases hu : IsSquare u
    · rw [(quadraticChar_one_iff_isSquare ht).mpr (hu.map e),
        (quadraticChar_one_iff_isSquare h).mpr hu]
    have h' : ¬IsSquare (e u) := fun g ↦ hu (by simpa using g.map e.symm)
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr h',
      quadraticChar_neg_one_iff_not_isSquare.mpr hu]
  rw [← map_sub, he, he]
  congr 1
  rw [legendreTraceSum,legendreTraceSum,Int.cast_sum,Int.cast_sum]
  refine Fintype.sum_equiv e.toEquiv _ _ fun y ↦ ?_
  change chi E (y * (y - 1) * (y - x)) = chi E (e y * (e y - 1) * (e y - e x))
  rw [← he (y * (y - 1) * (y - x)), map_mul, map_mul, map_sub, map_one, map_sub]

include hq in
theorem Cubic.full_locus (h : Cubic ι D) {d : ℕ} (hd : d ≠ 0) (t : L d)
    (ht : t ≠ 0) (hu : t ≠ 1) :
    Module.finrank E (D.directImage.stalk (locus t)).carrier = 3 := by
  have : Fact (ringChar (L d) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  obtain ⟨B,hB⟩ := cubic (extension_card hq hd) ι
  obtain ⟨s, hs, h₀, es⟩ := series_point (P := D) hd t
  let r := rootsOf (stalkAt B t)
  have he : s 0 = psum r 0 := by
    apply hs.eq_zero (psum_series (roots_nonzero _))
    intro n hn
    rw [es n hn, psum_roots, ← rational]
    change values D _ _ = _
    rw [h.val _ (mul_ne_zero hd hn), hB.val n hn,
      extension_half K (L d) ι, finrank_galoisExtension _ _ hd, pow_mul,
      ← cubic_sign_equiv (tower hd n hn), tower_lift hd t n hn]
  have hr : r.card = 3 := (roots_card _).trans (hB.regular t ht hu)
  rw [h₀, psum_zero, hr] at he
  exact Nat.cast_injective (R := E) he

include hq in
theorem Cubic.full (h : Cubic ι D) (x : (Y).finitePoints)
    (hx : x ≠ linePoint 0) (hy : x ≠ linePoint 1) :
    Module.finrank E (D.directImage.stalk x).carrier = 3 := by
  obtain ⟨t, ht⟩ := coord_exists x (((Y) ↘ pt).degreeOver_ne_zero x.property) (dvd_refl _)
  rw [← ht] at hx hy ⊢
  apply h.full_locus hq (((Y) ↘ pt).degreeOver_ne_zero x.property)
  · intro he
    exact hx (by rw [he, ← map_zero (algebraMap K _), locus_base])
  intro he
  exact hy (by rw [he, ← map_one (algebraMap K _), locus_base])

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
