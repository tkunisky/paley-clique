/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceChanges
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
The total generic rank and the two pieces of the stalk at one after a signed step.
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

def atOne (x : V) := rootsOf (stalkAt x.rep 1)
def atMinus (x : V) := rootsOf (stalkAt (twistAt 1 x.rep) 1)

theorem atOne_eq (x : V) {G P : W} (h : Double ι x.rep 1 G P) :
    pool (step hq x) atOne =
      rootsOf (stalkAt P 1) + x.atMinus.map (b ^ 2 * ·) := by
  classical
  apply psum_ext (zero_not_pool _ _ fun _ _ ↦ roots_nonzero _)
  · exact fun he ↦ (Multiset.mem_add.mp he).elim (roots_nonzero _)
      (scaled_ne_zero (pow_ne_zero 2 (Units.ne_zero _)) (roots_nonzero _))
  intro n hn
  have he := step_trace hq x hn (t := algebraMap K (L n) 1) (by simp)
  rw [h.formula x.pure one_ne_zero hn] at he
  simp only [psum_pool, atMinus, psum_roots, psum_add, psum_mul]
  rw [pow_right_comm]
  simpa only [chi, map_one (quadraticChar K), Int.cast_one, one_pow, mul_one,
    rational, stalkAt] using he

theorem fixedAt_step (x : V) {G P : W} (h : Double ι x.rep 1 G P) :
    ((step hq x).map fun y ↦ y.fixedAt 1).sum =
      lineRank P 1 + (lineRank (twistAt 1 x.rep) 1 : ℤ) := by
  have hc := congrArg Multiset.card (atOne_eq hq x h)
  simp only [card_pool, atOne, atMinus, Multiset.card_add, Multiset.card_map,
    NecklaceTwistedOrigin.roots_card] at hc
  simpa only [Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_add,
    fixedAt, lineRank, stalkAt] using congrArg (Nat.cast : ℕ → ℤ) hc

theorem lower_step (x : V) :
    pool (step hq x) (fun y ↦ lower ι y.atOne) = extraRoots K ι x.atMinus := by
  obtain ⟨G, P, h⟩ := (x.marked.mask 1).double hq x.pure
  classical
  have he : lower ι (rootsOf (stalkAt P 1)) = lower ι x.atMinus := by
    apply psum_ext
    · exact fun hr ↦ roots_nonzero _ (Multiset.mem_filter.mp hr).1
    · exact fun hr ↦ roots_nonzero _ (Multiset.mem_filter.mp hr).1
    intro n hn
    simpa only [chi, map_one (quadraticChar K), Int.cast_one, one_pow, one_mul, low, atMinus]
      using h.at_point one_ne_zero hn
  have hs : SmallRoots ι (x.atMinus.map (b ^ 2 * ·)) := by
    have hb : SmallRoots ι (extraRoots K ι x.atMinus) :=
      extraRoots_small K (roots_nonzero _) (fun _ hu ↦
        (x.pure.atRoot 1).stalk_bound 1 _ (NecklaceTwistedOrigin.eigen hu))
    exact ⟨fun hz ↦ hb.1 (Multiset.mem_add.mpr (.inr hz)),
      fun _ hy ↦ hb.2 _ (Multiset.mem_add.mpr (.inr hy))⟩
  have hw := congrArg (lower ι) (atOne_eq hq x h)
  rw [lower_sum, he, hs.lower_eq] at hw
  simp only [lower, filter_pool, extraRoots] at hw ⊢
  exact hw

theorem inner_counts (x : V) {G P : W} (h : Double ι x.rep 1 G P) :
    (lineRank (twistAt 0 G) 0 : ℤ) = (ji hq x).z ∧
    (infRank G : ℤ) = (j hq x).i ∧ middleRank G + infRank G = infRank x.rep := by
  classical
  have hz := h.at_zero one_ne_zero 0
  rw [low_near hq, pow_zero, pow_zero, one_mul, one_mul, one_mul, ← cast_near, zero_tr] at hz
  have hi := h.inside.flip.infinity.low_trace 0
  rw [x.pure.twice_low, low_far hq, pow_zero, one_mul, one_mul, ← cast_far, zero_tr] at hi
  have hh : infRank (twistAt 1 x.rep).kummerTwist = middleRank G + infRank G :=
    h.inside.flip.infinity.rank
  have ht := x.pure.twice_infty 1 0
  simp only [zero_tr, Nat.cast_inj] at ht
  refine ⟨?_, ?_, hh.symm.trans ht⟩
  · apply Int.cast_injective (α := E)
    rw [Int.cast_natCast]
    exact hz
  apply Int.cast_injective (α := E)
  rw [Int.cast_natCast]
  exact hi.symm

theorem size_step (x : V) : ((step hq x).map size).sum =
    2 * x.size + 2 * x.p + (j hq x).p + (ji hq x).p := by
  obtain ⟨G, P, h⟩ := (x.marked.mask 1).double hq x.pure
  obtain ⟨hz, hi, hmid⟩ := inner_counts hq x h
  rw [z_ji hq] at hz
  rw [i_j hq] at hi
  have hg := mask_rank x.pure x.marked.protected h.inside
  have hp := mask_rank h.inside.right h.inside.keep h.outside
  have h0 := defect_pair h.inside 0
  rw [rk_twistAt, lineRank_mask zero_ne_one] at h0
  have h1 := defect_pair h.outside 1
  rw [rk_twistAt, lineRank_mask one_ne_zero] at h1
  have h2 := defect_pair h.inside 1
  rw [rk_twistAt] at h2
  have he := defect_step hq x one_ne_zero
  simp only [defect, sum_sub, fixedAt_step hq x h] at he
  unfold z fixedAt at hz
  unfold i at hi
  simp only [fixedAt] at he
  unfold size p at *
  omega

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
