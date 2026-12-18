/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceHeights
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
Vanishing lengths at one obey the ordinary two-dimensional tensor rule.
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

def positive (x : V) (n : ℕ) := height K ι x.atOne (n + 1)
def negative (x : V) := height K ι x.atMinus

theorem roots_one {D G : W} (h : ∀ n, n ≠ 0 → values D n 1 = values G n 1) :
    rootsOf (stalkAt D 1) = rootsOf (stalkAt G 1) := by
  refine psum_ext (roots_nonzero _) (roots_nonzero _) fun n hn ↦ ?_
  rw [psum_roots, psum_roots]
  change tr (D.directImage.stalk _) _ = tr (G.directImage.stalk _) _
  rw [← rational, ← rational, map_one, h n hn]

theorem atOne_twist (x : V) : x.twist.atOne = x.atOne := by
  apply roots_one
  intro n hn
  rw [twist_value, values_twist _ hn one_ne_zero, chi, map_one, Int.cast_one, one_mul]

theorem atOne_rev (x : V) : x.rev.atOne = x.atOne := by
  apply roots_one
  intro n _
  rw [rev_val _ _ one_ne_zero, inv_one]

omit [Fintype K] in
theorem twistAt_congr [Finite K] {D G : LisseOnDenseOpen K 2}
    (hd : SimplePure ι D) (hg : SimplePure ι G)
    (he : values D = values G) (a : K) : values (twistAt a D) = values (twistAt a G) := by
  refine ((hd.atRoot a).same (hg.atRoot a) ?_).1
  refine ⟨1, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨{algebraMap K (galoisExtension K n) a}, by simp, fun t ht ↦ ?_⟩
  have ht' : t ≠ algebraMap K (galoisExtension K n) a := by simpa using ht
  rw [values_twistAt _ _ hn.ne' ht', values_twistAt _ _ hn.ne' ht', he, sub_self]

theorem atMinus_twist (x : V) : x.twist.atMinus = x.atMinus := by
  apply roots_one
  intro n hn
  have he := twistAt_congr x.twist.pure (x.pure.atRoot 0)
    (x.twist_value.trans x.pure.at_zero.1.symm) 1
  rw [he, (x.pure.commute 1 0).1, (x.pure.atRoot 1).at_zero.1, values_twist _ hn one_ne_zero,
    chi, map_one, Int.cast_one, one_mul]

theorem pos_twist (x : V) (n : ℕ) : x.twist.positive n = x.positive n := by
  rw [positive, atOne_twist]; rfl

theorem neg_twist (x : V) (n : ℕ) : x.twist.negative n = x.negative n := by
  rw [negative, atMinus_twist]; rfl

theorem pos_rev (x : V) (n : ℕ) : x.rev.positive n = x.positive n := by
  rw [positive, atOne_rev]; rfl

theorem pos_conf (x : V) (n : ℕ) : (conf hq x).positive n = x.negative n :=
  height_low (stalkAt (conf hq x).rep 1) (stalkAt (twistAt 1 x.rep) 1)
    ((pair hq x).finite 1).smaller (fun _ he ↦
      (x.pure.atRoot 1).stalk_bound 1 _ (NecklaceTwistedOrigin.eigen he)) n

theorem neg_conf (x : V) (n : ℕ) : (conf hq x).negative n = x.positive n := by
  rw [← pos_conf hq, conf_conf]

theorem pos_j (x : V) (n : ℕ) : (j hq x).positive n = x.negative n := by
  rw [j, pos_conf, neg_twist]

theorem neg_j (x : V) (n : ℕ) : (j hq x).negative n = x.positive n := by
  rw [j, neg_conf, pos_twist]

include hq in
theorem neg_rev (x : V) (n : ℕ) : x.rev.negative n = x.negative n := by
  rw [← pos_j hq, j_rev, pos_rev, ji, pos_twist, pos_conf]

theorem pos_step (x : V) (n : ℕ) :
    ((step hq x).map fun y ↦ y.positive n).sum =
      x.negative (n + 1) + x.negative (n - 1) := by
  have he := congrArg (fun s ↦ height K ι s (n + 1)) (lower_step hq x)
  have hs : ∀ z ∈ x.atMinus, ‖ι z‖ ≤ 1 :=
    fun _ hz ↦ (x.pure.atRoot 1).stalk_bound 1 _ (NecklaceTwistedOrigin.eigen hz)
  simpa only [positive, negative, height_pool, height_lower, height_extra _ hs] using he

theorem neg_step (x : V) (n : ℕ) :
    ((step hq x).map fun y ↦ y.negative n).sum =
      x.positive (n + 1) + x.positive (n - 1) := by
  have h := ((j_perm hq x).map (fun y ↦ y.positive n)).sum_eq
  simpa only [List.map_map, Function.comp_def, pos_step hq, pos_j, neg_j] using h

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
