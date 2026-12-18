/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceTerminal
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
Quantitative control of dimensions and boundary terms under a single step.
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

local notation "δ" => Real.sqrt (q : ℝ)
local notation "A₁" => algebraMap K (L 1)

local notation "β" => (halfTwist K 2 ι : E)
variable {x y : Vertex K ι}

theorem weight_as (x : V) : x.weight = 2 * (x.size : ℝ) + x.off := by
  rw [weight_eq, cost, Int.cast_add]
  ring

theorem size_le_weight (x : V) : (x.size : ℝ) ≤ x.weight := by
  simpa [size] using x.rank_le_weight

theorem mid_le_weight (x : V) : (x.p : ℝ) + x.i ≤ x.weight := by
  rw [weight, p, i, z, fixedAt, fixedAt, size]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (rk x.rep), Nat.cast_nonneg (α := ℝ) (lineRank x.rep 0),
    Nat.cast_nonneg (α := ℝ) (lineRank x.rep 1)]

theorem p_le_weight (x : V) : (x.p : ℝ) ≤ x.weight := by
  refine le_trans (le_add_of_nonneg_right ?_) x.mid_le_weight
  simp [i]

theorem weight_twist (x : V) : x.twist.weight = x.weight := by
  rw [weight_as, weight_as, size_twist, off_twist]

include hq in
theorem weight_rev (x : V) : x.rev.weight = x.weight := by
  rw [weight_as, weight_as, size_rev, off_rev hq]

include hq in
theorem Stable.weight_mirror (h : x.Stable) : x.mirror.weight = x.weight := by
  rw [weight_as, weight_as, h.size_mirror, h.off_mirror hq]

include hq in
theorem Stable.rename (h : x.Stable) (l : List Bool) :
    (x.rename l).Stable ∧ (x.rename l).weight = x.weight := by
  induction l generalizing x with
  | nil => exact ⟨h, rfl⟩
  | cons i l ih =>
    cases i
    · exact ⟨(ih h.mirror).1, (ih h.mirror).2.trans (h.weight_mirror hq)⟩
    exact ⟨(ih h.rev).1, (ih h.rev).2.trans (weight_rev hq _)⟩

include hq in
theorem Stable.weight_toggle (h : x.Stable) (a b : Bool) : (x.toggle a b).weight = x.weight := by
  cases b
  · cases a
    · rfl
    exact x.weight_twist
  cases a
  · change x.mirror.twist.mirror.weight = _
    rw [h.mirror.twist.weight_mirror hq, weight_twist, h.weight_mirror hq]
  change x.twist.mirror.twist.mirror.weight = _
  rw [h.twist.mirror.twist.weight_mirror hq, weight_twist, h.twist.weight_mirror hq, weight_twist]

theorem weight_conf (x : V) : (conf hq x).weight ≤ 3 * x.weight := by
  have he := x.mid_le_weight
  rw [weight_as, weight_as x, off_conf, size_conf]
  push_cast
  have hi : 0 ≤ (x.twist.i : ℝ) := by simp [i]
  rw [weight_as] at he
  linarith

theorem weight_j (x : V) : (j hq x).weight ≤ 3 * x.weight := by
  simpa only [j, weight_twist] using weight_conf hq x.twist

theorem weight_ji (x : V) : (ji hq x).weight ≤ 3 * x.weight := by
  rw [ji, weight_twist]
  exact weight_conf hq x

theorem Paint.weight_le {a : K} (h : x.Paint a y) (ha : away a) :
    y.weight ≤ 2 * x.weight := by
  have he : (x.fixedAt a : ℝ) ≤ x.weight := by
    refine le_trans ?_ x.rank_le_weight
    have hl : lineRank x.rep a ≤ rk x.rep := rk_le _ _
    simpa [fixedAt] using (Nat.cast_le (α := ℝ)).mpr hl
  have hn : 0 ≤ (y.fixedAt a : ℝ) := by simp [fixedAt]
  rw [weight_as] at he
  rw [weight_as, weight_as, h.size, h.off ha]
  push_cast
  linarith

theorem weight_step (x : V) :
    ((step hq x).map weight).sum ≤ 18 * x.weight := by
  have eq (l : List (Vertex K ι)) : (l.map weight).sum =
      2 * ((l.map size).sum : ℤ) + (((l.map off).sum : ℤ) : ℝ) := by
    induction l with
    | nil => simp
    | cons y l ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, weight_as y]
      ring
  rw [eq, size_step, off_step]
  push_cast
  linarith [x.weight_as, x.p_le_weight, (j hq x).p_le_weight, (ji hq x).p_le_weight,
    weight_j hq x, weight_ji hq x]

theorem weight_neighbor (x : V) (hy : y ∈ step hq x) : y.weight ≤ 18 * x.weight := by
  refine le_trans ?_ (weight_step hq x)
  refine List.single_le_sum ?_ _ (List.mem_map_of_mem (f := weight) hy)
  intro t ht
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
  exact z.weight_pos.le

theorem norm_near (x : V) (n : ℕ) : ‖ι (x.near n)‖ ≤ x.weight := by
  change ‖ι (tr (x.rep.directImage.stalk _) n)‖ ≤ _
  rw [← rational]
  exact (norm_value x.pure _ _).trans x.rank_le_weight

theorem norm_far_le (x : V) (n : ℕ) : ‖ι (x.far n)‖ ≤ x.weight :=
  (norm_far x.pure n).trans x.rank_le_weight

include hq in
theorem ends_bound (x : V) : ‖ι (ends ι x.rep 1)‖ ≤ 8 * x.weight / δ := by
  have hb : 0 ≤ δ⁻¹ := by positivity
  have h₁ : δ⁻¹ ^ 2 ≤ δ⁻¹ := pow_le_of_le_one hb (inv_le_one_of_one_le₀ (delta_one K))
    (by decide)
  have he : ends ι x.rep 1 = β * (ji hq x).near 1 + β ^ 2 * x.near 1 +
      (β * (j hq x).far 1 + β ^ 2 * x.far 1) := by
    rw [ends, Curve.extra, Curve.extra, low_near hq, low_far hq, pow_one]
    rfl
  rw [he, map_add, map_add, map_add, div_eq_mul_inv]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  simp only [map_mul, map_pow, norm_mul, norm_pow, half_norm]
  have lo := mul_le_mul_of_nonneg_right h₁ x.weight_pos.le
  linarith [mul_le_mul_of_nonneg_left (((ji hq x).norm_near 1).trans (weight_ji hq x)) hb,
    mul_le_mul_of_nonneg_left (((j hq x).norm_far_le 1).trans (weight_j hq x)) hb,
    mul_le_mul_of_nonneg_left (x.norm_near 1) (sq_nonneg δ⁻¹),
    mul_le_mul_of_nonneg_left (x.norm_far_le 1) (sq_nonneg δ⁻¹)]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
