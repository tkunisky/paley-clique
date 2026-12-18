/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceCorrelationTop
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
# Dilations that move a rank drop
The source and its dilation are separated by a rank comparison.
That comparison also separates them after any constant twist of weight zero.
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

omit [Fintype K] in
theorem simple_phase [Finite K] {D : W} (hd : SimplePure ι D) (hu : ‖ι u‖ = 1) :
    SimplePure ι (D.constantTwist u) := by
  have hw := hd.pure.constantTwist (b := u) (c := 0) (by simp [hu])
  rw [add_zero] at hw
  exact ⟨hd.simple.constantTwist u, hw⟩

omit [Fintype K] in
theorem rank_phase [Finite K] (D : W) (u : Eˣ) : rk (D.constantTwist u) = rk D := by
  let x := basePoint D
  rw [rk_eq (D.constantTwist u) x, rk_eq D x]
  exact (D.sheaf.nonempty_equiv_stalk_constantTwist u x).some.toLinearEquiv.finrank_eq

omit [Fintype K] in
theorem phase_value [Finite K] (D : W) (u : Eˣ) (n : ℕ) (x : L n) :
    values (D.constantTwist u) n x = (u : E) ^ n * values D n x :=
  let := Fintype.ofFinite K
  val_constantTwist D u n x

theorem phase_drop {D : W} {a : K} (ha : Drop D a) (u : Eˣ) :
    Drop (D.constantTwist u) a := by
  have h : lineRank (D.constantTwist u) a = lineRank D a := by
    apply Nat.cast_injective (R := E)
    rw [← rational_rank, ← rational_rank, phase_value, pow_zero, one_mul]
  rw [Drop, h, rank_phase]
  exact ha

theorem line_scale (D : W) (t : Kˣ) (a : K) :
    lineRank (scale t D) a = lineRank D (t.val * a) := by
  apply Nat.cast_injective (R := E)
  rw [← rational_rank, ← rational_rank, values_scale, map_mul]

theorem phase_ne (hd : SimplePure ι D) (hg : SimplePure ι G) {a : K} (ha : Drop D a)
    (t : Kˣ) (ht : lineRank G (t.val * a) = rk G) (hu : ‖ι u‖ = 1) :
    values (D.constantTwist u) ≠ values (scale t G) := by
  intro he
  have hs : SimplePure ι (scale t G) := ⟨simple_scale hg.simple t, pure_scale hg.pure t⟩
  have h := iso_drop (values_iso (simple_phase hd hu) hs he).some (phase_drop ha u)
  rw [Drop, line_scale, ht, rk_scale] at h
  exact lt_irrefl _ h

theorem totals_zero (l m : List W) (ι : E →+* ℂ)
    (h : ∀ A ∈ l, ∀ B ∈ m, Mean (fun n ↦ dot ι n (tor A n) (tor B n)) 0) :
    Mean (fun n ↦ dot ι n (totalTor l n) (totalTor m n)) 0 := by
  induction m with
  | nil =>
    simp only [dot, totalTor, traceList, List.map_nil, List.sum_nil, innerValue, map_zero,
      mul_zero, Complex.zero_re, Finset.sum_const_zero, zero_div]
    exact mean_zero
  | cons B m ih =>
    have he := mean_add (total_zero l B ι (fun A ha ↦ h A ha B List.mem_cons_self))
      (ih fun A ha G hg ↦ h A ha G (List.mem_cons_of_mem B hg))
    rw [add_zero] at he
    refine mean_eq he (Eventually.of_forall fun n ↦ ?_)
    rw [total_cons, dot_symm _ _ (totalTor l _), dot_symm _ _ (totalTor l _),
      dot_symm _ _ (totalTor l _), dot_add]

theorem phase_mean (l : List W) (hl : ∀ D ∈ l, SimplePure ι D)
    {a : K} (h : ∀ D ∈ l, Drop D a) (t : Kˣ)
    (ht : ∀ G ∈ l, lineRank G (t.val * a) = rk G) (hu : ‖ι u‖ = 1) :
    Mean (fun n ↦ dot ι n (totalTor (l.map fun D ↦ D.constantTwist u) n)
      (totalTor (l.map (scale t)) n)) 0 := by
  refine totals_zero _ _ _ fun A hA B hB ↦ ?_
  obtain ⟨D, hd, rfl⟩ := List.mem_map.mp hA
  obtain ⟨G, hg, rfl⟩ := List.mem_map.mp hB
  exact dot_distinct (simple_phase (hl D hd) hu)
    ⟨simple_scale (hl G hg).simple t, pure_scale (hl G hg).pure t⟩
    (phase_ne (hl D hd) (hl G hg) (h D hd) t (ht G hg) hu)

end Correlation

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
