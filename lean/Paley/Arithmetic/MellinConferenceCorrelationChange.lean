/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceCorrelationPhase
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
# Transport of the twisted correlations to larger base fields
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

private theorem list_rank (s : List W) (z : K) :
    (s.map fun G ↦ lineRank G z).sum ≤ (s.map rk).sum ∧
    ((s.map fun G ↦ lineRank G z).sum = (s.map rk).sum →
      ∀ G ∈ s, lineRank G z = rk G) := by
  induction s with
  | nil => simp
  | cons G s ih =>
    have hG : lineRank G z ≤ rk G := rk_le G _
    simp only [List.map_cons, List.sum_cons]
    refine ⟨Nat.add_le_add hG ih.1, fun he H hH ↦ ?_⟩
    rcases List.mem_cons.mp hH with rfl | hh
    · have := ih.1; omega
    exact ih.2 (by omega) H hh

theorem total_phase (s : List W) (u : Eˣ) (n : ℕ) (x : (L n)ˣ) :
    totalTor (s.map fun G ↦ G.constantTwist u) n x =
      (u : E) ^ n * totalTor s n x := by
  simp only [totalTor, traceList, List.map_map, Function.comp_def, phase_value,
    List.sum_map_mul_left]

theorem total_scale (s : List W) (t : Kˣ) (n : ℕ) (x : (L n)ˣ) :
    totalTor (s.map (scale t)) n x =
      traceList s n (algebraMap K (L n) t.val * x.val) := by
  simp only [totalTor, traceList, List.map_map, Function.comp_def, values_scale]

section Larger

variable {F : Type} [Field F] [Fintype F] [Algebra K F] [Fact (ringChar F ≠ 2)]
local notation "B" n:max => galoisExtension F n

variable (e : Expansion ι F D)

include e in
theorem full_components (z : F) (h : fullAt D (under K z)) :
    ∀ G ∈ e.terms, lineRank G z = rk G :=
  (list_rank e.terms z).2 ((e.rank_here z).symm.trans (Eq.trans h e.rank))

def sumPair (e : Expansion ι F D) (t : Fˣ) (u : Eˣ) (n : ℕ) :=
  dot ι n (totalTor (e.terms.map fun G ↦ G.constantTwist u) n)
    (totalTor (e.terms.map (scale t⁻¹)) n)

theorem sumPair_mean (t : Fˣ) {a : Kˣ} (ha : Drop D a.val)
    (ht : fullAt D (under K ((t⁻¹).val * algebraMap K F a.val))) (hu : ‖ι u‖ = 1) :
    Mean (sumPair e t u) 0 :=
  phase_mean e.terms e.simple (fun G hg ↦ e.drop G hg a.val ha) t⁻¹ (full_components e _ ht) hu

theorem sumPair_eq {m n : ℕ} (w : Levels K F m n) (x : (L m)ˣ) (t : Fˣ)
    (ht : w.e x.val = algebraMap F _ t.val) (u : Eˣ) :
    sumPair e t u n = (ι u ^ n * corr ι D m x).re / Q ^ m := by
  have heq : (Nat.card F : ℝ) ^ n = Q ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := F), Nat.cast_pow, ← pow_mul, ← w.size]
  unfold sumPair dot corr dilation
  rw [heq, mul_sum, Complex.re_sum]
  congr 1
  symm
  refine Fintype.sum_equiv (Units.mapEquiv w.e.toMulEquiv).toEquiv _ _ fun y ↦ ?_
  have hv : w.e (y * x⁻¹).val = algebraMap F (B n) (t⁻¹).val * w.e y.val := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, ht, mul_comm,
      Units.val_inv_eq_inv_val, map_inv₀]
  rw [innerValue, total_phase, total_scale]
  simp only [tor]
  rw [map_mul, map_pow, mul_assoc,
    e.trace w, e.trace w, hv]
  rfl

end Larger

/-- The lift of the dilation may be chosen separately in each degree.
Its closed point is fixed. -/
theorem transported (hd : SimplePure ι D) {a : Kˣ} (ha : Drop D a.val)
    {m : ℕ} (hm : m ≠ 0) (x : (L m)ˣ) (hx : fullAt D (locus (moved a x)))
    (hu : ‖ι u‖ = 1) :
    ∃ f : ℕ → ℝ, Mean f 0 ∧ ∀ n : ℕ, n ≠ 0 → ∃ y : (L(m * n))ˣ,
      locus y.val = locus x.val ∧ f n = (ι u ^ n * corr ι D (m * n) y).re / Q ^ (m * n) := by
  let M := L m
  have hr : Module.finrank K M = m := finrank_galoisExtension K m hm
  have : Fact (ringChar M ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  obtain ⟨e⟩ := any_field M hd
  obtain ⟨w⟩ := levels K M one_ne_zero (show m = _ from by rw [hr, mul_one])
  obtain ⟨v, hv⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (finrank_galoisExtension M 1 one_ne_zero)).2 (w.e x.val)
  have hnz : v ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact x.ne_zero (w.e.injective (hv.symm.trans (map_zero _).symm))
  let t := Units.mk0 v hnz
  have ht : w.e x.val = algebraMap M _ t.val := hv.symm
  have hp : locus x.val = under K t.val := point_under w x.val t.val ht
  have hq : w.e (moved a x) = algebraMap M _ ((t⁻¹).val * algebraMap K M a.val) := by
    rw [moved, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_mul, map_inv₀, ht,
      w.base, map_mul, map_inv₀, mul_comm]
  rw [show locus (moved a x) = _ from point_under w _ _ hq] at hx
  refine ⟨sumPair e t u, sumPair_mean e t ha hx hu, fun n hn ↦ ?_⟩
  obtain ⟨p⟩ := levels K M hn (show m * n = _ from by rw [hr])
  let y := p.e.symm (algebraMap M _ t.val)
  have hy : p.e y = algebraMap M _ t.val := p.e.apply_symm_apply _
  have hy' : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact t.ne_zero ((algebraMap M _).injective (hy.symm.trans (map_zero _).symm))
  exact ⟨Units.mk0 y hy', (point_under p y t.val hy).trans hp.symm,
    sumPair_eq e p _ t hy u⟩

end Correlation

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
