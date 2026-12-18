/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareGeneric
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
The Jacobi transform of the difference tends uniformly to zero.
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

namespace QuartetSquare

theorem signed_bound (hq : q % 4 = 1) (hd : SimplePure ι D) {m : ℕ} (hm : m ≠ 0) (x : (L m)ˣ)
    (f : SquareFiber ι D x.val) : ‖ι (signedSquare ι D m x.val)‖ ≤
      (Module.finrank E ((part hq ι D 1).stalk (place x)).carrier : ℝ) := by
  have he : spectrum (part hq ι D 1) x =
      (f.top + f.rest) + ((endRoots ι D).map (· ^ m) + diag ι D x) +
        spectrum (part hq ι D 2) x := by
    refine psum_ext (roots_dilate _ _) ?_ ?_
    · simp only [Multiset.mem_add, spectrum, roots_dilate, f.pure.nonzero, f.small.1,
        (small_power (endRoots_small hd) hm).1, (diag_small hd hm x).1, or_self, not_false_eq_true]
    intro n hn
    obtain ⟨u, hu, hu', hv⟩ := f.powers n hn
    let y := Units.mk0 u hu
    simp only [psum_add, spectrum_power _ x y hu', part_trace hq _ _ (mul_ne_zero hm hn),
      psum_dilate, endRoots_trace, diag_trace ι D x y hu',
      traceFunction_eq_zero_of_isZero _ (no_zero hq ι D)]
    rw [signedSquare] at hv
    change squareRaw _ _ u + _ + _ = _
    rw [squareRaw]
    change _ = _ + (_ + _ * values D _ u) + _
    linear_combination hv
  have hh : (f.top + f.rest).card ≤ (spectrum (part hq ι D 1) x).card := by
    simp only [he, Multiset.card_add]
    omega
  rw [spectrum, Multiset.card_map, NecklaceTwistedOrigin.roots_card] at hh
  rw [f.first, ← psum_add]
  refine (norm_first (ι := ι) ?_).trans (Nat.cast_le.mpr hh)
  exact fun z hz ↦ (Multiset.mem_add.mp hz).elim (fun ht ↦ (f.pure z ht).le)
    (fun ht ↦ (f.small.2 z ht).le)

namespace Output

variable (o : Output ι D)

def residual (n : ℕ) := signedSquare ι D n - traceList o.terms n

def exceptions := (torusIn K).mapFinitePoints '' o.bad

theorem exceptions_finite : o.exceptions.Finite := o.finite.image _

theorem residual_eq {n : ℕ} (hn : n ≠ 0) {x : L n} (hx : x ≠ 0)
    (he : locus x ∉ o.exceptions) : o.residual n x = 0 := by
  let u := Units.mk0 x hx
  rw [residual, Pi.sub_apply, sub_eq_zero]
  exact o.eqn hn u (fun h ↦ he ⟨place u, h, place_locus _⟩)

theorem residual_bound (hq : q % 4 = 1) (hd : SimplePure ι D) (hm : Marked D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), n ≠ 0 → ∀ x : L n, x ≠ 0 → ‖ι (o.residual n x)‖ ≤ C := by
  classical
  obtain ⟨B, hb, he⟩ := list_bound o.terms o.simple
  let r (z : (T).finitePoints) := Module.finrank E ((part hq ι D 1).stalk z).carrier
  let N := o.finite.toFinset.sup r
  refine ⟨(N : ℝ) + B, by positivity, fun n hn x hx ↦ ?_⟩
  let u := Units.mk0 x hx
  by_cases hy : place u ∈ o.bad
  · have hu : r (place u) ≤ N := Finset.le_sup (f := r) (o.finite.mem_toFinset.mpr hy)
    obtain ⟨f⟩ := square_fiber hq hd hm hn u.ne_zero
    rw [residual, Pi.sub_apply, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add
      ((signed_bound hq hd hn u f).trans (Nat.cast_le.mpr hu)) (he n x))
  have hu : signedSquare ι D n x = traceList o.terms n x := o.eqn hn u hy
  rw [residual, Pi.sub_apply, hu, sub_self, map_zero, norm_zero]
  positivity

end Output

theorem Output.decay (o : Output ι D) (hq : q % 4 = 1) (hd : SimplePure ι D) (hm : Marked D) :
    UniformDecay ι (jacobi ι o.residual) := by
  obtain ⟨M, hm', he⟩ := o.residual_bound hq hd hm
  obtain ⟨N, hn⟩ := points_above o.exceptions_finite
  refine ⟨fun n ↦ ‖ι (b ^ n)‖ * (N * M), ?_, fun n h x _ ↦ ?_⟩
  · simpa only [zero_mul] using (tends_zero_half ι K).mul_const (N * M)
  obtain ⟨S, hs, hu⟩ := hn n
  refine (jacobi_bound (S := S) (fun y hy hy' ↦ o.residual_eq h hy' (hu y hy))
    hm' (he n h) (b ^ n) x).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hm')
    (norm_nonneg _)

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
