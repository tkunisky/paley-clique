/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareCounts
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
Stalk roots of negative weight at any nonzero point.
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

theorem defect_step (x : V) {t : K} (ht : t ≠ 0) :
    ((step hq x).map fun y ↦ y.defect t).sum = 2 * x.defect t := by
  have he (D : W) : (deficit D t : ℤ) = (rk D : ℤ) - lineRank D t :=
    Nat.cast_sub (rk_le D (linePoint t))
  rw [step_map hq x _ (fun G ↦ (deficit G t : ℤ)) (fun _ _ ↦ by
    rw [asVertex, defect, size_make, fixedAt_make, he])]
  have h := congrArg (Nat.cast : ℕ → ℤ) ((out hq x).deficit hq x.pure x.marked ht)
  rw [Nat.cast_list_sum, List.map_map, Nat.cast_mul, Nat.cast_ofNat, he] at h
  exact h

theorem off_step (x : V) : ((step hq x).map off).sum = 2 * x.off := by
  change ((step hq x).map fun y ↦ y.mass - y.defect 1).sum = _
  rw [sum_sub, mass_step, defect_step _ _ one_ne_zero, off, mul_sub]

def stalkRoots (x : V) (t : K) := rootsOf (stalkAt x.rep t)

theorem lower_step (x : V) {t : K} (ht : t ≠ 0) :
    pool (step hq x) (fun y ↦ lower ι (stalkRoots y t)) =
      slight K ι (stalkRoots x t) := by
  obtain ⟨s, hs, he⟩ := at_point hq x.pure x.marked ht
  have h : pool (step hq x) (fun y ↦ stalkRoots y t) = s + slight K ι (stalkRoots x t) := by
    apply psum_ext (zero_not_pool _ _ fun _ _ ↦ roots_nonzero _)
    · exact fun hz ↦ (Multiset.mem_add.mp hz).elim hs.nonzero (small_at x.pure t).1
    intro n hn
    have hv := step_trace hq x hn (t := algebraMap K (L n) t)
      ((map_ne_zero_iff _ (algebraMap K _).injective).mpr ht)
    rw [he n hn] at hv
    simp only [psum_pool, stalkRoots, psum_roots, psum_add]
    simpa only [rational, stalkAt] using hv
  have hl := congrArg (lower ι) h
  rw [stalkRoots, (small_at x.pure t).sep hs] at hl
  simpa only [lower, filter_pool, stalkRoots] using hl

theorem pos {x y : V} {t : K} (ht : t ≠ 0) (hx : 0 < x.defect t) (hy : y ∈ step hq x) :
    0 < y.defect t := by
  obtain ⟨G, hg, he⟩ := (mem_step hq).mp hy
  have hd : Drop x.rep t := by unfold defect size fixedAt at hx; unfold Drop; omega
  have h := (out hq x).drop x.pure hq x.marked hg ht hd
  have h' := iso_drop (values_iso ((out hq x).simple _ hg) y.pure he.symm).some h
  unfold Drop at h'
  unfold defect size fixedAt
  omega

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
