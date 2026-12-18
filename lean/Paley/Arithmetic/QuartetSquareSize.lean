/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareIndexValue
public import Paley.Arithmetic.QuartetSquareCenter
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
The rank after one step from the constant value of the adjusted index.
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

include hq in
theorem end_count (x : V) :
    ((endRoots ι x.rep).card : ℤ) =
      (x.z + (ji hq x).z + (ji hq (ji hq x)).z) +
      (x.i + (j hq x).i + (j hq (j hq x)).i) := by
  apply Int.cast_injective (α := E)
  rw [Int.cast_natCast, ← psum_zero, endRoots_trace, Third.ends_trace hq]
  simp only [Int.cast_add, cast_near, cast_far, pow_zero, one_pow, one_mul]

theorem rank_identity (x : V) :
    ((step hq x).map size).sum + ((endRoots ι x.rep).card : ℤ) - 2 * x.size = 3 * x.mass := by
  obtain ⟨u, hu⟩ := exists_normal x.pure.simple
  have e := index_one hq x.pure x.marked hu
  have h := (out hq x).index hq x.pure x.marked (norm_pos_iff.mpr u.ne_zero) hu
    one_ne_zero (1 : (L 1)ˣ)
  have ht : locus (1 : (L 1)) = linePoint (1 : K) := by
    rw [← map_one (algebraMap K (L 1)), locus_base]
  rw [e, Units.val_one, ht, count_ends hu] at h
  have hf : ((step hq x).map fun y ↦ y.fixedAt 1).sum =
      (((out hq x).terms.map fun G ↦ sizeAt G (linePoint 1)).sum : ℤ) := by
    rw [step_map hq x (fun y ↦ y.fixedAt 1) (fun G ↦ (lineRank G 1 : ℤ))
      (fun _ _ ↦ by rw [asVertex, fixedAt_make]), Nat.cast_list_sum, List.map_map]
    rfl
  have hd := defect_step hq x one_ne_zero
  simp only [defect, sum_sub, hf] at hd
  change 3 * ((middleRank x.rep + infRank x.rep + lineRank x.rep 0 : ℕ) : ℤ) =
    _ + _ - 2 * (lineRank x.rep 1 : ℤ) at h
  simp only [mass, z, fixedAt, i, p] at hd ⊢
  omega

theorem size_step (x : V) : ((step hq x).map size).sum =
    2 * x.size + 3 * x.p + 2 * ((j hq x).p + (ji hq x).p) +
      (j hq (j hq x)).p + (ji hq (ji hq x)).p := by
  have h := rank_identity hq x
  rw [end_count hq] at h
  simp only [mass, z_ji hq, i_j hq] at h
  omega

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
