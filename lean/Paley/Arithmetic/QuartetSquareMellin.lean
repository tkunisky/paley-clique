/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareEuler
public import Paley.Arithmetic.JacobiCubeMellin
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
The square kernel has normalized Mellin transform bounded by two.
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

local notation "δ" => Real.sqrt (q : ℝ)
variable (η : MulChar K E)

theorem single (hd : rootsOf (stalkAt D 1) = {b ^ 2}) :
    rootsOf (stalkAt (Twist.datum η D) 1) = {b ^ 2} := by
  apply Vertex.roots_single _ (pow_ne_zero _ (Units.ne_zero _))
  intro n hn
  rw [← rational, map_one, ← show ((1 : (L n)ˣ) : L n) = 1 from rfl,
    Twist.val η D hn, Units.val_one, map_one, map_one, one_mul, ← map_one (algebraMap K (L n)),
    rational, ← psum_roots, hd]
  simp [psum]

include hq

theorem twisted_trace (hd : Datum ι D) :
    TwistTrace ι η (Twist.datum η D) := by
  intro n hn z
  rw [Twist.val η D hn, hd.signal hq hn]

theorem mellin_rank (hd : Datum ι D) :
    middleRank (Twist.datum η D) + infRank (Twist.datum η D) +
      lineRank (Twist.datum η D) 0 = 2 :=
  euler (Twist.preserves η hd.pure) ((Twist.rank η D).trans hd.rank)
    (single η (hd.mark hq (.inr rfl))) (twisted_trace hq η hd)

theorem twisted_bound (hd : Datum ι D) :
    ‖ι (b * ∑ x : (L 1)ˣ, values (Twist.datum η D) 1 x.val)‖ ≤ 2 := by
  have h := Twist.preserves η hd.pure
  have h₁ := one_drop ((Twist.rank η D).trans hd.rank) (single η (hd.mark hq (.inr rfl)))
  have he := Cube.mass_trace h h₁ one_ne_zero
  rw [← (neg_eq_iff_eq_neg.mpr he)]
  rw [map_mul, map_neg, norm_mul, norm_neg, half_norm]
  have hh := Cube.norm_mass h
  rw [mellin_rank hq η hd, Nat.cast_ofNat] at hh
  exact (inv_mul_le_iff₀ (by positivity : 0 < δ)).mpr (hh.trans_eq (mul_comm _ _))

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
