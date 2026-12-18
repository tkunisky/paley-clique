/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeEuler
public import Paley.Arithmetic.JacobiCubeCharacter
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
# A uniform bound for every Mellin twist
The character twist has one stalk root at one.
Its Euler characteristic gives a bound of two after normalization.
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

namespace Cube

local notation "δ" => Real.sqrt (q : ℝ)
local notation "b" => (halfTwist K 2 ι : E)
variable (η : MulChar K E)

theorem twisted_trace (hd : Vertex.SignedCubic ι D) :
    TwistTrace ι η (Twist.datum η D) := by
  intro n hn z
  rw [Twist.val η D hn, hd.val n hn]

theorem mellin_rank (hd : Vertex.SignedCubic ι D) :
    middleRank (Twist.datum η D) + infRank (Twist.datum η D) +
      lineRank (Twist.datum η D) 0 = 2 :=
  euler (Twist.preserves η hd.pure) ((Twist.rank η D).trans hd.rank)
    (Twist.single η hd.branch) (twisted_trace η hd)

theorem norm_mass (hd : SimplePure ι D) :
    ‖ι (Curve.mass D 0 1)‖ ≤ ((middleRank D + infRank D + lineRank D 0 : ℕ) : ℝ) * δ := by
  have hm : ‖ι (tr (middle D) 1)‖ ≤ (middleRank D : ℝ) * δ := by
    simpa only [tr, middleRank, pow_one, ← Real.sqrt_eq_rpow, Nat.card_eq_fintype_card]
      using hd.pure_middle.hasWeightsAtMost.norm_map_trace_frobeniusEnd_pow_le 1
  have hi : ‖ι (tr (atInfinity D) 1)‖ ≤ (infRank D : ℝ) := by
    simpa [tr, infRank] using (weight_infinity hd.pure).norm_map_trace_frobeniusEnd_pow_le 1
  have hw : (stalkAt D 0).HasWeightsAtMost ι (Nat.card K) 0 := by
    intro x hx
    simpa using hd.stalk_bound 0 x hx
  have hl : ‖ι (tr (stalkAt D 0) 1)‖ ≤ (lineRank D 0 : ℝ) := by
    simpa [tr, lineRank] using hw.norm_map_trace_frobeniusEnd_pow_le 1
  have hδ : 1 ≤ δ := Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := K))
  rw [Curve.mass, map_add, map_add, Nat.cast_add, Nat.cast_add, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hm ?_)) ?_)
  · exact hi.trans (le_mul_of_one_le_right (by positivity) hδ)
  · exact hl.trans (le_mul_of_one_le_right (by positivity) hδ)

theorem twisted_bound (hd : Vertex.SignedCubic ι D) :
    ‖ι (b * ∑ x : (L 1)ˣ, values (Twist.datum η D) 1 x.val)‖ ≤ 2 := by
  have h := Twist.preserves η hd.pure
  have h₁ := one_drop ((Twist.rank η D).trans hd.rank) (Twist.single η hd.branch)
  have he := mass_trace h h₁ one_ne_zero
  rw [← (neg_eq_iff_eq_neg.mpr he)]
  rw [map_mul, map_neg, norm_mul, norm_neg, half_norm]
  have hh := norm_mass h
  rw [mellin_rank η hd, Nat.cast_ofNat] at hh
  exact (inv_mul_le_iff₀ (by positivity : 0 < δ)).mpr (hh.trans_eq (mul_comm _ _))

end Cube

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
