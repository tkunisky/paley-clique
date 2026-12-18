/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeLengths
public import Paley.Arithmetic.MellinConferenceSize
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
The two copies of the opposite roots at every nonzero marked point.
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

open MellinConstituents

namespace Third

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
def opp (x : V) (t : K) := oppositeRoots x.rep t

open Classical in
theorem roots_eq (x : V) {t : K} (ht : t ≠ 0) {G P R : W}
    (h : Curve.Triple ι x.rep t G P R) :
    pool (step hq x) (fun y ↦ stalkRoots y t) =
      (rootsOf (middle (twistAt t (twistAt 0 P)))).map (b * ·) +
        Cube.localRoots hq ι t (opp x t) := by
  apply psum_ext (zero_not_pool _ _ fun _ _ ↦ roots_nonzero _)
  · exact fun he ↦ (Multiset.mem_add.mp he).elim
      (unit_middle (h.last.left.atRoot t)).nonzero (Cube.local_small hq x.pure ht).1
  intro n hn
  have he := step_trace hq x hn (t := algebraMap K (L n) t)
    ((map_ne_zero_iff _ (algebraMap K _).injective).mpr ht)
  rw [h.formula x.pure ht hn] at he
  simp only [psum_pool, psum_roots, psum_add, psum_mul, Cube.local_trace hq ι t _ hn,
    opp, oppositeRoots]
  simpa only [rational, stalkAt] using he

theorem lower_step (x : V) {t : K} (ht : t ≠ 0) :
    pool (step hq x) (fun y ↦ lower ι (stalkRoots y t)) = Cube.localRoots hq ι t (opp x t) := by
  classical
  obtain ⟨G, P, R, h⟩ := (x.marked.mask t).triple hq x.pure
  have e := congrArg (lower ι) (roots_eq hq x ht h)
  rw [opp, (Cube.local_small hq x.pure ht).sep (unit_middle (h.last.left.atRoot t))] at e
  simpa only [lower, filter_pool, opp] using e

theorem fixedAt_step (x : V) {t : K} (ht : t ≠ 0) {G P R : W}
    (h : Curve.Triple ι x.rep t G P R) :
    ((step hq x).map fun y ↦ y.fixedAt t).sum =
      middleRank (twistAt t (twistAt 0 P)) + 2 * (lineRank (twistAt t x.rep) t : ℤ) := by
  have hc := congrArg Multiset.card (roots_eq hq x ht h)
  simp only [card_pool, stalkRoots, opp, Multiset.card_add, Multiset.card_map, Cube.local_card,
    NecklaceTwistedOrigin.roots_card, opposite_card] at hc
  simpa only [Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, fixedAt, lineRank, stalkAt, middleRank] using congrArg (Nat.cast : ℕ → ℤ) hc

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
