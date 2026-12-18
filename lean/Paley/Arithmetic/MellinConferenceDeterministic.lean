/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceBranches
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
public import Paley.Arithmetic.MellinBlocksDeterministic

/-!
The deterministic actions on vertices induce the exact record operators.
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

open MellinBlocks

theorem profile0 (x : V) : x.profiles 0 0 = x.first := rfl
theorem profile1 (x : V) : x.profiles 0 1 = x.twist.first := rfl
theorem profile2 (x : V) : x.profiles 1 0 = x.atCenter := rfl
theorem profile3 (x : V) : x.profiles 1 1 = x.negative := rfl
theorem profile4 (x : V) : x.profiles 2 0 = x.last := rfl
theorem profile5 (x : V) : x.profiles 2 1 = x.twist.last := rfl

theorem profile_other (x : V) (m : Fin 3) : x.profiles m 2 = 0 := by
  fin_cases m <;> rfl

open AppendixAAdmissible

theorem markj0 : permToLM permRj 0 = 2 := by decide
theorem markj1 : permToLM permRj 1 = 1 := by decide
theorem markj2 : permToLM permRj 2 = 0 := by decide
theorem markr0 : permToLM permRr 0 = 1 := by decide
theorem markr1 : permToLM permRr 1 = 0 := by decide
theorem markr2 : permToLM permRr 2 = 2 := by decide

theorem data_twist (x : V) : x.twist.data = opMask x.data true false := by
  apply MellinBlocks.ext
  · rw [data_extra, off_twist, extra_mask, data_extra]
  intro m c n
  rw [high_mask, data_high, data_high]
  have hc : x.twist.atCenter = x.atCenter := by rw [atCenter, atOne_twist]; rfl
  rcases three_cases m with rfl | rfl | rfl <;> rcases three_cases c with rfl | rfl | rfl <;>
    simp [profile0, profile1, profile2, profile3, profile4, profile5, profile_other,
      flipSector, twist_twist, hc, neg_twist]

theorem perm_ext (x y : V) (π : Equiv.Perm (Fin 3)) (he : y.off = x.off)
    (h : ∀ m c n, y.profiles (permToLM π m) c n = x.profiles m c n) :
    y.data = opPerm x.data π := by
  apply MellinBlocks.ext
  · rw [data_extra, he, extra_opPerm, data_extra]
  intro m c n
  obtain ⟨u, rfl⟩ := (permToLM π).surjective m
  rw [high_perm, data_high, data_high, h]

include hq in
theorem data_rev (x : V) : x.rev.data = opPerm x.data permRj := by
  apply perm_ext _ _ _ (off_rev hq x)
  intro m c n
  have hc : x.rev.atCenter = x.atCenter := by rw [atCenter, atOne_rev]; rfl
  rcases three_cases m with rfl | rfl | rfl <;> rcases three_cases c with rfl | rfl | rfl <;>
    simp only [markj0, markj1, markj2, profile0, profile1, profile2, profile3, profile4, profile5,
      profile_other, hc, neg_rev hq, ← rev_twist, last_rev, first_rev]

variable {x : Vertex K ι}

include hq in
theorem Stable.data_mirror (h : x.Stable) : x.mirror.data = opPerm x.data permRr := by
  apply perm_ext _ _ _ (h.off_mirror hq)
  intro m c n
  have he : x.mirror.atCenter = x.first := by rw [atCenter, h.atOne_mirror]; rfl
  have hf : x.mirror.first = x.atCenter := by rw [first, h.atZero_mirror]; rfl
  rcases three_cases m with rfl | rfl | rfl <;> rcases three_cases c with rfl | rfl | rfl <;>
    simp only [markr0, markr1, markr2, profile0, profile1, profile2, profile3, profile4, profile5,
      profile_other, he, hf, h.neg_mirror hq, h.first_twist_mirror hq, h.last_mirror hq,
      h.last_twist_mirror hq]

theorem Quadratic.gain (h : x.Quadratic) : transportGain x.data 0 = x.p + x.i - x.twist.i := by
  rw [transportGain_eq, h.tt, data_head, data_head, data_head]
  change x.mass + x.fixedAt 1 - (x.first 0 + x.atCenter 0 + x.twist.last 0) = _
  rw [mass, first_zero, atCenter_zero, last_zero]
  ring

theorem conf_heads (x : V) (m : Fin 3) :
    (conf hq x).profiles m (oddSign 0 m) 0 =
      x.profiles m (oddSign 0 m) 0 + (x.p + x.i - x.twist.i) := by
  rcases three_cases m with rfl | rfl | rfl
  · change (conf hq x).first 0 = x.first 0 + _
    rw [first_zero, first_zero]
    have h : (conf hq x).defect 0 = x.defect 0 := defect_conf hq x 0
    rw [defect, defect, size_conf] at h
    unfold z
    omega
  · change (conf hq x).atCenter 0 = x.atCenter 0 + _
    rw [atCenter_zero, atCenter_zero]
    have h := defect_conf hq x 1
    rw [defect, defect, size_conf] at h
    omega
  change (ji hq x).last 0 = x.twist.last 0 + _
  rw [last_zero, last_zero, i_ji]
  ring

theorem conf_upper (x : V) (m : Fin 3) (n : ℕ) :
    (conf hq x).profiles m (oddSign 0 m) (n + 1) =
      x.profiles m (flipSector (oddSign 0 m)) n := by
  rcases three_cases m with rfl | rfl | rfl
  · exact first_conf hq x n
  · exact pos_conf hq x n
  · exact last_twist_conf hq x n

theorem conf_lower (x : V) (m : Fin 3) (n : ℕ) :
    (conf hq x).profiles m (flipSector (oddSign 0 m)) n =
      x.profiles m (oddSign 0 m) (n + 1) := by
  rw [← conf_upper hq, conf_conf]

theorem Quadratic.data_conf (h : x.Quadratic) :
    (Vertex.conf hq x).data = Arithmetic.step x.data 0 := by
  apply MellinBlocks.ext
  · rw [data_extra, off_conf, extra_conf, data_extra]
  intro m c n
  rw [data_high]
  have hc : c = oddSign 0 m ∨ c = flipSector (oddSign 0 m) ∨ c = 2 := by
    fin_cases c <;> fin_cases m <;> decide
  rcases hc with rfl | rfl | rfl
  · cases n with
    | zero => rw [conf_base, data_head, h.gain, conf_heads]
    | succ n => rw [conf_grow, data_high, conf_upper]
  · rw [conf_shrink, data_high, conf_lower]
  rw [conf_other, data_high, profile_other, profile_other]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
