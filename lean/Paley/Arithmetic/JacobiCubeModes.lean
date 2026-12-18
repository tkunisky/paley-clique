/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeConstant
public import Paley.Arithmetic.JacobiCubeMellin
import all Paley.Arithmetic.NecklaceMiddleConvStep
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
The two roots for the quadratic character and the effect of adding the two characters.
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

structure Modes (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) where
  roots : Multiset E
  card : roots.card = 2
  nz : 0 ∉ roots
  bound : ∀ x ∈ roots, ‖ι x‖ ≤ 1
  trace : ∀ {n : ℕ}, n ≠ 0 →
    (∑ t : (galoisExtension K n)ˣ, chi E t.val *
      cubeMultiplier ((halfTwist K 2 ι : E) ^ n) t) = psum roots n

variable (ι) in
include hq in
theorem modes_exist : Nonempty (Modes K ι) := by
  classical
  obtain ⟨F, hf⟩ := signed_cubic hq ι
  let η := (quadraticChar K).ringHomComp (Int.castRingHom E)
  let G := Twist.datum η F
  have hg : SimplePure ι G := Twist.preserves η hf.pure
  have hd : Drop G 1 :=
    Cube.one_drop ((Twist.rank η F).trans hf.rank) (Twist.single η hf.branch)
  let r := rootsOf (middle G) + rootsOf (atInfinity G) + rootsOf (stalkAt G 0)
  refine ⟨r.map (b * ·), ?_, ?_, ?_, fun {n} hn ↦ ?_⟩
  · simp only [r, Multiset.card_map, Multiset.card_add, NecklaceTwistedOrigin.roots_card]
    exact Cube.mellin_rank η hf
  · apply scaled_ne_zero (Units.ne_zero _)
    simp only [r, Multiset.mem_add, roots_nonzero, or_self, not_false_eq_true]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    simp only [r, Multiset.mem_add] at hx
    rcases hx with (h | h) | h
    · exact (unit_middle hg _ (Multiset.mem_map.mpr ⟨_, h, rfl⟩)).le
    · rw [map_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (infinity_small hg x h) |>.trans
        (half_lt_one K ι).le
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (hg.stalk_bound 0 _ (NecklaceTwistedOrigin.eigen h))).trans (half_lt_one K ι).le
  rw [psum_mul]
  have he : psum r n = Curve.mass G 0 n := by
    simp only [r, psum_add, psum_roots, Curve.mass]
  rw [he, Cube.mass_trace hg hd hn, mul_neg, ← neg_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show values G n t.val = _ from Cube.twisted_trace η hf n hn t]
  have hη : η (Algebra.norm K t.val) = chi E t.val := by
    simp [η, MulChar.ringHomComp_apply, NecklaceMC.char_norm Fact.out, chi]
  rw [hη, cubeMultiplier]
  by_cases ht : t = 1
  · rw [ht, Units.val_one, ite_eq_left rfl, ite_eq_left rfl]
    ring
  have ht' : t.val ≠ 1 := fun h ↦ ht (Units.ext h)
  rw [ite_eq_right ht, ite_eq_right ht']
  ring

def modes (hq : q % 4 = 1) (ι : E →+* ℂ) := Classical.choice (modes_exist ι hq)

include hq in
theorem shift {n : ℕ} (hn : n ≠ 0) (F G : L n → E) {a d : E}
    (he : ∀ x, x ≠ 0 → F x = G x + a + chi E x * d) {t : L n} (ht : t ≠ 0) :
    cubeAct (b ^ n) F t = cubeAct (b ^ n) G t + (b ^ n) ^ 3 * 2 * a +
      chi E t * (psum (modes hq ι).roots n * d) := by
  have : Fact (ringChar (L n) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  have hx := convolve_shift (cubeMultiplier (b ^ n)) F G he (Units.mk0 t ht)
  rw [sum_trivial (extension_card hq hn) (half_pow_sq ι hn), (modes hq ι).trace hn] at hx
  rw [show cubeAct (b ^ n) F t = _ from cubeAct_units _ F (Units.mk0 t ht),
    show cubeAct (b ^ n) G t = _ from cubeAct_units _ G (Units.mk0 t ht)]
  exact hx

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
