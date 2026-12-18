/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeRayError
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
A pointwise bound for every positive Chebyshev degree in terms of degree two.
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

open MellinBlocks AppendixAAdmissible AppendixAMellinStep AppendixAL2 AppendixAColumnL2
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
  (vecNorm vecNorm_nonneg vecNorm_neg vecNorm_mulVec_le)
open Paley.FreeProb.AmalgamatedCentering Finset
open scoped Matrix

variable [DecidableEq K]
local notation "δ" => Real.sqrt (q : ℝ)
local notation "A₁" => algebraMap K (L 1)
local notation "M" => Matrix Kˣ Kˣ ℝ
local notation "nK" => (Fintype.card Kˣ : ℝ)
variable {x y z : Vertex K ι} {a c d : K}

omit [Fact (ringChar K ≠ 2)] in
theorem weaken {A : M} {u v : ℝ} (h : Quartet.matOpNormLe A u) (e : u ≤ v) :
    Quartet.matOpNormLe A v :=
  ⟨h.1.trans e, fun f ↦ (h.2 _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h.1 e _) (Quartet.dotProduct_self_nonneg f))⟩

include hq in
theorem all_bound (n : ℕ) : Quartet.matOpNormLe (op K n) (100 ^ n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero, op_zero]; exact Quartet.matOpNormLe_one
  | one => exact weaken (op_bound hq) (by norm_num)
  | more n h g =>
    rw [op_rec]
    refine weaken (Quartet.matOpNormLe_sub (Quartet.matOpNormLe_mul (op_bound hq) g) h) ?_
    simp only [pow_succ]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) n]

def value (a c d : K) (n : ℕ) := initial a c d ⬝ᵥ (op K n *ᵥ initial a c d)

include hq in
theorem rough (a c d : K) (n : ℕ) :
    |value a c d n| ≤ 100 ^ n * (initial a c d ⬝ᵥ initial a c d) := by
  have e := (all_bound hq n).abs_dotProduct_mulVec_le (initial a c d) (initial a c d)
  rw [mul_assoc, Real.mul_self_sqrt (Quartet.dotProduct_self_nonneg _)] at e
  exact e

omit [DecidableEq K] in
theorem size_of_defect (x : V) (a : K) : x.defect a ≤ x.size := by
  rw [defect, fixedAt]
  omega

theorem Branch.small (h : Branch hq a x) (hx : x.Seed a c d) {n : ℕ} (hn : 0 < n) :
    |value a c d n| ≤ 100 ^ n * (40 * δ) := by
  have hl := h.loss_bound hq n x.vector
  rw [loss_self, weight_eq, hx.size, hx.cost, hx.initial] at hl
  have hr : 2 ≤ (h.v n).size := by
    have he := size_of_defect (h.v n) a
    rw [h.rise] at he
    omega
  refine (Vertex.pairing (h.v n) hr a c d _).trans ?_
  push_cast at hl
  nlinarith [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (q : ℝ))]

theorem fork_pair (hx : x.Seed a c d) (hy : step hq x = [y]) (hz : (step hq y).Perm [x, z, x])
    (hd : z.defect a = 2) :
    |value a c d 2 - initial a c d ⬝ᵥ initial a c d| ≤ 400000 * δ := by
  have hl := double_return hq hy hz
  rw [weight_eq, hx.size, hx.cost, hx.initial] at hl
  have hr := hd.ge.trans (size_of_defect z a)
  rw [value, ← dotProduct_sub]
  refine (Vertex.pairing z hr a c d _).trans ?_
  push_cast at hl
  nlinarith [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (q : ℝ))]

include hq in
theorem pair_le (hp : ringChar K % 4 = 1)
    (h0 : away a) (h1 : away c) (h2 : away d) (ha : a ≠ c) (hb : a ≠ d) (hc : c ≠ d)
    {n : ℕ} (hn : 0 < n) :
    |value a c d n| ≤ 100 ^ n * (value a c d 2 + 400040 * δ) := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨x, hx⟩ := exists_seed hq ι h0 h1 h2 ha hb hc
  rcases alternative hq hp hx h0.1 h1.1 h2.1 ha hb hc with ⟨⟨h⟩⟩ | ⟨y, z, hy, hz, hd⟩
  · refine (h.small hq hx hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [(abs_le.mp (h.small hq hx (by decide : 0 < 2))).1]
  refine (rough hq a c d n).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [(abs_le.mp (fork_pair hq hx hy hz hd)).1, Real.sqrt_nonneg (q : ℝ)]

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
