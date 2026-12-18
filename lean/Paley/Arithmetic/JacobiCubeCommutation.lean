/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeModes
public import Paley.Arithmetic.MellinConferenceCommutation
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
The signed third convolution commutes with Jacobi translation on the constituents.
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

theorem correction (x : V) : Vanish ι (cubeEnds ι x.rep) := by
  simpa only [Vanish, Cube.endRoots_trace] using psum_decay (Cube.endRoots_small x.pure)

theorem bounded_product {f : ℕ → E} (hf : Vanish ι f) {u : Multiset E}
    (hu : ∀ y ∈ u, ‖ι y‖ ≤ 1) : Vanish ι (fun n ↦ psum u n * f n) := by
  induction u using Multiset.induction_on with
  | empty => simp [Vanish, psum]
  | cons y u ih =>
    simp only [Multiset.forall_mem_cons] at hu
    have h : Vanish ι (fun n ↦ y ^ n * f n) := by
      unfold Vanish at *
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hf.norm)
      rw [map_mul, map_pow, norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu.1)
    simpa only [psum, Multiset.map_cons, Multiset.sum_cons, add_mul] using h.add (ih hu.2)

theorem eval_c (x : V) {n : ℕ} (hn : n ≠ 0) {t : L n} (ht : t ≠ 0) :
    cubeAct (b ^ n) (values x.rep n) t = seriesAt (step hq x) n t + cubeEnds ι x.rep n := by
  rw [seriesAt_eq, step_trace hq x hn ht, signedCube, sub_add_cancel]

theorem j_c (x : V) {n : ℕ} (hn : n ≠ 0) {t : L n} (ht : t ≠ 0) :
    J (b ^ n) (cubeAct (b ^ n) (values x.rep n)) t =
      seriesAt ((step hq x).map (j hq)) n t + endSum (step hq x) n +
      chi E t * startSum (step hq x) n + b ^ n * cubeEnds ι x.rep n := by
  rw [← j_list hq _ hn, ← J_shift (extension_card hq hn) _ _ _ ht]
  let z := Units.mk0 t ht
  change J _ _ z.val = J _ _ z.val
  rw [J_units, J_units, convolve, convolve]
  exact Finset.sum_congr rfl fun y _ ↦ congrArg (· * _) (eval_c hq x hn y.ne_zero)

def endDiff (x : V) (n : ℕ) :=
  cubeEnds ι (j hq x).rep n + (b ^ n) ^ 3 * 2 * (b ^ n * x.far n) -
    b ^ n * cubeEnds ι x.rep n - endSum (step hq x) n

def startDiff (x : V) (n : ℕ) :=
  psum (modes hq ι).roots n * (b ^ n * x.twist.near n) - startSum (step hq x) n

theorem difference (x : V) {n : ℕ} (hn : n ≠ 0) {t : L n} (ht : t ≠ 0) :
    seriesAt ((step hq x).map (j hq)) n t - seriesAt (step hq (j hq x)) n t =
      endDiff hq x n + chi E t * startDiff hq x n := by
  have e := J_cubeAct (b ^ n) (values x.rep n) ht
  rw [j_c hq x hn ht, shift hq hn _ _ (fun z _ ↦ j_eval hq x hn z) ht,
    eval_c hq (j hq x) hn ht] at e
  unfold endDiff startDiff
  linear_combination e

theorem j_perm (x : V) : ((step hq x).map (j hq)).Perm (step hq (j hq x)) := by
  have ht := Vanish.half K ι
  have he : Vanish ι (endDiff hq x) := by
    have h := ((correction (j hq x)).add
      ((((ht.mul ht).mul ht).mul_const 2).mul (Vanish.right x))).sub (ht.mul (correction x))
    change Vanish ι (fun n ↦ endDiff hq x n)
    simpa only [endDiff, endSum, pow_succ, pow_zero, one_mul] using
      h.sub (Vanish.list (step hq x) (fun y n ↦ b ^ n * y.far n) Vanish.right)
  have hs : Vanish ι (startDiff hq x) :=
    (bounded_product (Vanish.left x.twist) (modes hq ι).bound).sub
      (Vanish.list (step hq x) (fun y n ↦ b ^ n * y.twist.near n) (fun y ↦ Vanish.left y.twist))
  exact he.unique hs (fun _ hn _ ht ↦ difference hq x hn ht)

theorem ji_perm (x : V) : ((step hq x).map (ji hq)).Perm (step hq (ji hq x)) := by
  have h := ((j_perm hq (ji hq x)).map (ji hq)).symm
  simpa [j_ji, Function.comp_def, ji_j] using h

theorem boundary_eq (x : V) {n : ℕ} (hn : n ≠ 0) :
    startDiff hq x n = 0 ∧ endDiff hq x n = 0 := by
  apply split_sign (extension_card hq hn)
  intro t ht
  have he := difference hq x hn ht
  rw [seriesAt_eq, seriesAt_eq, ((j_perm hq x).map _).sum_eq, sub_self] at he
  exact (add_comm _ _).trans he.symm

theorem start_trace (x : V) {n : ℕ} (hn : n ≠ 0) :
    ((step hq x).map fun y ↦ y.twist.near n).sum = psum (modes hq ι).roots n * x.twist.near n := by
  have he := sub_eq_zero.mp (boundary_eq hq x hn).1
  apply mul_left_cancel₀ (pow_ne_zero n (Units.ne_zero (halfTwist K 2 ι)))
  rw [mul_left_comm, he]
  simp [startSum, List.sum_map_mul_left]

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
