/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeConjugateRoots
public import Paley.Arithmetic.MellinConferenceSeed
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
Conjugation pairs the constituents above a three-point character product.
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

variable {x : Vertex K ι} {a c d : K}

theorem real_input (h : x.Seed a c d) {n : ℕ} (hn : n ≠ 0) (t : L n) :
    conj (ι (cubeAct (b ^ n) (values x.rep n) t)) =
      ι (cubeAct (b ^ n) (values x.rep n) t) := by
  simp [cubeAct, cubeRaw, cubeSign, cubeSum, h.val n hn, characterProduct, chi,
    map_halfTwist]

theorem real_step (h : x.Seed a c d) :
    small (K := K) (fun n t ↦ ι (seriesAt (step hq x) n t) -
      conj (ι (seriesAt (step hq x) n t))) := by
  let f (n : ℕ) (t : L n) := ι (seriesAt (step hq x) n t) -
    conj (ι (seriesAt (step hq x) n t))
  let g (n : ℕ) := conj (ι (cubeEnds ι x.rep n)) - ι (cubeEnds ι x.rep n)
  have ht : Tendsto g atTop (𝓝 0) := by
    have hc := correction x
    unfold Vanish at hc
    simpa only [g, Function.comp_def, star_zero, starRingEnd_apply, sub_zero] using
      ((continuous_star.tendsto _).comp hc).sub hc
  have hs : small (K := K) (fun n t ↦ if t = 0 then f n t else 0) := by
    obtain ⟨B, hb, he⟩ := list_bound ((step hq x).map rep) (ι := ι)
      (by intro D hd; obtain ⟨y, -, rfl⟩ := List.mem_map.mp hd; exact y.pure)
    refine small.sparse ⟨1, Eventually.of_forall fun n ↦
      ⟨{0}, by simp, fun t ht ↦ by simp [show t ≠ 0 by simpa using ht]⟩⟩
      (B := B + B) (fun n t ↦ ?_)
    split
    · exact (norm_sub_le _ _).trans
        (add_le_add (he n t) (by rw [Complex.norm_conj]; exact he n t))
    rw [norm_zero]
    positivity
  have hu : small (K := K) (fun n t ↦ if t = 0 then 0 else g n) := by
    refine small.uniform (a := fun n ↦ ‖g n‖) (by simpa using ht.norm)
      (Eventually.of_forall fun n t ↦ ?_)
    split <;> simp
  refine Tendsto.congr' ?_ (hs.add hu)
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine congrArg (· / Q ^ n) <| Finset.sum_congr rfl fun t _ ↦ congrArg norm ?_
  by_cases he : t = 0
  · simp [he, f]
  rw [ite_eq_right he, ite_eq_right he, zero_add, seriesAt_eq, step_trace hq x hn.ne' he,
    signedCube, map_sub, map_sub, real_input h hn.ne']
  unfold g
  ring

theorem partner (h : x.Seed a c d) {y : V} (hy : y ∈ step hq x) :
    ∃ z ∈ step hq x, Matches ι y.rep z.rep := by
  have hs : ∀ D ∈ (step hq x).map rep, SimplePure ι D := by
    intro D hd
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hd
    exact u.pure
  obtain ⟨G, hg, hm⟩ := conjugate_occurs hs hs (real_step hq h) (List.mem_map_of_mem hy)
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hg
  exact ⟨z, hz, hm⟩

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
