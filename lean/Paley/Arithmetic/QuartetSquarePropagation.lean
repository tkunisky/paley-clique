/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareMovingPoint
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
The same moving point stays visible on each of the Mellin branches.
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

open MellinConstituents
variable {t : K} {x y : Vertex K ι}

theorem lower_two (x : V) (ht : t ≠ 0) :
    pool (Vertex.step hq x) (fun y ↦ lower ι (stalkRoots y t)) =
      moving ι t (oppositeRoots x.rep t) := by
  obtain ⟨s, hs, he⟩ := signed_roots hq x.pure x.marked ht
  have hr := moving_small x.pure ht
  have hh : pool (Vertex.step hq x) (fun y ↦ stalkRoots y t) =
      s + moving ι t (oppositeRoots x.rep t) := by
    refine psum_ext (zero_not_pool _ _ fun _ _ ↦ roots_nonzero _)
      (fun hz ↦ (Multiset.mem_add.mp hz).elim hs.nonzero hr.1) fun i hi ↦ ?_
    rw [psum_add, ← he i hi, ← Vertex.step_trace hq x hi ((map_ne_zero _).mpr ht)]
    simp only [psum_pool, stalkRoots, psum_roots, stalkAt, ← rational]
  have e := congrArg (lower ι) hh
  rw [hr.sep hs] at e
  simpa only [lower, filter_pool] using e

theorem two_plus (x : V) (ht : t ≠ 0) (n : ℕ) :
    ((Vertex.step hq x).map fun y ↦ plus y t n).sum = minus x t (n + 1) + minus x t (n - 1) := by
  classical
  have he := congrArg (fun s ↦ height K ι s (n + 1)) (lower_two hq x ht)
  have hs : ∀ z ∈ oppositeRoots x.rep t, ‖ι z‖ ≤ 1 :=
    fun _ hz ↦ (x.pure.atRoot t).stalk_bound t _ (NecklaceTwistedOrigin.eigen hz)
  simp only [height_pool, height_lower, moving, sign_height _ ht, height_extra _ hs] at he
  exact he

theorem two_minus (x : V) (ht : t ≠ 0) (n : ℕ) :
    ((Vertex.step hq x).map fun y ↦ minus y t n).sum = plus x t (n + 1) + plus x t (n - 1) := by
  have h := ((Vertex.j_perm hq x).map (fun y ↦ plus y t n)).sum_eq
  simpa only [List.map_map, Function.comp_def, two_plus hq _ ht, plus_j hq _ ht, minus_j hq _ ht]
    using h

theorem two_depth (ht : t ≠ 0) (n : ℕ) :
    (Vertex.left (ι := ι) hq).act (depth t n) = depth t (n - 1) + depth t (n + 1) := by
  funext x
  unfold depth
  simp only [Action.act, Vertex.left, sum_add, two_plus hq _ ht, two_minus hq _ ht, Pi.add_apply]
  ring

theorem depth_le (t : K) (n : ℕ) (x : V) : depth t (n+1) x ≤ depth t n x :=
  add_le_add (height_le _ _) (height_le _ _)

theorem depth_pos (h : Visible x) {A : Action (Vertex K ι)} (hy : y ∈ A.step x)
    (hu : ∀ t : K, away t → A.act (depth t 0) y ≤ 2 * depth t 0 y) : Visible y := by
  obtain ⟨t, ht, hh⟩ := h
  have he : depth t 0 x ≤ A.act (depth t 0) y := by
    refine List.single_le_sum ?_ _ (List.mem_map_of_mem (f := depth t 0) (A.back hy))
    intro v hv
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    exact depth_nn ..
  exact ⟨t, ht, by linarith [hu t ht]⟩

theorem Visible.square (h : Visible x) (hy : y ∈ step hq x) : Visible y := by
  refine depth_pos (A := left hq) h hy fun t ht ↦ ?_
  rw [depth_step hq ht.1, Pi.add_apply, Nat.zero_sub, two_mul]
  exact add_le_add le_rfl (depth_le t 0 y)

theorem Visible.cube (h : Visible x) (hy : y ∈ Third.step hq x) : Visible y := by
  refine depth_pos (A := Third.left hq) h hy fun t ht ↦ ?_
  rw [cube_depth hq ht.1, Pi.add_apply, two_mul]

theorem Visible.two (h : Visible x) (hy : y ∈ Vertex.step hq x) : Visible y := by
  refine depth_pos (A := Vertex.left hq) h hy fun t ht ↦ ?_
  rw [two_depth hq ht.1, Pi.add_apply, Nat.zero_sub, two_mul]
  exact add_le_add le_rfl (depth_le t 0 y)

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
